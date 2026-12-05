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

public import Papers.arxiv_2211_14292.Lemmas

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Second-Moment Update and Inner-Product Drift Bounds for Fed-EF (Lemmas 2–3)

Formalization of intermediate gradient and update bounds (Lemmas 2–3, Appendix `\ref{app:lemmas}`)
from Xiaoyun Li and Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with
Biased Compression*, `arXiv:2211.14292v1`):

- **Lemma 2 & Part 1 counterexample**:
  - Repaired local-gradient second-moment bound `avgDelta_norm_sq_bound_local` (with factor `2`
    from $\|a + b\|^2 \le 2\|a\|^2 + 2\|b\|^2$), together with the explicit 2-step Bernoulli
    counterexample `exists_lemma2_part1_counterexample` refuting the factor-`1` bound in the
    paper due to martingale dependence between $\theta_{t,i}^{(1)}$ and $g_{t,i}^{(0)}$.
  - Global-gradient second-moment bound `avgDelta_norm_sq_bound`.
- **Lemma 3 & weighted variant**:
  - General $\mathcal{F}_{tK}$-adapted coordinate-weighted inner-product bound
    `inner_weighted_grad_avgDelta_le`, specializing to `inner_grad_avgDelta_sharp` (`47/64`
    constant) and `inner_grad_avgDelta_le` (`3/4` constant).

## Main declarations

- **Lemma 2 & counterexample**: `avgDelta_norm_sq_bound_local`, `avgDelta_norm_sq_bound`,
  `exists_lemma2_part1_counterexample`.
- **Lemma 3**: `inner_weighted_grad_avgDelta_le`, `inner_grad_avgDelta_sharp`,
  `inner_grad_avgDelta_le`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{lemma:bound delta}`: `avgDelta_norm_sq_bound_local`, `avgDelta_norm_sq_bound`.
- `\label{lemma:inner-product}`: `inner_weighted_grad_avgDelta_le`, `inner_grad_avgDelta_sharp`,
  `inner_grad_avgDelta_le`.

## Formalization Notes

- **Lemma 2 Part 1 martingale factor**: In `\label{lemma:bound delta}` Part 1, the paper claims
  $\mathbb{E}[\|\overline{\Delta}_t\|^2] \le \frac{\eta_l^2}{n^2}\mathbb{E}[\|\sum_{i,k}\nabla
  f_i(\theta_{t,i}^{(k)})\|^2] + \frac{\eta_l^2 K}{n}\sigma^2$ without a factor of `2` on the
  first term. Because $\theta_{t,i}^{(1)}$ depends on $g_{t,i}^{(0)}$, the cross-term
  $\mathbb{E}[\langle \nabla f_i(\theta_{t,i}^{(1)}), g_{t,i}^{(0)} - \nabla f_i(\theta_{t,i}^{(0)})
  \rangle]$ does not vanish in general. Counterexample in `exists_lemma2_part1_counterexample`;
  repaired bound with factor `2` in `avgDelta_norm_sq_bound_local`.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Shared elementary norm and $L^2$ helpers -/

section Helpers

private lemma integrable_norm_sq_of_memLp' {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have h1 : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ≥0∞).toReal) P :=
    memLp_one_iff_integrable.mp (hf.norm_rpow two_ne_zero (by norm_num))
  simpa using h1

private lemma integrable_norm_mul_of_memLp' {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : Ω → E₁} {g : Ω → E₂}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P :=
  memLp_one_iff_integrable.mp (hf.norm.mul (r := 1) hg.norm)

private lemma norm_add_sq_le_two' {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma memLp_finsetSum' {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

private lemma sq_sum_finset_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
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

private lemma norm_sum_finset_sq_le {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  exact h1.trans (sq_sum_finset_le_card_mul_sum_sq s fun i ↦ ‖f i‖)

private lemma sum_euclidean_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
private lemma sum_euclidean_ofLp {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j :=
  sum_euclidean_apply s f j

end Helpers

/-! ### Lemma 2: Second-moment bounds for $\overline{\Delta}_t$ -/

section Lemma2BoundDelta

private lemma memLp_noiseSum_of_var {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) :
    MemLp (fun ω ↦ ∑ i : Fin n, ∑ k ∈ Finset.range K,
      (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))) 2 P :=
  memLp_finsetSum' Finset.univ fun i _ ↦ memLp_finsetSum' (Finset.range K) fun k hk ↦
    (hvar.2.2.2.1 t ht i k (Finset.mem_range.mp hk)).2.1.sub
      (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
        (Finset.mem_range.mp hk).le).2

/-- **Lemma 2, Part 1 (repaired)**: local-gradient second-moment
bound for the client-averaged local update $\overline{\Delta}_t$ with factor `2` on the
deterministic-gradient sum term. -/
theorem avgDelta_norm_sq_bound_local {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t < T) :
    ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
      (2 * η_l ^ 2 / (n : ℝ) ^ 2) *
        ∫ ω, ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
          gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ∂P +
        (2 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 := by
  have hσ := hvar.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [avgDelta_def, CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, smul_zero, norm_zero, integral_zero, sq, mul_zero, div_zero, zero_mul,
      add_zero, le_refl]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let detSum : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ i : Fin n, ∑ k ∈ Finset.range K, gradF i (localTheta (θ t) g t η_l i k ω)
    let noiseSum : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
    have hdet_lp : MemLp detSum 2 P :=
      memLp_finsetSum' Finset.univ fun i _ ↦ memLp_finsetSum' (Finset.range K) fun k hk ↦
        (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
          (Finset.mem_range.mp hk).le).2
    have hnoise_lp : MemLp noiseSum 2 P := memLp_noiseSum_of_var hsmooth hvar ht
    have hsplit : ∀ ω, avgDelta (θ t) g t η_l K ω =
        (η_l / (n : ℝ)) • (detSum ω + noiseSum ω) := by
      intro ω
      simp only [avgDelta_def, localDelta_def, detSum, noiseSum, ← Finset.smul_sum,
        ← Finset.sum_add_distrib, add_sub_cancel, smul_smul, div_eq_mul_inv, mul_comm]
    have hpt : ∀ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ≤
        (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖detSum ω‖ ^ 2 +
          (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2 := by
      intro ω
      rw [hsplit ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h2 := norm_add_sq_le_two' (detSum ω) (noiseSum ω)
      have hcoeff : 0 ≤ (η_l / (n : ℝ)) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
      calc (η_l / (n : ℝ)) ^ 2 * ‖detSum ω + noiseSum ω‖ ^ 2
          ≤ (η_l / (n : ℝ)) ^ 2 * (2 * ‖detSum ω‖ ^ 2 + 2 * ‖noiseSum ω‖ ^ 2) := hmul
        _ = (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖detSum ω‖ ^ 2 +
              (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2 := by ring
    have hint_lhs : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp' (memLp_avgDelta hvar ht)
    have hint_det : Integrable (fun ω ↦ ‖detSum ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp' hdet_lp
    have hint_noise : Integrable (fun ω ↦ ‖noiseSum ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp' hnoise_lp
    have hint_rhs : Integrable (fun ω ↦
        (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖detSum ω‖ ^ 2 +
          (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2) P :=
      (hint_det.const_mul _).add (hint_noise.const_mul _)
    have hint_mono : ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
        (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖detSum ω‖ ^ 2 ∂P +
          (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖noiseSum ω‖ ^ 2 ∂P := by
      refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
      rw [integral_add (hint_det.const_mul _) (hint_noise.const_mul _),
        integral_const_mul, integral_const_mul]
    have hnoise_bd := integral_norm_sum_sq_clients_le hsmooth hvar ht
    have hcoeff_nonneg : 0 ≤ 2 * η_l ^ 2 / (n : ℝ) ^ 2 := by positivity
    have hnoise_mul : (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖noiseSum ω‖ ^ 2 ∂P ≤
        (2 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 := by
      calc (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖noiseSum ω‖ ^ 2 ∂P
          ≤ (2 * η_l ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * (K : ℝ) * σ ^ 2) :=
              mul_le_mul_of_nonneg_left hnoise_bd hcoeff_nonneg
        _ = (2 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 := by
              field_simp [hn_pos.ne']
    linarith

/-- **Lemma 2, Part 2**: global-gradient second-moment bound for the
client-averaged local update $\overline{\Delta}_t$ when $8 K L \eta_l \le 1$. -/
theorem avgDelta_norm_sq_bound {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) :
    ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
      (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
        ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
        20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hL := hsmooth.1
  have hg_nonneg : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [avgDelta_def, CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    positivity
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [avgDelta_def, localDelta_def, Finset.range_zero, Finset.sum_empty, smul_zero,
        Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hth0_aem : AEStronglyMeasurable (θ t) P :=
        ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable
      have havg_lp := memLp_clientAvgGrad_of_memLp hsmooth hth0_aem (hvar.2.2.1 t ht).2
      let noiseSum : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
        ∑ i : Fin n, ∑ k ∈ Finset.range K,
          (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
      let driftSum : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
        ∑ i : Fin n, ∑ k ∈ Finset.range K,
          (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
      have hnoise_lp : MemLp noiseSum 2 P := memLp_noiseSum_of_var hsmooth hvar ht
      have hdrift_lp : MemLp driftSum 2 P :=
        memLp_finsetSum' Finset.univ fun i _ ↦ memLp_finsetSum' (Finset.range K) fun k hk ↦
          (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
            (Finset.mem_range.mp hk).le).2.sub
            (memLp_gradF_of_memLp hsmooth hth0_aem (hvar.2.2.1 t ht).2 i)
      have hsplit : ∀ ω, avgDelta (θ t) g t η_l K ω =
          (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) +
            (η_l / (n : ℝ)) • (noiseSum ω + driftSum ω) := by
        intro ω
        have hk_grad : (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) =
            (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ _k ∈ Finset.range K, gradF i (θ t ω) := by
          ext j
          simp only [clientAvgGrad_def, Finset.sum_const, Finset.card_range,
            PiLp.smul_apply, sum_euclidean_ofLp, smul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hk_grad, ← smul_add]
        simp only [avgDelta_def, localDelta_def, noiseSum, driftSum, ← Finset.smul_sum,
          ← Finset.sum_add_distrib, smul_smul, div_eq_mul_inv]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          abel
      have hpt : ∀ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ≤
          2 * η_l ^ 2 * (K : ℝ) ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2 +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖driftSum ω‖ ^ 2 := by
        intro ω
        have h1 := norm_add_sq_le_two' ((η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω))
          ((η_l / (n : ℝ)) • (noiseSum ω + driftSum ω))
        rw [← hsplit ω, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs] at h1
        have h2 := norm_add_sq_le_two' (noiseSum ω) (driftSum ω)
        have hnonneg2 : 0 ≤ (η_l / (n : ℝ)) ^ 2 := sq_nonneg _
        have hmul2 := mul_le_mul_of_nonneg_left h2 hnonneg2
        calc ‖avgDelta (θ t) g t η_l K ω‖ ^ 2
            ≤ 2 * ((η_l * (K : ℝ)) ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) +
                2 * ((η_l / (n : ℝ)) ^ 2 * ‖noiseSum ω + driftSum ω‖ ^ 2) := h1
          _ ≤ 2 * ((η_l * (K : ℝ)) ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) +
                2 * ((η_l / (n : ℝ)) ^ 2 * (2 * ‖noiseSum ω‖ ^ 2 + 2 * ‖driftSum ω‖ ^ 2)) := by
                linarith
          _ = 2 * η_l ^ 2 * (K : ℝ) ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
                (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2 +
                (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖driftSum ω‖ ^ 2 := by ring
      have hint_lhs : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp' (memLp_avgDelta hvar ht)
      have hint_avg : Integrable (fun ω ↦ ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
        integrable_norm_sq_of_memLp' havg_lp
      have hint_noise : Integrable (fun ω ↦ ‖noiseSum ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp' hnoise_lp
      have hint_drift : Integrable (fun ω ↦ ‖driftSum ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp' hdrift_lp
      have hint_12 : Integrable (fun ω ↦
          2 * η_l ^ 2 * (K : ℝ) ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2) P :=
        (hint_avg.const_mul _).add (hint_noise.const_mul _)
      have hint_rhs : Integrable (fun ω ↦
          (2 * η_l ^ 2 * (K : ℝ) ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖noiseSum ω‖ ^ 2) +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ‖driftSum ω‖ ^ 2) P :=
        hint_12.add (hint_drift.const_mul _)
      have hint_mono : ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
          2 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖noiseSum ω‖ ^ 2 ∂P +
            (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖driftSum ω‖ ^ 2 ∂P := by
        refine (integral_mono hint_lhs hint_rhs fun ω ↦ by linarith [hpt ω]).trans_eq ?_
        rw [integral_add hint_12 (hint_drift.const_mul _),
          integral_add (hint_avg.const_mul _) (hint_noise.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hnoise_bd := integral_norm_sum_sq_clients_le hsmooth hvar ht
      have hcoeff_nonneg : 0 ≤ 4 * η_l ^ 2 / (n : ℝ) ^ 2 := by positivity
      have hterm2 : (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖noiseSum ω‖ ^ 2 ∂P ≤
          (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 := by
        calc (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖noiseSum ω‖ ^ 2 ∂P
            ≤ (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * (K : ℝ) * σ ^ 2) :=
                mul_le_mul_of_nonneg_left hnoise_bd hcoeff_nonneg
          _ = (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 := by
                field_simp [hn_pos.ne']
      have hdrift_pt : ∀ ω, ‖driftSum ω‖ ^ 2 ≤
          (n : ℝ) * (K : ℝ) * L ^ 2 * ∑ i : Fin n, ∑ k ∈ Finset.range K,
            ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
        intro ω
        have h1 := norm_sum_finset_sq_le Finset.univ fun i : Fin n ↦
          ∑ k ∈ Finset.range K, (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
        rw [Finset.card_univ, Fintype.card_fin] at h1
        have h2 : ∀ i : Fin n,
            ‖∑ k ∈ Finset.range K,
              (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))‖ ^ 2 ≤
            (K : ℝ) * L ^ 2 * ∑ k ∈ Finset.range K,
              ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
          intro i
          have hk1 := norm_sum_finset_sq_le (Finset.range K) fun k ↦
            gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω)
          rw [Finset.card_range] at hk1
          have hk2 : ∑ k ∈ Finset.range K,
              ‖gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω)‖ ^ 2 ≤
              L ^ 2 * ∑ k ∈ Finset.range K,
                ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hlip := (hsmooth.2 i).lipschitz (localTheta (θ t) g t η_l i k ω) (θ t ω)
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
          nlinarith
        have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ h2 i
        rw [← Finset.mul_sum] at hsum2
        dsimp only [driftSum]
        nlinarith
      have hdiff_int : ∀ i : Fin n, ∀ k ∈ Finset.range K,
          Integrable (fun ω ↦ ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) P := fun i k hk ↦
        integrable_norm_sq_of_memLp'
          ((stronglyMeasurable_and_memLp_localTheta hvar ht i (Finset.mem_range.mp hk).le).2.sub
            (hvar.2.2.1 t ht).2)
      have hdrift_int_bd : ∫ ω, ‖driftSum ω‖ ^ 2 ∂P ≤
          (n : ℝ) * (K : ℝ) * L ^ 2 * ∑ i : Fin n, ∑ k ∈ Finset.range K,
            ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P := by
        have hint_sum : Integrable (fun ω ↦ (n : ℝ) * (K : ℝ) * L ^ 2 *
            ∑ i : Fin n, ∑ k ∈ Finset.range K,
              ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) P :=
          (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk).const_mul _
        refine (integral_mono hint_drift hint_sum hdrift_pt).trans_eq ?_
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk
      have hcons_sum : ∑ i : Fin n, ∑ k ∈ Finset.range K,
          ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
          (n : ℝ) * (K : ℝ) *
            (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
              30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
        rw [Finset.sum_comm]
        have hk_bd : ∀ k ∈ Finset.range K,
            ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
            (n : ℝ) * (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
              30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
          intro k hk
          have h1 := consensus_error_bound hsmooth hvar hη_l_nonneg hη_l ht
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
                (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                  30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) :=
                Finset.sum_le_sum hk_bd
          _ = (n : ℝ) * (K : ℝ) *
                (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                  30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                ring
      have hnKL_nonneg : 0 ≤ (n : ℝ) * (K : ℝ) * L ^ 2 := by positivity
      have hterm3 : (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖driftSum ω‖ ^ 2 ∂P ≤
          120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
        calc (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ∫ ω, ‖driftSum ω‖ ^ 2 ∂P
            ≤ (4 * η_l ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * (K : ℝ) * L ^ 2 *
                ((n : ℝ) * (K : ℝ) *
                  (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                    30 * η_l ^ 2 * (K : ℝ) ^ 2 *
                      ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P))) :=
                mul_le_mul_of_nonneg_left
                  (hdrift_int_bd.trans (mul_le_mul_of_nonneg_left hcons_sum hnKL_nonneg))
                  hcoeff_nonneg
          _ = 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 *
                ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
                20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
                field_simp [hn_pos.ne']
                ring
      linarith

/-- Counterexample refuting Lemma 2, Part 1 without the factor-`2`
penalty: on $\Omega = \mathrm{Fin}\,2 \to \mathrm{Bool}$ with uniform probability measure, $n = 1$,
$d = 1$, $K = 2$, $L = 1$, $\sigma = 1$, $\sigma_g = 0$, $f_0(\theta) = 1 + \cos(\theta_0)$
(which attains its global minimum at $\theta^* = \pi e_0$), $\theta_0 = 0$,
$g_{0,0}^{(k)}(\omega, x) = \nabla f_0(x) + \xi_k(\omega) e_0$ with independent Rademacher
$\xi_0, \xi_1 \in \{\pm 1\}$, and $\eta_l = 1/16$ (satisfying $8 K L \eta_l \le 1$),
$\mathbb{E}[\|\overline{\Delta}_0\|^2] = \eta_l^2((1 + \sin \eta_l)^2 + 1) >
\eta_l^2(\sin^2 \eta_l + 2) = \frac{\eta_l^2}{n^2}\mathbb{E}[\|\sum_{i,k} \nabla
f_i(\theta_{0,i}^{(k)})\|^2] + \frac{\eta_l^2 K}{n}\sigma^2$. -/
theorem exists_lemma2_part1_counterexample :
    let Ω := Fin 2 → Bool
    let p : PMF Ω := PMF.ofFintype (fun _ : Ω ↦ (1 / 4 : ℝ≥0∞)) (by
      have hcard : Fintype.card Ω = 4 := by decide
      simp only [one_div, sum_const, card_univ, nsmul_eq_mul, hcard]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    let P : Measure Ω := p.toMeasure
    let n : ℕ := 1
    let d : ℕ := 1
    let K : ℕ := 2
    let L : ℝ := 1
    let σ : ℝ := 1
    let σ_g : ℝ := 0
    let η_l : ℝ := 1 / 16
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ θ ↦ 1 + Real.cos (θ 0)
    let gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ θ ↦ EuclideanSpace.single 0 (-Real.sin (θ 0))
    let g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ _ k ω x ↦ gradF 0 x +
        EuclideanSpace.single 0 (if (if k = 0 then ω 0 else ω 1) then (1 : ℝ) else -1)
    let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      { seq := fun m ↦ match m with
          | 0 => ⊥
          | 1 => MeasurableSpace.comap (fun ω : Ω ↦ ω 0) ⊤
          | _ + 2 => ⊤
        mono' := by
          intro a b hab
          rcases a with _ | _ | a
          · exact bot_le
          · rcases b with _ | _ | b
            · omega
            · exact le_rfl
            · exact le_top
          · rcases b with _ | _ | b
            · omega
            · omega
            · exact le_rfl
        le' := by
          intro m
          rcases m with _ | _ | m
          · exact bot_le
          · intro s _; exact MeasurableSet.of_discrete
          · intro s _; exact MeasurableSet.of_discrete }
    IsProbabilityMeasure P ∧
      IsSmoothClients L f gradF ∧
      IsMinOn (clientAvgObj f) Set.univ (EuclideanSpace.single 0 Real.pi) ∧
      HasBoundedVariance P ℱ gradF g θ 1 K η_l σ σ_g ∧
      0 ≤ η_l ∧ 8 * (K : ℝ) * L * η_l ≤ 1 ∧
      (η_l ^ 2 / (n : ℝ) ^ 2) *
          ∫ ω, ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
            gradF i (localTheta (θ 0) g 0 η_l i k ω)‖ ^ 2 ∂P +
          (η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 <
        ∫ ω, ‖avgDelta (θ 0) g 0 η_l K ω‖ ^ 2 ∂P := by
  intro Ω p P n d K L σ σ_g η_l f gradF g θ ℱ
  have hsingle0 : ∀ r : ℝ, (EuclideanSpace.single (0 : Fin 1) r) 0 = r := fun r ↦ by
    simp
  have hsmooth : IsSmoothClients L f gradF := by
    refine ⟨zero_le_one, fun _ ↦ ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
    · have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
          (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
        have hproj : HasFDerivAt (EuclideanSpace.proj (0 : Fin 1))
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
          ContinuousLinearMap.hasFDerivAt _
        refine hproj.congr_fderiv ?_
        ext v
        rw [innerSL_apply_apply, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hsingle0]
        simp [EuclideanSpace.proj]
      have hcos : HasDerivAt (fun r : ℝ ↦ 1 + Real.cos r) (-Real.sin (x 0)) (x 0) := by
        convert (hasDerivAt_const (x 0) (1 : ℝ)).add (Real.hasDerivAt_cos (x 0)) using 1
        ring
      refine (hcos.comp_hasFDerivAt x hcoord).congr_fderiv ?_
      ext v
      rw [smul_apply, smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply,
        PiLp.inner_apply, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton, hsingle0, hsingle0]
      simp [mul_comm]
    · have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| :=
        Real.abs_sin_sub_sin_le (x 0) (y 0)
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
      have hnorm_sq : ‖gradF 0 x - gradF 0 y‖ ^ 2 = (Real.sin (x 0) - Real.sin (y 0)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [gradF]
        ring
      have hle : |Real.sin (x 0) - Real.sin (y 0)| ≤ ‖x - y‖ := hsin.trans hcoord
      have hsq : ‖gradF 0 x - gradF 0 y‖ ^ 2 ≤ (1 * ‖x - y‖) ^ 2 := by
        rw [hnorm_sq, one_mul, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (x 0) - Real.sin (y 0))]) hle
      exact le_of_sq_le_sq hsq (by positivity)
  have hmin : IsMinOn (clientAvgObj f) Set.univ (EuclideanSpace.single 0 Real.pi) := by
    intro x _
    change clientAvgObj f (EuclideanSpace.single 0 Real.pi) ≤ clientAvgObj f x
    have h1 : clientAvgObj f (EuclideanSpace.single 0 Real.pi) = 0 := by
      rw [clientAvgObj_def]
      simp only [n, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, f]
      rw [hsingle0 Real.pi, Real.cos_pi]
      ring
    have h2 : clientAvgObj f x = 1 + Real.cos (x.ofLp 0) := by
      rw [clientAvgObj_def]
      simp only [n, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, f]
    rw [h1, h2]
    linarith [Real.neg_one_le_cos (x.ofLp 0)]
  let bit : ℕ → Ω → Bool := fun k' ω ↦ if k' = 0 then ω 0 else ω 1
  have hvar : HasBoundedVariance P ℱ gradF g θ 1 K η_l σ σ_g := by
    refine ⟨zero_le_one, le_rfl, fun t _ ↦ ?_, fun t _ i k hk ↦ ?_,
      fun t _ k _ i j hij ↦ absurd (Subsingleton.elim i j) hij, fun t _ ↦ ?_⟩
    · refine ⟨stronglyMeasurable_const, memLp_const _⟩
    · let rad : ℕ → Ω → ℝ := fun k' ω ↦ if bit k' ω then (1 : ℝ) else -1
      have hdiff_eq : ∀ k' ω, localGrad (θ t) g t η_l i k' ω -
          gradF i (localTheta (θ t) g t η_l i k' ω) =
          EuclideanSpace.single 0 (rad k' ω) := fun k' ω ↦ by
        simp only [localGrad_def, g, rad, bit]
        abel
      have hgf_sm : StronglyMeasurable[ℱ (t * K + k)]
          (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) := by
        have ht0 : t = 0 := by omega
        subst ht0
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
        · have hk0' : k = 0 := by omega
          subst hk0'
          change StronglyMeasurable[ℱ (0 * K + 0)] (fun _ ↦ gradF i 0)
          exact stronglyMeasurable_const
        · have hk1' : k = 1 := hk1
          subst hk1'
          refine Measurable.stronglyMeasurable ?_
          have hcomp : (fun ω ↦ gradF i (localTheta (θ 0) g 0 η_l i 1 ω)) =
              (fun b : Bool ↦ EuclideanSpace.single (0 : Fin 1)
                (if b then Real.sin η_l else -Real.sin η_l)) ∘
                (fun ω : Ω ↦ ω 0) := by
            ext ω j
            fin_cases j
            cases h0 : ω 0 <;>
              simp [localTheta_succ, localTheta_zero, g, gradF, θ, Real.sin_neg, h0]
          rw [hcomp]
          have hm1 : Measurable[⊤] (fun b : Bool ↦ EuclideanSpace.single (0 : Fin 1)
              (if b then Real.sin η_l else -Real.sin η_l)) := fun _ _ ↦ trivial
          exact hm1.comp (comap_measurable fun ω : Ω ↦ ω 0)
      have hnoise_sm : StronglyMeasurable[ℱ (t * K + k + 1)]
          (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad k ω)) := by
        have ht0 : t = 0 := by omega
        subst ht0
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
        · have hk0' : k = 0 := by omega
          subst hk0'
          refine Measurable.stronglyMeasurable ?_
          have hcomp : (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad 0 ω)) =
              (fun b : Bool ↦ EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else -1)) ∘
                (fun ω : Ω ↦ ω 0) := rfl
          rw [hcomp]
          have hm1 : Measurable[⊤] (fun b : Bool ↦
              EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else -1)) := fun _ _ ↦ trivial
          exact hm1.comp (comap_measurable fun ω : Ω ↦ ω 0)
        · have hk1' : k = 1 := hk1
          subst hk1'
          have htop : ℱ (0 * K + 1 + 1) = ⊤ := rfl
          rw [htop]
          have hm1 : Measurable[⊤] (fun ω : Ω ↦ EuclideanSpace.single (0 : Fin 1) (rad 1 ω)) :=
            fun _ _ ↦ trivial
          exact hm1.stronglyMeasurable
      have hgrad_sm : StronglyMeasurable[ℱ (t * K + k + 1)] (localGrad (θ t) g t η_l i k) := by
        have hfun : localGrad (θ t) g t η_l i k =
            (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) +
              (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad k ω)) := by
          ext ω
          rw [Pi.add_apply, ← hdiff_eq k ω, add_sub_cancel]
        rw [hfun]
        exact (hgf_sm.mono (ℱ.mono (Nat.le_succ _))).add hnoise_sm
      have hgrad_lp : MemLp (localGrad (θ t) g t η_l i k) 2 P := by
        have hbd : ∀ ω, ‖localGrad (θ t) g t η_l i k ω‖ ≤ (2 : ℝ) := by
          intro ω
          rw [localGrad_def]
          dsimp only [g]
          have h1 : ‖gradF 0 (localTheta (θ t) g t η_l i k ω)‖ ≤ 1 := by
            simp [gradF, Real.abs_sin_le_one]
          have h2 : ‖EuclideanSpace.single (0 : Fin 1) (rad k ω)‖ ≤ 1 := by
            have habs : |rad k ω| = 1 := by
              dsimp only [rad]
              cases bit k ω <;> norm_num
            simp [habs]
          change ‖gradF 0 (localTheta (θ t) g t η_l i k ω) +
              EuclideanSpace.single (0 : Fin 1) (rad k ω)‖ ≤ 2
          calc ‖gradF 0 (localTheta (θ t) g t η_l i k ω) +
                EuclideanSpace.single (0 : Fin 1) (rad k ω)‖
              ≤ ‖gradF 0 (localTheta (θ t) g t η_l i k ω)‖ +
                ‖EuclideanSpace.single (0 : Fin 1) (rad k ω)‖ := norm_add_le _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num
        exact MemLp.of_bound (hgrad_sm.mono (ℱ.le _)).aestronglyMeasurable 2 (ae_of_all P hbd)
      refine ⟨hgrad_sm, hgrad_lp, ?_, ?_⟩
      · have hnoise_lp : MemLp (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad k ω)) 2 P := by
          refine MemLp.of_bound (hnoise_sm.mono (ℱ.le _)).aestronglyMeasurable 1
            (ae_of_all P fun ω ↦ ?_)
          have habs : |rad k ω| = 1 := by
            dsimp only [rad]
            cases bit k ω <;> norm_num
          simp [habs]
        have hgf_lp : MemLp (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) 2 P := by
          refine MemLp.of_bound (hgf_sm.mono (ℱ.le _)).aestronglyMeasurable 1
            (ae_of_all P fun ω ↦ ?_)
          simp [gradF, Real.abs_sin_le_one]
        have hce0 : (0 : Ω → EuclideanSpace ℝ (Fin 1)) =ᵐ[P]
            P[fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad k ω) | ℱ (t * K + k)] := by
          refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
            (hnoise_lp.integrable one_le_two) (fun _ _ _ ↦ integrable_zero _ _ _) ?_
            stronglyMeasurable_zero.aestronglyMeasurable
          intro s hs _
          simp only [Pi.zero_apply, integral_zero]
          have ht0 : t = 0 := by omega
          subst ht0
          rw [← integral_indicator (ℱ.le (0 * K + k) s hs)]
          dsimp only [P]
          rw [PMF.integral_eq_sum]
          have hsum_zero :
              (∑ ω : Ω, (p ω).toReal •
                s.indicator (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad k ω)) ω) = 0 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
            · have hk0' : k = 0 := by omega
              subst hk0'
              have hp_const : ∀ ω : Ω, (p ω).toReal = 1 / 4 := fun ω ↦ by
                rw [PMF.ofFintype_apply]
                norm_num
              simp_rw [hp_const, ← Finset.smul_sum]
              have hbot : s = ∅ ∨ s = Set.univ := MeasurableSpace.measurableSet_bot_iff.mp hs
              rcases hbot with hs_eq | hs_eq
              · rw [hs_eq]
                simp
              · rw [hs_eq]
                simp only [Set.indicator_univ]
                let flip0 : Ω ≃ Ω :=
                  { toFun := fun ω j ↦ if j = 0 then !(ω 0) else ω j
                    invFun := fun ω j ↦ if j = 0 then !(ω 0) else ω j
                    left_inv := fun ω ↦ by ext j; by_cases hj : j = 0 <;> simp [hj]
                    right_inv := fun ω ↦ by ext j; by_cases hj : j = 0 <;> simp [hj] }
                have hneg : (∑ ω : Ω, EuclideanSpace.single (0 : Fin 1) (rad 0 ω)) =
                    -∑ ω : Ω, EuclideanSpace.single (0 : Fin 1) (rad 0 ω) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Fintype.sum_equiv flip0 _ _ fun ω ↦ ?_
                  ext j
                  fin_cases j
                  cases h0 : ω 0 <;> simp [rad, bit, flip0, h0]
                have h2 :
                    (2 : ℝ) • (∑ ω : Ω, EuclideanSpace.single (0 : Fin 1) (rad 0 ω)) = 0 := by
                  rw [two_smul]
                  nth_rw 2 [hneg]
                  exact add_neg_cancel _
                have hself : ∑ ω : Ω, EuclideanSpace.single (0 : Fin 1) (rad 0 ω) = 0 := by
                  simpa using h2
                rw [hself, smul_zero]
            · have hk1' : k = 1 := hk1
              subst hk1'
              obtain ⟨A, -, hA⟩ := hs
              let flip1 : Ω ≃ Ω :=
                { toFun := fun ω j ↦ if j = 1 then !(ω 1) else ω j
                  invFun := fun ω j ↦ if j = 1 then !(ω 1) else ω j
                  left_inv := fun ω ↦ by ext j; by_cases hj : j = 1 <;> simp [hj]
                  right_inv := fun ω ↦ by ext j; by_cases hj : j = 1 <;> simp [hj] }
              have hmem : ∀ ω : Ω, flip1 ω ∈ s ↔ ω ∈ s := fun ω ↦ by
                rw [← hA]
                simp [Set.mem_preimage, flip1]
              have hneg :
                  (∑ ω : Ω, (p ω).toReal •
                    s.indicator (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad 1 ω)) ω) =
                  -∑ ω : Ω, (p ω).toReal •
                    s.indicator (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad 1 ω)) ω := by
                rw [← Finset.sum_neg_distrib]
                refine Fintype.sum_equiv flip1 _ _ fun ω ↦ ?_
                have hpmf : (p (flip1 ω)).toReal = (p ω).toReal := rfl
                rw [hpmf]
                by_cases hω : ω ∈ s
                · have hω' : flip1 ω ∈ s := (hmem ω).mpr hω
                  rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω, ← smul_neg]
                  congr 1
                  ext j
                  fin_cases j
                  cases h1 : ω 1 <;> simp [rad, bit, flip1, h1]
                · have hω' : flip1 ω ∉ s := fun h ↦ hω ((hmem ω).mp h)
                  rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω, smul_zero, neg_zero]
              have h2 : (2 : ℝ) • (∑ ω : Ω, (p ω).toReal •
                  s.indicator (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad 1 ω)) ω) = 0 := by
                rw [two_smul]
                nth_rw 2 [hneg]
                exact add_neg_cancel _
              simpa using h2
          exact hsum_zero.symm
        have hfun : localGrad (θ t) g t η_l i k =
            (fun ω ↦ gradF i (localTheta (θ t) g t η_l i k ω)) +
              (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (rad k ω)) := by
          ext ω
          rw [Pi.add_apply, ← hdiff_eq k ω, add_sub_cancel]
        rw [hfun]
        refine (condExp_add (hgf_lp.integrable one_le_two) (hnoise_lp.integrable one_le_two)
          (ℱ (t * K + k))).trans ?_
        filter_upwards [ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _) hgf_sm
          (hgf_lp.integrable one_le_two))), hce0.symm] with ω h1 h2
        simp [h1, h2]
      · simp_rw [hdiff_eq]
        have hnorm1 : ∀ ω, ‖EuclideanSpace.single (0 : Fin 1) (rad k ω)‖ ^ 2 = (1 : ℝ) := by
          intro ω
          have habs : |rad k ω| = 1 := by
            dsimp only [rad]
            cases bit k ω <;> norm_num
          simp [habs]
        simp_rw [hnorm1]
        simp [σ]
    · simp [n, clientAvgGrad_def, σ_g]
  refine ⟨PMF.toMeasure.isProbabilityMeasure p, hsmooth, hmin, hvar, by norm_num [η_l],
    by norm_num [K, L, η_l], ?_⟩
  let ω00 : Ω := fun _ ↦ false
  let ω01 : Ω := fun j ↦ if j = 0 then false else true
  let ω10 : Ω := fun j ↦ if j = 0 then true else false
  let ω11 : Ω := fun _ ↦ true
  have huniv : (Finset.univ : Finset Ω) = {ω00, ω01, ω10, ω11} := by
    ext ω
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : ω 0 <;> cases h1 : ω 1
    · left; ext j; fin_cases j <;> simp [ω00, h0, h1]
    · right; left; ext j; fin_cases j <;> simp [ω01, h0, h1]
    · right; right; left; ext j; fin_cases j <;> simp [ω10, h0, h1]
    · right; right; right; ext j; fin_cases j <;> simp [ω11, h0, h1]
  have hp_val : ∀ ω : Ω, (p ω).toReal = 1 / 4 := fun ω ↦ by
    rw [PMF.ofFintype_apply]
    norm_num
  have hsum_4 : ∀ F : Ω → ℝ,
      (∑ ω : Ω, (p ω).toReal * F ω) =
      (1 / 4 : ℝ) * (F ω00 + F ω01 + F ω10 + F ω11) := by
    intro F
    simp_rw [hp_val, ← Finset.mul_sum, huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hrhs_eval :
      (η_l ^ 2 / (n : ℝ) ^ 2) *
          ∫ ω, ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
            gradF i (localTheta (θ 0) g 0 η_l i k ω)‖ ^ 2 ∂P +
          (η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 =
        η_l ^ 2 * (Real.sin η_l ^ 2 + 2) := by
    dsimp only [P]
    rw [PMF.integral_eq_sum]
    simp_rw [smul_eq_mul, hsum_4]
    have hpt : ∀ ω : Ω,
        ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
          gradF i (localTheta (θ 0) g 0 η_l i k ω)‖ ^ 2 =
        Real.sin η_l ^ 2 := by
      intro ω
      have hvec : (∑ i : Fin n, ∑ k ∈ Finset.range K,
          gradF i (localTheta (θ 0) g 0 η_l i k ω)) =
          EuclideanSpace.single (0 : Fin 1)
            (if ω 0 then Real.sin η_l else -Real.sin η_l) := by
        ext j
        fin_cases j
        cases h0 : ω 0 <;> simp [n, K, Finset.sum_range_succ, localTheta_zero, localTheta_succ,
          θ, g, gradF, Real.sin_neg, h0]
      rw [hvec, EuclideanSpace.real_norm_sq_eq]
      cases ω 0 <;> simp
    simp_rw [hpt]
    norm_num [n, K, σ]
    ring
  have hlhs_eval :
      ∫ ω, ‖avgDelta (θ 0) g 0 η_l K ω‖ ^ 2 ∂P =
        η_l ^ 2 * ((1 + Real.sin η_l) ^ 2 + 1) := by
    dsimp only [P]
    rw [PMF.integral_eq_sum]
    simp_rw [smul_eq_mul, hsum_4]
    have hpt : ∀ ω : Ω, ‖avgDelta (θ 0) g 0 η_l K ω‖ ^ 2 =
        η_l ^ 2 * ((if ω 0 then (1 : ℝ) else -1) * (1 + Real.sin η_l) +
          (if ω 1 then (1 : ℝ) else -1)) ^ 2 := by
      intro ω
      have hvec : avgDelta (θ 0) g 0 η_l K ω =
          EuclideanSpace.single (0 : Fin 1) (η_l * ((if ω 0 then (1 : ℝ) else -1) *
            (1 + Real.sin η_l) + (if ω 1 then (1 : ℝ) else -1))) := by
        ext j
        fin_cases j
        cases h0 : ω 0 <;> cases h1 : ω 1 <;>
          simp [avgDelta_def, localDelta_def, n, K, Finset.sum_range_succ, localGrad_def,
            localTheta_zero, localTheta_succ, θ, g, gradF, Real.sin_neg, h0, h1] <;> ring
      rw [hvec, EuclideanSpace.real_norm_sq_eq]
      simp [mul_pow]
    simp_rw [hpt]
    simp [ω00, ω01, ω10, ω11]
    ring
  rw [hrhs_eval, hlhs_eval]
  have hη_lt : η_l < 2 := by norm_num [η_l]
  have hsin_pos : 0 < Real.sin η_l :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num [η_l]) (by linarith [Real.two_le_pi, hη_lt])
  have hη2_pos : 0 < η_l ^ 2 := by norm_num [η_l]
  nlinarith

end Lemma2BoundDelta

/-! ### Lemma 3: Inner-product drift bound -/

section Lemma3InnerProduct

private lemma sum_fin_coord_inner_eq {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫ = ∑ j : Fin d, a j * b j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Coordinate-weighted inner-product drift bound for $\mathcal{F}_{tK}$-measurable nonneg
weights $0 \le w_j \le M$:
$$\mathbb{E}\Bigl[\sum_{j=0}^{d-1} w_j^2 \nabla f(\theta_t)_j \bigl(-\overline{\Delta}_{t,j} +
\eta_l K \nabla f(\theta_t)_j\bigr)\Bigr] \le M^2 \Bigl(\frac{47\eta_l K}{64}
\mathbb{E}[\|\nabla f(\theta_t)\|^2] + \frac{5\eta_l^3 K^2 L^2}{2}
(\sigma^2 + 6 K \sigma_g^2)\Bigr).$$ -/
theorem inner_weighted_grad_avgDelta_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T)
    (w : Ω → EuclideanSpace ℝ (Fin d))
    (hw_sm : StronglyMeasurable[ℱ (t * K)] w)
    {M : ℝ} (hw_bd : ∀ ω j, 0 ≤ w ω j ∧ w ω j ≤ M) :
    ∫ ω, ∑ j : Fin d, (w ω j) ^ 2 * clientAvgGrad gradF (θ t ω) j *
        (-avgDelta (θ t) g t η_l K ω j + (η_l * (K : ℝ)) * clientAvgGrad gradF (θ t ω) j) ∂P ≤
      M ^ 2 * ((47 * η_l * (K : ℝ) / 64) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hL := hsmooth.1
  have hg_nonneg : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero]
    positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have havg0 : ∀ x, clientAvgGrad gradF x = 0 := fun x ↦ by
        ext j; simp [clientAvgGrad_def]
      simp only [havg0, PiLp.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
    · rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [avgDelta_def, localDelta_def]
      · rcases hη_l_nonneg.eq_or_lt with rfl | hη_l_pos
        · simp [avgDelta_def, localDelta_def]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
          have hth0_sm := (hvar.2.2.1 t ht).1
          have hth0_lp := (hvar.2.2.1 t ht).2
          have hth0_aem : AEStronglyMeasurable (θ t) P :=
            (hth0_sm.mono (ℱ.le _)).aestronglyMeasurable
          have havg_lp := memLp_clientAvgGrad_of_memLp hsmooth hth0_aem hth0_lp
          have havg_sm :
              StronglyMeasurable[ℱ (t * K)] (fun ω ↦ clientAvgGrad gradF (θ t ω)) :=
            (hasLipschitzGrad_clientAvg hsmooth).continuous_grad.comp_stronglyMeasurable hth0_sm
          have hM_nn : 0 ≤ M := by
            by_contra hM
            have hP1 : P Set.univ = 1 := measure_univ
            have hempty : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem
              fun ω _ ↦ hM ((hw_bd ω ⟨0, hd⟩).1.trans (hw_bd ω ⟨0, hd⟩).2)
            rw [hempty, measure_empty] at hP1
            exact zero_ne_one hP1
          let mulPair : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d) :=
            fun p ↦ WithLp.toLp 2 fun j ↦ (p.1 j) ^ 2 * p.2 j
          have hmulPair_cont : Continuous mulPair := by
            refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
            exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst).pow 2 |>.mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd)
          let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            mulPair (w ω, clientAvgGrad gradF (θ t ω))
          have hu_sm : StronglyMeasurable[ℱ (t * K)] u :=
            hmulPair_cont.comp_stronglyMeasurable (hw_sm.prodMk havg_sm)
          have hu_norm : ∀ ω, ‖u ω‖ ≤ M ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ := by
            intro ω
            have hsq : ‖u ω‖ ^ 2 ≤ (M ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
                Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp only [u, mulPair, mul_pow]
              have hw0 : 0 ≤ (w ω).ofLp j := (hw_bd ω j).1
              have hwM : (w ω).ofLp j ≤ M := (hw_bd ω j).2
              have hwj : ((w ω).ofLp j ^ 2) ^ 2 ≤ (M ^ 2) ^ 2 := by
                have h1 : (w ω).ofLp j ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) hwM
                exact sq_le_sq' (by linarith [sq_nonneg ((w ω).ofLp j)]) h1
              exact mul_le_mul_of_nonneg_right hwj (sq_nonneg _)
            exact le_of_sq_le_sq hsq (by positivity)
          have hu_lp : MemLp u 2 P :=
            memLp_two_of_norm_le_linear (hu_sm.mono (ℱ.le _)).aestronglyMeasurable
              havg_lp.norm 0 (M ^ 2) fun ω ↦ by
                rw [zero_add, Real.norm_of_nonneg (norm_nonneg _)]
                exact hu_norm ω
          let detDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
              (gradF i (θ t ω) - gradF i (localTheta (θ t) g t η_l i k ω))
          let noiseSum : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            ∑ i : Fin n, ∑ k ∈ Finset.range K,
              (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
          have hdet_lp : MemLp detDiff 2 P := by
            refine (memLp_finsetSum' Finset.univ fun i _ ↦ memLp_finsetSum' (Finset.range K)
              fun k hk ↦ ?_).const_smul (η_l / (n : ℝ))
            exact (memLp_gradF_of_memLp hsmooth hth0_aem hth0_lp i).sub
              (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
                (Finset.mem_range.mp hk).le).2
          have hnoise_lp : MemLp noiseSum 2 P := memLp_noiseSum_of_var hsmooth hvar ht
          have hvec_split : ∀ ω,
              -avgDelta (θ t) g t η_l K ω + (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) =
                detDiff ω + (-((η_l / (n : ℝ)) • noiseSum ω)) := by
            intro ω
            ext j
            simp only [avgDelta_def, localDelta_def, clientAvgGrad_def, detDiff, noiseSum,
              PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, sum_euclidean_ofLp,
              smul_eq_mul]
            simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            have hgrad_k :
                (∑ x : Fin n, (η_l * (K : ℝ)) * ((n : ℝ)⁻¹ * (gradF x (θ t ω)).ofLp j)) =
                ∑ i : Fin n, ∑ _k ∈ Finset.range K,
                  (η_l * (K : ℝ)) * ((n : ℝ)⁻¹ * (gradF i (θ t ω)).ofLp j) / (K : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hK_pos.ne']
            rw [hgrad_k, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hK_pos.ne', hn_pos.ne']
            ring
          have hnoise_orth : ∫ ω, ⟪u ω, -((η_l / (n : ℝ)) • noiseSum ω)⟫ ∂P = 0 := by
            let ξ : Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
              localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω)
            have hterm_zero : ∀ i : Fin n, ∀ k ∈ Finset.range K,
                ∫ ω, ⟪u ω, ξ i k ω⟫ ∂P = 0 := by
              intro i k hk
              have hk' := Finset.mem_range.mp hk
              have hu_sm_k : StronglyMeasurable[ℱ (t * K + k)] u :=
                hu_sm.mono (ℱ.mono (Nat.le_add_right (t * K) k))
              have hgf_sm := (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
                hk'.le).1
              have hgf_lp := (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
                hk'.le).2
              have hg_lp := (hvar.2.2.2.1 t ht i k hk').2.1
              have hξ_lp : MemLp (ξ i k) 2 P := hg_lp.sub hgf_lp
              have hξ_ce : P[ξ i k | ℱ (t * K + k)] =ᵐ[P] 0 := by
                refine (condExp_sub (hg_lp.integrable one_le_two) (hgf_lp.integrable one_le_two)
                  (ℱ (t * K + k))).trans ?_
                filter_upwards [(hvar.2.2.2.1 t ht i k hk').2.2.1,
                  ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _) hgf_sm
                    (hgf_lp.integrable one_le_two)))] with ω h1 h2
                simp [h1, h2]
              exact integral_inner_condExp_zero (ℱ.le _) hu_sm_k hu_lp hξ_lp hξ_ce
            have hint_ik : ∀ i : Fin n, ∀ k ∈ Finset.range K,
                Integrable (fun ω ↦ ⟪u ω, ξ i k ω⟫) P := fun i k hk ↦ by
              have hk' := Finset.mem_range.mp hk
              have hξ_lp : MemLp (ξ i k) 2 P :=
                (hvar.2.2.2.1 t ht i k hk').2.1.sub
                  (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk'.le).2
              refine Integrable.mono' (integrable_norm_mul_of_memLp' hu_lp hξ_lp)
                (hu_lp.aestronglyMeasurable.inner hξ_lp.aestronglyMeasurable)
                (ae_of_all P fun ω ↦ ?_)
              simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (ξ i k ω)
            have hexp : (fun ω ↦ ⟪u ω, -((η_l / (n : ℝ)) • noiseSum ω)⟫) =
                fun ω ↦ -(η_l / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
                  ⟪u ω, ξ i k ω⟫ := by
              ext ω
              simp only [noiseSum, ξ, inner_neg_right, inner_smul_right, inner_sum]
              ring
            rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum (Finset.range K) fun k hk ↦ hint_ik i k hk]
            have hsum0 : (∑ i : Fin n, ∫ ω, ∑ k ∈ Finset.range K, ⟪u ω, ξ i k ω⟫ ∂P) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                rw [integral_finsetSum (Finset.range K) fun k hk ↦ hint_ik i k hk]
                exact Finset.sum_eq_zero fun k hk ↦ hterm_zero i k hk
            rw [hsum0, mul_zero]
          have hint_det : Integrable (fun ω ↦ ⟪u ω, detDiff ω⟫) P := by
            refine Integrable.mono' (integrable_norm_mul_of_memLp' hu_lp hdet_lp)
              (hu_lp.aestronglyMeasurable.inner hdet_lp.aestronglyMeasurable)
              (ae_of_all P fun ω ↦ ?_)
            simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (detDiff ω)
          have hint_noise : Integrable (fun ω ↦ ⟪u ω, -((η_l / (n : ℝ)) • noiseSum ω)⟫) P := by
            have hnl : MemLp (fun ω ↦ -((η_l / (n : ℝ)) • noiseSum ω)) 2 P :=
              (hnoise_lp.const_smul (η_l / (n : ℝ))).neg
            refine Integrable.mono' (integrable_norm_mul_of_memLp' hu_lp hnl)
              (hu_lp.aestronglyMeasurable.inner hnl.aestronglyMeasurable)
              (ae_of_all P fun ω ↦ ?_)
            simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) _
          have hlhs_eq :
              (∫ ω, ∑ j : Fin d, (w ω j) ^ 2 * clientAvgGrad gradF (θ t ω) j *
                (-avgDelta (θ t) g t η_l K ω j +
                  (η_l * (K : ℝ)) * clientAvgGrad gradF (θ t ω) j) ∂P) =
              ∫ ω, ⟪u ω, detDiff ω⟫ ∂P := by
            have hpt : (fun ω ↦ ∑ j : Fin d, (w ω j) ^ 2 * clientAvgGrad gradF (θ t ω) j *
                (-avgDelta (θ t) g t η_l K ω j +
                  (η_l * (K : ℝ)) * clientAvgGrad gradF (θ t ω) j)) =
                fun ω ↦ ⟪u ω, detDiff ω⟫ + ⟪u ω, -((η_l / (n : ℝ)) • noiseSum ω)⟫ := by
              ext ω
              rw [← inner_add_right, ← hvec_split ω, sum_fin_coord_inner_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [u, mulPair]
            rw [hpt, integral_add hint_det hint_noise, hnoise_orth, add_zero]
          rw [hlhs_eq]
          let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            WithLp.toLp 2 fun j ↦ w ω j * clientAvgGrad gradF (θ t ω) j
          let b : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            WithLp.toLp 2 fun j ↦ w ω j * detDiff ω j
          have ha_lp : MemLp a 2 P := by
            have ha_sm : AEStronglyMeasurable a P := by
              have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
                  EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun j ↦ p.1 j * p.2 j) :=
                (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦
                  ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst).mul
                    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd))
              exact (hcont.comp_stronglyMeasurable (hw_sm.prodMk havg_sm)).mono
                (ℱ.le _)|>.aestronglyMeasurable
            refine memLp_two_of_norm_le_linear ha_sm havg_lp.norm 0 M fun ω ↦ ?_
            have hsq : ‖a ω‖ ^ 2 ≤ (M * ‖clientAvgGrad gradF (θ t ω)‖) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
                Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp only [a, mul_pow]
              have hw0 : 0 ≤ (w ω).ofLp j := (hw_bd ω j).1
              have hwM : (w ω).ofLp j ≤ M := (hw_bd ω j).2
              have hwj : (w ω).ofLp j ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) hwM
              exact mul_le_mul_of_nonneg_right hwj (sq_nonneg _)
            simpa using le_of_sq_le_sq hsq (by positivity)
          have hb_lp : MemLp b 2 P := by
            have hb_sm : AEStronglyMeasurable b P := by
              have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
                  EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun j ↦ p.1 j * p.2 j) :=
                (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦
                  ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst).mul
                    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd))
              exact hcont.comp_aestronglyMeasurable
                ((hw_sm.mono (ℱ.le _)).aestronglyMeasurable.prodMk hdet_lp.aestronglyMeasurable)
            refine memLp_two_of_norm_le_linear hb_sm hdet_lp.norm 0 M fun ω ↦ ?_
            have hsq : ‖b ω‖ ^ 2 ≤ (M * ‖detDiff ω‖) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
                Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp only [b, mul_pow]
              have hw0 : 0 ≤ (w ω).ofLp j := (hw_bd ω j).1
              have hwM : (w ω).ofLp j ≤ M := (hw_bd ω j).2
              have hwj : (w ω).ofLp j ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) hwM
              exact mul_le_mul_of_nonneg_right hwj (sq_nonneg _)
            simpa using le_of_sq_le_sq hsq (by positivity)
          have hpt_young : ∀ ω, ⟪u ω, detDiff ω⟫ ≤
              (η_l * (K : ℝ) / 2) * (M ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) +
                (1 / (2 * η_l * (K : ℝ))) * (M ^ 2 * ‖detDiff ω‖ ^ 2) := by
            intro ω
            have hinner_ab : ⟪u ω, detDiff ω⟫ = ⟪a ω, b ω⟫ := by
              rw [sum_fin_coord_inner_eq, sum_fin_coord_inner_eq]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [u, mulPair, a, b]
              ring
            have hηK_pos : 0 < η_l * (K : ℝ) := mul_pos hη_l_pos hK_pos
            have hyoung : ⟪a ω, b ω⟫ ≤
                (η_l * (K : ℝ) / 2) * ‖a ω‖ ^ 2 + (1 / (2 * η_l * (K : ℝ))) * ‖b ω‖ ^ 2 := by
              have h0 : 0 ≤ ‖(Real.sqrt (η_l * (K : ℝ))) • a ω -
                  (Real.sqrt (η_l * (K : ℝ)))⁻¹ • b ω‖ ^ 2 := sq_nonneg _
              rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, mul_pow,
                inv_pow, Real.sq_sqrt hηK_pos.le, inner_smul_left, inner_smul_right] at h0
              simp only [conj_trivial] at h0
              have hsq_rt : Real.sqrt (η_l * (K : ℝ)) * (Real.sqrt (η_l * (K : ℝ)))⁻¹ = 1 :=
                mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hηK_pos)
              have h1 : Real.sqrt (η_l * (K : ℝ)) *
                  ((Real.sqrt (η_l * (K : ℝ)))⁻¹ * ⟪a ω, b ω⟫) = ⟪a ω, b ω⟫ := by
                rw [← mul_assoc, hsq_rt, one_mul]
              have hinv : (η_l * (K : ℝ))⁻¹ = 2 * (1 / (2 * η_l * (K : ℝ))) := by
                field_simp [hηK_pos.ne']
              rw [h1, hinv] at h0
              linarith
            have ha_sq : ‖a ω‖ ^ 2 ≤ M ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp only [a, mul_pow]
              have hw0 : 0 ≤ (w ω).ofLp j := (hw_bd ω j).1
              have hwM : (w ω).ofLp j ≤ M := (hw_bd ω j).2
              exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hwM) (sq_nonneg _)
            have hb_sq : ‖b ω‖ ^ 2 ≤ M ^ 2 * ‖detDiff ω‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp only [b, mul_pow]
              have hw0 : 0 ≤ (w ω).ofLp j := (hw_bd ω j).1
              have hwM : (w ω).ofLp j ≤ M := (hw_bd ω j).2
              exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hwM) (sq_nonneg _)
            have hc1 : 0 ≤ η_l * (K : ℝ) / 2 := by positivity
            have hc2 : 0 ≤ 1 / (2 * η_l * (K : ℝ)) := by positivity
            linarith [mul_le_mul_of_nonneg_left ha_sq hc1, mul_le_mul_of_nonneg_left hb_sq hc2]
          have hint_avg : Integrable (fun ω ↦ ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) P :=
            integrable_norm_sq_of_memLp' havg_lp
          have hint_det_sq : Integrable (fun ω ↦ ‖detDiff ω‖ ^ 2) P :=
            integrable_norm_sq_of_memLp' hdet_lp
          have hint_rhs : Integrable (fun ω ↦
              (η_l * (K : ℝ) / 2) * (M ^ 2 * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2) +
                (1 / (2 * η_l * (K : ℝ))) * (M ^ 2 * ‖detDiff ω‖ ^ 2)) P :=
            ((hint_avg.const_mul _).const_mul _).add ((hint_det_sq.const_mul _).const_mul _)
          have hint_mono : ∫ ω, ⟪u ω, detDiff ω⟫ ∂P ≤
              M ^ 2 * ((η_l * (K : ℝ) / 2) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
                (1 / (2 * η_l * (K : ℝ))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P) := by
            refine (integral_mono hint_det hint_rhs hpt_young).trans_eq ?_
            rw [integral_add ((hint_avg.const_mul _).const_mul _)
              ((hint_det_sq.const_mul _).const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
            ring
          have hdet_pt : ∀ ω, ‖detDiff ω‖ ^ 2 ≤
              (η_l ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * (K : ℝ) * L ^ 2 *
                ∑ i : Fin n, ∑ k ∈ Finset.range K,
                  ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) := by
            intro ω
            dsimp only [detDiff]
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
            have hpow : (η_l / (n : ℝ)) ^ 2 = η_l ^ 2 / (n : ℝ) ^ 2 := by ring
            rw [hpow]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 := norm_sum_finset_sq_le Finset.univ fun i : Fin n ↦
              ∑ k ∈ Finset.range K, (gradF i (θ t ω) - gradF i (localTheta (θ t) g t η_l i k ω))
            rw [Finset.card_univ, Fintype.card_fin] at h1
            have h2 : ∀ i : Fin n,
                ‖∑ k ∈ Finset.range K,
                  (gradF i (θ t ω) - gradF i (localTheta (θ t) g t η_l i k ω))‖ ^ 2 ≤
                (K : ℝ) * L ^ 2 * ∑ k ∈ Finset.range K,
                  ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
              intro i
              have hk1 := norm_sum_finset_sq_le (Finset.range K) fun k ↦
                gradF i (θ t ω) - gradF i (localTheta (θ t) g t η_l i k ω)
              rw [Finset.card_range] at hk1
              have hk2 : ∑ k ∈ Finset.range K,
                  ‖gradF i (θ t ω) - gradF i (localTheta (θ t) g t η_l i k ω)‖ ^ 2 ≤
                  L ^ 2 * ∑ k ∈ Finset.range K,
                    ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have hlip := (hsmooth.2 i).lipschitz (θ t ω) (localTheta (θ t) g t η_l i k ω)
                rw [norm_sub_rev (θ t ω)] at hlip
                simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
              nlinarith
            have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ h2 i
            rw [← Finset.mul_sum] at hsum2
            nlinarith
          have hdiff_int : ∀ i : Fin n, ∀ k ∈ Finset.range K,
              Integrable (fun ω ↦ ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) P := fun i k hk ↦
            integrable_norm_sq_of_memLp'
              ((stronglyMeasurable_and_memLp_localTheta hvar ht i
                (Finset.mem_range.mp hk).le).2.sub (hvar.2.2.1 t ht).2)
          have hdet_int_bd : ∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
              (η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
                ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P := by
            let rhs : Ω → ℝ := fun ω ↦
              (η_l ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * (K : ℝ) * L ^ 2 *
                ∑ i : Fin n, ∑ k ∈ Finset.range K,
                  ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2)
            have hint_r : Integrable rhs P :=
              ((integrable_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum (Finset.range K) fun k hk ↦
                  hdiff_int i k hk).const_mul _).const_mul _
            refine (integral_mono hint_det_sq hint_r hdet_pt).trans_eq ?_
            dsimp only [rhs]
            rw [integral_const_mul, integral_const_mul,
              integral_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk]
            have hsum_eq : (∑ i : Fin n, ∫ ω, ∑ k ∈ Finset.range K,
                ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P) =
                ∑ i : Fin n, ∑ k ∈ Finset.range K,
                  ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P :=
              Finset.sum_congr rfl fun i _ ↦
                integral_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk
            rw [hsum_eq, ← mul_assoc]
            congr 1
            field_simp [hn_pos.ne']
          have hcons_sum : ∑ i : Fin n, ∑ k ∈ Finset.range K,
              ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
              (n : ℝ) * (K : ℝ) *
                (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                  30 * η_l ^ 2 * (K : ℝ) ^ 2 *
                    ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
            rw [Finset.sum_comm]
            have hk_bd : ∀ k ∈ Finset.range K,
                ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
                (n : ℝ) * (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                  30 * η_l ^ 2 * (K : ℝ) ^ 2 *
                    ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
              intro k hk
              have h1 := consensus_error_bound hsmooth hvar hη_l_nonneg hη_l ht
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
                    (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                      30 * η_l ^ 2 * (K : ℝ) ^ 2 *
                        ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) :=
                    Finset.sum_le_sum hk_bd
              _ = (n : ℝ) * (K : ℝ) *
                    (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
                      30 * η_l ^ 2 * (K : ℝ) ^ 2 *
                        ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                    ring
          have hterm2_bd : (1 / (2 * η_l * (K : ℝ))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
              15 * η_l ^ 3 * (K : ℝ) ^ 3 * L ^ 2 *
                ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
                (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
            have hc_nonneg : 0 ≤ η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ) := by positivity
            have hdet2 := hdet_int_bd.trans (mul_le_mul_of_nonneg_left hcons_sum hc_nonneg)
            have hmul2 := mul_le_mul_of_nonneg_left hdet2
              (by positivity : 0 ≤ 1 / (2 * η_l * (K : ℝ)))
            refine hmul2.trans_eq ?_
            field_simp [hn_pos.ne', hη_l_pos.ne', hK_pos.ne']
            ring
          have hstep_sq : (K : ℝ) ^ 2 * L ^ 2 * η_l ^ 2 ≤ 1 / 64 := by
            have hsq : (8 * (K : ℝ) * L * η_l) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) hη_l 2
            linarith
          have h15_le : 15 * η_l ^ 3 * (K : ℝ) ^ 3 * L ^ 2 ≤ 15 * η_l * (K : ℝ) / 64 := by
            calc 15 * η_l ^ 3 * (K : ℝ) ^ 3 * L ^ 2
                = 15 * η_l * (K : ℝ) * ((K : ℝ) ^ 2 * L ^ 2 * η_l ^ 2) := by ring
              _ ≤ 15 * η_l * (K : ℝ) * (1 / 64) :=
                  mul_le_mul_of_nonneg_left hstep_sq (by positivity)
              _ = 15 * η_l * (K : ℝ) / 64 := by ring
          have hbracket :
              (η_l * (K : ℝ) / 2) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
                (1 / (2 * η_l * (K : ℝ))) * ∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
              (47 * η_l * (K : ℝ) / 64) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
                (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
            have h47 : (η_l * (K : ℝ) / 2) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
                15 * η_l ^ 3 * (K : ℝ) ^ 3 * L ^ 2 *
                  ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
                (47 * η_l * (K : ℝ) / 64) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
              nlinarith
            linarith
          exact hint_mono.trans (mul_le_mul_of_nonneg_left hbracket (sq_nonneg M))

/-- **Lemma 3** with sharp `47 / 64` coefficient. -/
theorem inner_grad_avgDelta_sharp {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) :
    ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
        -avgDelta (θ t) g t η_l K ω + (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω)⟫ ∂P ≤
      (47 * η_l * (K : ℝ) / 64) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  let w : Ω → EuclideanSpace ℝ (Fin d) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hw_sm : StronglyMeasurable[ℱ (t * K)] w := stronglyMeasurable_const
  have hw_bd : ∀ ω (j : Fin d), 0 ≤ w ω j ∧ w ω j ≤ (1 : ℝ) := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hweighted := inner_weighted_grad_avgDelta_le hsmooth hvar hη_l_nonneg hη_l ht w hw_sm hw_bd
  have hw1 : ∀ ω j, (w ω j) ^ 2 = (1 : ℝ) := fun _ _ ↦ by simp [w]
  simp_rw [hw1, one_pow, one_mul] at hweighted
  have heq : (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω),
      -avgDelta (θ t) g t η_l K ω + (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω)⟫) =
      fun ω ↦ ∑ j : Fin d, clientAvgGrad gradF (θ t ω) j *
        (-avgDelta (θ t) g t η_l K ω j + (η_l * (K : ℝ)) * clientAvgGrad gradF (θ t ω) j) := by
    ext ω
    rw [sum_fin_coord_inner_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  exact hweighted

/-- **Lemma 3** with relaxed `3 / 4` coefficient. -/
theorem inner_grad_avgDelta_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) :
    ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
        -avgDelta (θ t) g t η_l K ω + (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω)⟫ ∂P ≤
      (3 * η_l * (K : ℝ) / 4) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  have hsharp := inner_grad_avgDelta_sharp hsmooth hvar hη_l_nonneg hη_l ht
  have hpos : 0 ≤ η_l * (K : ℝ) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
    mul_nonneg (mul_nonneg hη_l_nonneg (Nat.cast_nonneg K))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

end Lemma3InnerProduct

end Papers.arxiv_2211_14292
