module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesCore

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence of Two-Timescale Optimistic NPG for Markov Games

Formalization of Section 6.1 (`Markov.tex`) and Appendix E (`Appendix.tex`) of Pattathil, Zhang,
and Ozdaglar, *Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
Parameter Convergence* (`arXiv:2210.12812v1`): half-width ONPG inner-loop convergence bridge,
two-timescale Optimistic NPG for tabular zero-sum discounted Markov games (`alg:markov_game`),
explicit logarithmic iteration complexities for `Q`-value and last-iterate parameter convergence
(`thm:Markov_game_convergence`), and the reduction to unregularized `ε`-Nash equilibria
(`cor:MG_relation_unreg`). See `MarkovGamesFAConv.lean` for the linear function-approximation
counterpart (`alg:markov_game_func` and `thm:Markov_game_convergence_func`).

## Main declarations

* `mgONPGStepsize`, `mgONPGStepsize_def`, `mgONPGStepsize_pos`, `halfWidth_mulVec_le`,
  `mgONPGStepsize_valid`, `onpg_param_con_of_halfWidth`, `abs_entrRegMatrixPayoff_sub_value_le`,
  `pairKL_le_log_card_zero_init`, `onpg_inner_value_and_param_uniform_bound`: half-width ONPG
  convergence bridge and uniform inner-loop guarantees for Markov-game stage matrices.
* `TabMGONPGState`, `tabMGONPGStep`, `tabMGONPGIter`, `tabMGONPGTheta`, `tabMGONPGNu`,
  `tabMGONPG_Q_bound_and_err`, `thm_Markov_game_convergence_decomp`,
  `thm_Markov_game_convergence`, `cor_MG_relation_unreg`: Algorithm 3 (`alg:markov_game`),
  Theorem 6.3 (`thm:Markov_game_convergence`), and Corollary 6.4 (`cor:MG_relation_unreg`).

## Source correspondence

`Markov.tex` (Section 6.1: `\label{thm:Markov_game_convergence}`) and `Appendix.tex` (Appendix E:
`\label{alg:markov_game}`).

## Formalization Notes

In `Appendix.tex` lines 1470–1474 and Theorem `\label{thm:Markov_game_convergence}`, squaring
`θ*_Q = -Q h*_Q / τ` produces a `1 / τ²` prefactor (and `1 / τ⁴` on the `‖Q*‖_F²` term via
`lemma:smooth_wrtQ`) rather than `1 / τ`; `thm_Markov_game_convergence_decomp` and
`thm_Markov_game_convergence` prove the repaired `1 / τ²` parameter sensitivity and resulting
explicit logarithmic outer-loop complexity. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff l2Dist l2Dist_nonneg)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### Private analytic and algebraic helpers -/

section PrivateHelpers

private lemma entrReg_saddle_val_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixPayoff Q τ (entrRegMatrixSaddle Q τ).1 (entrRegMatrixSaddle Q τ).2 =
      entrRegMatrixValue Q τ := by
  rw [entrRegMatrixPayoff_eq_regMatrixPayoff, entrRegMatrixSaddle_def, entrRegMatrixValue_def]
  exact regMatrixSaddle_payoff_eq_regMatrixValue hτ Q continuous_negShannonEntropy.continuousOn
    continuous_negShannonEntropy.continuousOn
    (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)
    (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one)

/-- Parallelogram upper bound `‖u + v‖₂² ≤ 2 ‖u‖₂² + 2 ‖v‖₂²`. -/
theorem l2NormSq_add_le_two {A : Type*} [Fintype A] (u v : A → ℝ) :
    l2NormSq (u + v) ≤ 2 * l2NormSq u + 2 * l2NormSq v := by
  have hpar : l2NormSq (u + v) + l2NormSq (u - v) = 2 * l2NormSq u + 2 * l2NormSq v := by
    simp only [l2NormSq_apply, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [l2NormSq_nonneg (u - v)]

/-- Frobenius norm squared upper bound `‖Q‖_F² ≤ |A| * |B| * ‖Q‖_∞²`. -/
theorem matrixFrobSq_le_card_mul_norm_sq {A B : Type*} [Fintype A] [Fintype B]
    (Q : Matrix A B ℝ) :
    matrixFrobSq Q ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ‖Q‖ ^ 2 := by
  have h := pow_le_pow_left₀ (matrixFrobNorm_nonneg Q) (matrixFrobNorm_le_sqrt_card_mul_maxNorm Q) 2
  rw [matrixFrobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)] at h
  exact h

/-- Submultiplicativity of squared Frobenius norm: `‖P * Q‖_F² ≤ ‖P‖_F² * ‖Q‖_F²`. -/
theorem matrixFrobSq_mul_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix A B ℝ) (Q : Matrix B C ℝ) :
    matrixFrobSq (P * Q) ≤ matrixFrobSq P * matrixFrobSq Q := by
  rw [matrixFrobSq_def, matrixFrobSq_def, matrixFrobSq_def]
  calc ∑ i : A, ∑ k : C, (P * Q) i k ^ 2
      ≤ ∑ i : A, ∑ k : C, (∑ j : B, P i j ^ 2) * (∑ j : B, Q j k ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        simpa [Matrix.mul_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ P i j) (fun j ↦ Q j k)
    _ = (∑ i : A, ∑ j : B, P i j ^ 2) * (∑ k : C, ∑ j : B, Q j k ^ 2) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : A, ∑ j : B, P i j ^ 2) * (∑ j : B, ∑ k : C, Q j k ^ 2) := by
        congr 1; exact Finset.sum_comm

private lemma exp_decay_of_ge_log {α B ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hB : 0 ≤ B) (hε : 0 < ε) {k : ℕ}
    (hk : (1 / α) * Real.log (max 1 (B / ε)) ≤ (k : ℝ)) :
    (1 - α) ^ k * B ≤ ε := by
  have h1m : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
  have hpow : (1 - α) ^ k ≤ Real.exp (-(α * (k : ℝ))) := by
    calc (1 - α) ^ k ≤ Real.exp (-α) ^ k := pow_le_pow_left₀ (by linarith) h1m k
      _ = Real.exp ((k : ℝ) * (-α)) := (Real.exp_nat_mul (-α) k).symm
      _ = Real.exp (-(α * (k : ℝ))) := by ring_nf
  have hlog : Real.log (max 1 (B / ε)) ≤ α * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk hα0.le
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hmul
    exact hmul
  have hexp : max 1 (B / ε) ≤ Real.exp (α * (k : ℝ)) := by
    have hpos : (0 : ℝ) < max 1 (B / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog
  have hBe : B ≤ Real.exp (α * (k : ℝ)) * ε := by
    have h1 : B / ε ≤ Real.exp (α * (k : ℝ)) := (le_max_right _ _).trans hexp
    exact (div_le_iff₀ hε).mp h1
  have hprod : Real.exp (-(α * (k : ℝ))) * B ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hBe (Real.exp_pos (-(α * (k : ℝ)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    exact h1
  exact (mul_le_mul_of_nonneg_right hpow hB).trans hprod

private lemma nat_ceil_add_one_le {x : ℝ} (hx : 0 ≤ x) :
    ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ x + 2 := by
  push_cast
  linarith [Nat.ceil_lt_add_one hx]

private lemma ge_of_ge_nat_ceil_add_one {x : ℝ} {t : ℕ} (ht : Nat.ceil x + 1 ≤ t) :
    1 ≤ t ∧ x ≤ ((t - 1 : ℕ) : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  have hsub : Nat.ceil x ≤ t - 1 := by omega
  refine ⟨ht1, (Nat.le_ceil x).trans (by exact_mod_cast hsub)⟩

/-- Elementwise max-norm bound from uniform `[-U, U]` entrywise matrix bounds. -/
theorem norm_matrix_le_of_Icc {A B : Type*} [Fintype A] [Fintype B]
    {Q : Matrix A B ℝ} {U : ℝ} (hU : 0 ≤ U) (hQ : ∀ a b, -U ≤ Q a b ∧ Q a b ≤ U) :
    ‖Q‖ ≤ U :=
  (pi_norm_le_iff_of_nonneg hU).mpr fun a ↦ (pi_norm_le_iff_of_nonneg hU).mpr fun b ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact hQ a b

private lemma sqrt_mul_le_of_sq {r B ε : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hsq : r * B ^ 2 ≤ ε ^ 2) : B * Real.sqrt r ≤ ε := by
  have h : (B * Real.sqrt r) ^ 2 ≤ ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hr]; linarith
  have hs := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (mul_nonneg hB (Real.sqrt_nonneg _)), Real.sqrt_sq hε] at hs

/-- Perturbed linear-contraction `ℓ²` Lyapunov recurrence for ONPG parameter updates. -/
theorem onpg_lyapunov_l2_aux {A B : Type*} [Fintype A] [Fintype B]
    {u : ℕ → A → ℝ} {v : ℕ → B → ℝ} {η τ K kl0 : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hητ_le : η * τ ≤ 1 / 2) (hK : 0 ≤ K) (hkl0 : 0 ≤ kl0)
    (hstep_err : ∀ k, ∃ (e₁ : A → ℝ) (e₂ : B → ℝ),
      u (k + 1) = (1 - η * τ) • u k + e₁ ∧ v (k + 1) = (1 - η * τ) • v k + e₂ ∧
      l2NormSq e₁ + l2NormSq e₂ ≤ 4 * η ^ 2 * K * (1 - η * τ) ^ k * kl0) (t : ℕ) :
    let C := (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K * kl0)
    l2NormSq (u (t + 1)) + l2NormSq (v (t + 1)) ≤
      (1 - η * τ / 2) ^ t * (l2NormSq (u 0) + l2NormSq (v 0) + 2 * C / (η * τ)) := by
  intro C
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
    add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
  have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith only [hητ_pos, hητ_le]
  let a : ℕ → ℝ := fun k ↦ l2NormSq (u k) + l2NormSq (v k)
  have hstep : ∀ k, a (k + 1) ≤ (1 - η * τ / 2) * a k + C * (1 - η * τ) ^ k := fun k ↦ by
    obtain ⟨e₁, e₂, hu, hv, herr⟩ := hstep_err k
    have hly₁ := hu ▸ lyapunov_param_step_half hητ_pos (u k) e₁
    have hly₂ := hv ▸ lyapunov_param_step_half hητ_pos (v k) e₂
    have hmul := mul_le_mul_of_nonneg_left herr hcoeff_nn
    have hC_eq : (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K * (1 - η * τ) ^ k * kl0) =
        C * (1 - η * τ) ^ k := by dsimp only [C]; ring
    have ha_nn : 0 ≤ a k := add_nonneg (l2NormSq_nonneg _) (l2NormSq_nonneg _)
    dsimp only [a] at ha_nn ⊢; nlinarith only [hly₁, hly₂, hquad, hmul, hC_eq, ha_nn]
  have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 2) (C := C) (half_pos hητ_pos)
    (by linarith only [hητ_le]) (mul_nonneg hcoeff_nn (by positivity))
    (fun k ↦ add_nonneg (l2NormSq_nonneg _) (l2NormSq_nonneg _))
    (fun k ↦ by simpa [show 2 * (η * τ / 2) = η * τ by ring] using hstep k) t).2
  have hV0 : a 0 + C / (η * τ / 2) = l2NormSq (u 0) + l2NormSq (v 0) + 2 * C / (η * τ) := by
    dsimp only [a]; ring
  rw [hV0] at hdec; exact hdec

private lemma decay_of_ge_max_log_left {η τ B ε R₂ : ℝ} (hητ0 : 0 < η * τ)
    (hητ1 : η * τ / 2 ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) {k : ℕ}
    (hk : (2 / (η * τ)) * Real.log (max 1 (max (B / ε) R₂)) ≤ (k : ℝ)) :
    (1 - η * τ / 2) ^ k * B ≤ ε := by
  refine exp_decay_of_ge_log (half_pos hητ0) hητ1 hB hε ?_
  have hlog : Real.log (max 1 (B / ε)) ≤ Real.log (max 1 (max (B / ε) R₂)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
  calc (1 / (η * τ / 2)) * Real.log (max 1 (B / ε))
      = (2 / (η * τ)) * Real.log (max 1 (B / ε)) := by ring
    _ ≤ (2 / (η * τ)) * Real.log (max 1 (max (B / ε) R₂)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (k : ℝ) := hk

private lemma decay_of_ge_max_log_right {η τ B ε R₁ : ℝ} (hητ0 : 0 < η * τ)
    (hητ1 : η * τ / 2 ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) {k : ℕ}
    (hk : (2 / (η * τ)) * Real.log (max 1 (max R₁ (B / ε))) ≤ (k : ℝ)) :
    (1 - η * τ / 2) ^ k * B ≤ ε := by
  refine exp_decay_of_ge_log (half_pos hητ0) hητ1 hB hε ?_
  have hlog : Real.log (max 1 (B / ε)) ≤ Real.log (max 1 (max R₁ (B / ε))) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
  calc (1 / (η * τ / 2)) * Real.log (max 1 (B / ε))
      = (2 / (η * τ)) * Real.log (max 1 (B / ε)) := by ring
    _ ≤ (2 / (η * τ)) * Real.log (max 1 (max R₁ (B / ε))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (k : ℝ) := hk

private lemma q_err_le_of_iter_bound {γ ε_Q ε_v err : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hεQ : 0 < ε_Q) (hεv0 : 0 < ε_v) (hεv : ε_v ≤ (1 - γ) * ε_Q / 2) {t_out : ℕ}
    (ht : (1 / (1 - γ)) * Real.log (max 1 (2 / ((1 - γ) * ε_Q))) ≤ (t_out : ℝ))
    (herr : err ≤ γ ^ t_out * (1 / (1 - γ)) + γ * ε_v / (1 - γ)) : err ≤ ε_Q := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hγ_dec : γ ^ t_out * (1 / (1 - γ)) ≤ ε_Q / 2 := by
    have hrew : (1 / (1 - γ)) / (ε_Q / 2) = 2 / ((1 - γ) * ε_Q) := by
      field_simp [h1γ.ne', hεQ.ne']
    have h := exp_decay_of_ge_log h1γ (by linarith only [hγ0]) (div_nonneg zero_le_one h1γ.le)
      (half_pos hεQ) (k := t_out) (by rw [hrew]; exact ht)
    simpa [sub_sub_cancel] using h
  have hεv_term : γ * ε_v / (1 - γ) ≤ ε_Q / 2 := by
    have h2 : γ * ε_v ≤ 1 * ((1 - γ) * ε_Q / 2) := mul_le_mul hγ1.le hεv hεv0.le zero_le_one
    exact (div_le_iff₀ h1γ).mpr (by linarith only [h2])
  linarith only [herr, hγ_dec, hεv_term]

/-- Per-state Euclidean parameter distance bound from global sum of squared `ℓ²` norms. -/
theorem l2Dist_le_of_sum_l2NormSq_le {S A : Type*} [Fintype S] [Fintype A]
    {f g : S → A → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hsum : ∑ s : S, l2NormSq (f s - g s) ≤ ε ^ 2)
    (s : S) : l2Dist (f s) (g s) ≤ ε := by
  have h1 : l2Dist (f s) (g s) ^ 2 ≤ ε ^ 2 := by
    rw [← l2NormSq_sub_eq_l2Dist_sq]
    exact (Finset.single_le_sum (f := fun s' ↦ l2NormSq (f s' - g s'))
      (fun s' _ ↦ l2NormSq_nonneg _) (Finset.mem_univ s)).trans hsum
  have hs := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (l2Dist_nonneg _ _), Real.sqrt_sq hε] at hs

/-- Componentwise `ℓ¹` distance bounds from Pinsker's inequality on `pairKL`. -/
theorem l1_pair_le_of_pairKL {A B : Type*} [Fintype A] [Fintype B]
    {zS z : (A → ℝ) × (B → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : IsProbDist zS.1) (h2 : IsProbDist zS.2) (h3 : IsProbDist z.1) (h4 : IsProbDist z.2)
    (hp1 : ∀ a, 0 < z.1 a) (hp2 : ∀ b, 0 < z.2 b)
    (hkl : 2 * pairKL zS z ≤ δ ^ 2) :
    l1NormVec (z.1 - zS.1) ≤ δ ∧ l1NormVec (z.2 - zS.2) ≤ δ := by
  have hnn1 : 0 ≤ discreteKLDiv zS.1 z.1 :=
    discreteKLDiv_nonneg h1.nonneg h3.nonneg h1.sum_eq_one h3.sum_eq_one
      fun a ha ↦ absurd ha (hp1 a).ne'
  have hnn2 : 0 ≤ discreteKLDiv zS.2 z.2 :=
    discreteKLDiv_nonneg h2.nonneg h4.nonneg h2.sum_eq_one h4.sum_eq_one
      fun b hb ↦ absurd hb (hp2 b).ne'
  have hpair : discreteKLDiv zS.1 z.1 + discreteKLDiv zS.2 z.2 = pairKL zS z := rfl
  constructor
  · have hsq : l1NormVec (z.1 - zS.1) ^ 2 ≤ δ ^ 2 := by
      rw [l1NormVec_sub_comm]
      have hp := l1NormVec_sq_le_two_mul_discreteKLDiv h1 h3 fun a ha ↦ absurd ha (hp1 a).ne'
      linarith only [hp, hnn2, hpair, hkl]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (l1NormVec_nonneg _), Real.sqrt_sq hδ] at hs
  · have hsq : l1NormVec (z.2 - zS.2) ^ 2 ≤ δ ^ 2 := by
      rw [l1NormVec_sub_comm]
      have hp := l1NormVec_sq_le_two_mul_discreteKLDiv h2 h4 fun b hb ↦ absurd hb (hp2 b).ne'
      linarith only [hp, hnn1, hpair, hkl]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (l1NormVec_nonneg _), Real.sqrt_sq hδ] at hs

/-- Symmetric triangle inequality doubling a common `ℓ¹` tolerance `δ`. -/
theorem l1_tri_le_twice {A : Type*} [Fintype A] {p q r : A → ℝ} {δ : ℝ}
    (h1 : l1NormVec (p - q) ≤ δ) (h2 : l1NormVec (q - r) ≤ δ) :
    l1NormVec (p - r) ≤ 2 * δ := by
  have htri : l1NormVec (p - r) ≤ l1NormVec (p - q) + l1NormVec (q - r) := by
    simpa [sub_add_sub_cancel] using l1NormVec_add_le (p - q) (q - r)
  linarith only [htri, h1, h2]

private lemma unreg_eps_budget_le {γ τ logn ε : ℝ} (h1γ : 0 < 1 - γ) (hlog : 0 < logn)
    (hτ : τ ≤ (1 - γ) * ε / (4 * logn)) :
    (2 * ((1 - γ) ^ 2 * ε / 6) + (1 - γ) ^ 2 * ε / 6) / (1 - γ) ^ 2 +
        τ * (logn + logn) / (1 - γ) ≤ ε ∧
      ((1 - γ) ^ 2 * ε / 6 + 2 * ((1 - γ) ^ 2 * ε / 6)) / (1 - γ) ^ 2 +
        τ * (logn + logn) / (1 - γ) ≤ ε := by
  have hp1 : (2 * ((1 - γ) ^ 2 * ε / 6) + (1 - γ) ^ 2 * ε / 6) / (1 - γ) ^ 2 = ε / 2 := by
    field_simp [h1γ.ne']; ring
  have hp1' : ((1 - γ) ^ 2 * ε / 6 + 2 * ((1 - γ) ^ 2 * ε / 6)) / (1 - γ) ^ 2 = ε / 2 := by
    field_simp [h1γ.ne']; ring
  have hp2 : τ * (logn + logn) / (1 - γ) ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ logn + logn)
    exact (div_le_div_of_nonneg_right h1 h1γ.le).trans_eq
      (by field_simp [h1γ.ne', hlog.ne']; ring)
  exact ⟨by linarith only [hp1, hp2], by linarith only [hp1', hp2]⟩

end PrivateHelpers

/-! ### 1. Half-width ONPG bridge and exact Markov-game stepsize -/

section HalfWidthBridge

/-- Exact inner-loop ONPG stepsize for Markov games (`Markov.tex` line 274; `Appendix.tex` line
1564): `η = (1 - γ) / (2 * (1 + τ * (log n + 1 - γ)))`. -/
noncomputable def mgONPGStepsize (γ τ : ℝ) (n : ℕ) : ℝ :=
  (1 - γ) / (2 * (1 + τ * (Real.log (n : ℝ) + 1 - γ)))

/-- Definitional equality for `mgONPGStepsize`. -/
theorem mgONPGStepsize_def (γ τ : ℝ) (n : ℕ) :
    mgONPGStepsize γ τ n = (1 - γ) / (2 * (1 + τ * (Real.log (n : ℝ) + 1 - γ))) := rfl

/-- Positivity of `mgONPGStepsize` for `γ < 1`, `0 ≤ τ`, and `1 ≤ n`. -/
theorem mgONPGStepsize_pos {γ τ : ℝ} {n : ℕ} (hγ : γ < 1) (hτ : 0 ≤ τ) (hn : 1 ≤ n) :
    0 < mgONPGStepsize γ τ n := by
  rw [mgONPGStepsize_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hden : 0 < 2 * (1 + τ * (Real.log (n : ℝ) + 1 - γ)) := by nlinarith
  exact div_pos h1γ hden

/-- Half-width operator bound on probability-distribution differences: if every entry of `Q` lies
in `[m, U]`, then centering by `c = (m + U) / 2` gives `‖Q *ᵥ (p - q)‖ ≤ ((U - m) / 2) * ‖p - q‖₁`
and `‖Qᵀ *ᵥ (p - q)‖ ≤ ((U - m) / 2) * ‖p - q‖₁` for all probability distributions `p, q`. -/
theorem halfWidth_mulVec_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {m U : ℝ} (hQ : ∀ a b, m ≤ Q a b ∧ Q a b ≤ U) :
    let M := (U - m) / 2
    0 ≤ M ∧
      (∀ p q : B → ℝ, IsProbDist p → IsProbDist q → ‖Q *ᵥ (p - q)‖ ≤ M * l1NormVec (p - q)) ∧
      (∀ p q : A → ℝ, IsProbDist p → IsProbDist q → ‖Qᵀ *ᵥ (p - q)‖ ≤ M * l1NormVec (p - q)) := by
  intro M
  have hM : 0 ≤ M := by
    have h0 := hQ (Classical.arbitrary A) (Classical.arbitrary B)
    dsimp only [M]; linarith
  let c : ℝ := (m + U) / 2
  have hc_le : ∀ a b, |Q a b - c| ≤ M := fun a b ↦ by
    rw [abs_le]; have := hQ a b; dsimp only [M, c]; constructor <;> linarith
  refine ⟨hM, fun p q hp hq ↦ ?_, fun p q hp hq ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM (l1NormVec_nonneg _))).mpr fun a ↦ ?_
    rw [Real.norm_eq_abs, l1NormVec_apply, Finset.mul_sum]
    have hshift : (Q *ᵥ (p - q)) a = ∑ b : B, (Q a b - c) * (p b - q b) := by
      have h0 : ∑ b : B, c * (p b - q b) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self,
          mul_zero]
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h0,
        sub_zero]
    rw [hshift]
    calc |∑ b : B, (Q a b - c) * (p b - q b)|
        ≤ ∑ b : B, |(Q a b - c) * (p b - q b)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : B, |Q a b - c| * |p b - q b| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ b : B, M * |p b - q b| := Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_right (hc_le a b) (abs_nonneg _)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM (l1NormVec_nonneg _))).mpr fun b ↦ ?_
    rw [Real.norm_eq_abs, l1NormVec_apply, Finset.mul_sum]
    have hshift : (Qᵀ *ᵥ (p - q)) b = ∑ a : A, (Q a b - c) * (p a - q a) := by
      have h0 : ∑ a : A, c * (p a - q a) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self,
          mul_zero]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, h0, sub_zero]
    rw [hshift]
    calc |∑ a : A, (Q a b - c) * (p a - q a)|
        ≤ ∑ a : A, |(Q a b - c) * (p a - q a)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, |Q a b - c| * |p a - q a| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ a : A, M * |p a - q a| := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (hc_le a b) (abs_nonneg _)

/-- Exact stepsize admissibility for `mgONPGStepsize γ τ n` under the half-width
`M = 1 / (2 * (1 - γ)) + δ` whenever `0 ≤ γ < 1`, `0 < τ ≤ 1`, `1 ≤ n`, and `0 ≤ δ ≤ τ / 2`. -/
theorem mgONPGStepsize_valid {γ τ δ : ℝ} {n : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ τ / 2) :
    let M := 1 / (2 * (1 - γ)) + δ
    let η := mgONPGStepsize γ τ n
    0 < η ∧ 2 * η * (τ + M) ≤ 1 ∧ 4 * η * M ≤ 1 := by
  intro M η
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hD : 0 < 1 + τ * (Real.log (n : ℝ) + 1 - γ) := by nlinarith
  have hη : 0 < η := mgONPGStepsize_pos hγ1 hτ0.le hn
  refine ⟨hη, ?_, ?_⟩
  · have h1 : 2 * η * (τ + M) = (1 / 2 + (1 - γ) * (τ + δ)) /
        (1 + τ * (Real.log (n : ℝ) + 1 - γ)) := by
      dsimp only [η, M]; rw [mgONPGStepsize_def]; field_simp [h1γ.ne', hD.ne']; ring
    rw [h1, div_le_one hD]
    nlinarith
  · have h2 : 4 * η * M = (1 + 2 * (1 - γ) * δ) /
        (1 + τ * (Real.log (n : ℝ) + 1 - γ)) := by
      dsimp only [η, M]; rw [mgONPGStepsize_def]; field_simp [h1γ.ne', hD.ne']; ring
    rw [h2, div_le_one hD]
    nlinarith

/-- Last-iterate `ℓ∞` and Frobenius `ℓ²` parameter convergence of Algorithm 1 under the half-width
operator condition `2 * η * (τ + M) ≤ 1`, `4 * η * M ≤ 1`, `hQb`, `hQa`. -/
theorem onpg_param_con_of_halfWidth {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : Matrix A B ℝ) {τ η M : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hM : 0 ≤ M)
    (hstep1 : 2 * η * (τ + M) ≤ 1) (hstep2 : 4 * η * M ≤ 1)
    (hQb : ∀ p q : B → ℝ, IsProbDist p → IsProbDist q → ‖Q *ᵥ (p - q)‖ ≤ M * l1NormVec (p - q))
    (hQa : ∀ p q : A → ℝ, IsProbDist p → IsProbDist q → ‖Qᵀ *ᵥ (p - q)‖ ≤ M * l1NormVec (p - q))
    (θ₀ : A → ℝ) (ν₀ : B → ℝ) {gStar : A → ℝ} {hStar : B → ℝ}
    (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (entrRegMatrixPayoff Q τ) gStar hStar) (t : ℕ) :
    let θStar := onpgLimitTheta Q τ hStar
    let νStar := onpgLimitNu Q τ gStar
    let z0 := onpgPolicy (onpgIter Q η τ θ₀ ν₀ 0)
    let C_inf := (1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * M ^ 2 * pairKL (gStar, hStar) z0)
    let V0_inf := ‖θ₀ - θStar‖ ^ 2 + ‖ν₀ - νStar‖ ^ 2 + 2 * C_inf / (η * τ)
    let C_frob := (1 + (1 - η * τ) ^ 2 / (η * τ)) *
      (4 * η ^ 2 * matrixFrobSq Q * pairKL (gStar, hStar) z0)
    let V0_frob := l2NormSq (θ₀ - θStar) + l2NormSq (ν₀ - νStar) + 2 * C_frob / (η * τ)
    ‖(onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar‖ ^ 2 +
        ‖(onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar‖ ^ 2 ≤ (1 - η * τ / 2) ^ t * V0_inf ∧
      l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
        l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤ (1 - η * τ / 2) ^ t * V0_frob := by
  intro θStar νStar z0 C_inf V0_inf C_frob V0_frob
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith
  have hkl0_nn : 0 ≤ pairKL (gStar, hStar) z0 :=
    pairKL_nonneg hgStar hhStar (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne') (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hcoeff_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) :=
    add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hητ_pos.le)
  have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
  have hcen := lemma_distribution_con_cen_bound Q hτ hη hM hstep1 hstep2 hQb hQa θ₀ ν₀
    hgStar hhStar hs
  constructor
  · let a : ℕ → ℝ := fun k ↦
      ‖(onpgIter Q η τ θ₀ ν₀ k).θ - θStar‖ ^ 2 + ‖(onpgIter Q η τ θ₀ ν₀ k).ν - νStar‖ ^ 2
    have hstep_a : ∀ k, a (k + 1) ≤ (1 - η * τ / 2) * a k + C_inf * (1 - η * τ) ^ k := fun k ↦ by
      set s := onpgIter Q η τ θ₀ ν₀ k; set s' := onpgIter Q η τ θ₀ ν₀ (k + 1)
      obtain ⟨hrec_θ, hrec_ν⟩ := onpg_param_error_recursion Q hτ.ne' η θ₀ ν₀ gStar hStar k
      have hly_θ := lyapunov_linf_step hητ_pos (by linarith) (s.θ - θStar)
        (η • (Q *ᵥ (hStar - softmax s'.νBar)))
      have hly_ν := lyapunov_linf_step hητ_pos (by linarith) (s.ν - νStar)
        (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)))
      rw [← hrec_θ] at hly_θ; rw [← hrec_ν] at hly_ν
      have herr_θ : ‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 ≤
          2 * η ^ 2 * M ^ 2 * discreteKLDiv hStar (softmax s'.νBar) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
        have h1 : ‖Q *ᵥ (hStar - softmax s'.νBar)‖ ^ 2 ≤
            M ^ 2 * l1NormVec (hStar - softmax s'.νBar) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
            (hQb hStar (softmax s'.νBar) hhStar (isProbDist_softmax _)) 2
        have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hhStar (isProbDist_softmax s'.νBar)
          (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
        exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg M)))
          (sq_nonneg η)).trans_eq (by ring)
      have herr_ν : ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2 ≤
          2 * η ^ 2 * M ^ 2 * discreteKLDiv gStar (softmax s'.θBar) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
        have h1 : ‖Qᵀ *ᵥ (softmax s'.θBar - gStar)‖ ^ 2 ≤
            M ^ 2 * l1NormVec (gStar - softmax s'.θBar) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _)
            (hQa (softmax s'.θBar) gStar (isProbDist_softmax _) hgStar) 2
          simpa [mul_pow, l1NormVec_sub_comm] using this
        have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hgStar (isProbDist_softmax s'.θBar)
          (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
        exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg M)))
          (sq_nonneg η)).trans_eq (by ring)
      have hbar_kl : pairKL (gStar, hStar) (onpgBarPolicy s') ≤
          2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by linarith only [(hcen k).2.2]
      have hsum_err : ‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 +
          ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2 ≤
          4 * η ^ 2 * M ^ 2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by
        have hpair : discreteKLDiv hStar (softmax s'.νBar) +
            discreteKLDiv gStar (softmax s'.θBar) = pairKL (gStar, hStar) (onpgBarPolicy s') := by
          rw [pairKL_def, add_comm]; rfl
        have hmul := mul_le_mul_of_nonneg_left hbar_kl (by positivity : 0 ≤ 2 * η ^ 2 * M ^ 2)
        exact ((add_le_add herr_θ herr_ν).trans_eq (by rw [← mul_add, hpair])).trans
          (hmul.trans_eq (by ring))
      have hmul_err : (1 + (1 - η * τ) ^ 2 / (η * τ)) *
          (‖η • (Q *ᵥ (hStar - softmax s'.νBar))‖ ^ 2 +
            ‖η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))‖ ^ 2) ≤ C_inf * (1 - η * τ) ^ k := by
        have := mul_le_mul_of_nonneg_left hsum_err hcoeff_nn
        dsimp only [C_inf]; linarith only [this]
      have ha_nn : 0 ≤ a k := add_nonneg (sq_nonneg _) (sq_nonneg _)
      dsimp only [a] at ha_nn ⊢
      nlinarith only [hly_θ, hly_ν, hquad, hmul_err, ha_nn]
    have hdec := (lyapunov_seq_decay (a := a) (α := η * τ / 2) (C := C_inf) (half_pos hητ_pos)
      (by linarith) (mul_nonneg hcoeff_nn (by positivity))
      (fun k ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ by simpa [show 2 * (η * τ / 2) = η * τ by ring] using hstep_a k) t).2
    have hV0_eq : a 0 + C_inf / (η * τ / 2) = V0_inf := by
      simp only [a, onpgIter_zero, V0_inf]; ring
    rw [hV0_eq] at hdec; exact hdec
  · suffices hdec :
        l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).θ - θStar) +
          l2NormSq ((onpgIter Q η τ θ₀ ν₀ (t + 1)).ν - νStar) ≤
        (1 - η * τ / 2) ^ t *
          (l2NormSq ((onpgIter Q η τ θ₀ ν₀ 0).θ - θStar) +
            l2NormSq ((onpgIter Q η τ θ₀ ν₀ 0).ν - νStar) + 2 * C_frob / (η * τ)) by
      simpa only [onpgIter_zero] using hdec
    refine onpg_lyapunov_l2_aux
      (u := fun k ↦ (onpgIter Q η τ θ₀ ν₀ k).θ - θStar)
      (v := fun k ↦ (onpgIter Q η τ θ₀ ν₀ k).ν - νStar)
      hη hτ hητ_le (matrixFrobSq_nonneg Q) hkl0_nn (fun k ↦ ?_) t
    set s := onpgIter Q η τ θ₀ ν₀ k; set s' := onpgIter Q η τ θ₀ ν₀ (k + 1)
    obtain ⟨hrec_θ, hrec_ν⟩ := onpg_param_error_recursion Q hτ.ne' η θ₀ ν₀ gStar hStar k
    refine ⟨η • (Q *ᵥ (hStar - softmax s'.νBar)), η • (Qᵀ *ᵥ (softmax s'.θBar - gStar)),
      hrec_θ, hrec_ν, ?_⟩
    have herr_θ : l2NormSq (η • (Q *ᵥ (hStar - softmax s'.νBar))) ≤
        2 * η ^ 2 * matrixFrobSq Q * discreteKLDiv hStar (softmax s'.νBar) := by
      rw [l2NormSq_smul]
      have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 Q (hStar - softmax s'.νBar)
      have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hhStar (isProbDist_softmax s'.νBar)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
      exact (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 (matrixFrobSq_nonneg Q)))
        (sq_nonneg η)).trans_eq (by ring)
    have herr_ν : l2NormSq (η • (Qᵀ *ᵥ (softmax s'.θBar - gStar))) ≤
        2 * η ^ 2 * matrixFrobSq Q * discreteKLDiv gStar (softmax s'.θBar) := by
      rw [l2NormSq_smul]
      have h1 := l2NormSq_mulVec_le_frobSq_mul_l1 Qᵀ (softmax s'.θBar - gStar)
      rw [matrixFrobSq_transpose, l1NormVec_sub_comm] at h1
      have h2 := l1NormVec_sq_le_two_mul_discreteKLDiv hgStar (isProbDist_softmax s'.θBar)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
      exact (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 (matrixFrobSq_nonneg Q)))
        (sq_nonneg η)).trans_eq (by ring)
    have hbar_kl : pairKL (gStar, hStar) (onpgBarPolicy s') ≤
        2 * (1 - η * τ) ^ k * pairKL (gStar, hStar) z0 := by linarith only [(hcen k).2.2]
    have hpair : discreteKLDiv hStar (softmax s'.νBar) +
        discreteKLDiv gStar (softmax s'.θBar) = pairKL (gStar, hStar) (onpgBarPolicy s') := by
      rw [pairKL_def, add_comm]; rfl
    have hmul := mul_le_mul_of_nonneg_left hbar_kl
      (mul_nonneg (by positivity) (matrixFrobSq_nonneg Q) : 0 ≤ 2 * η ^ 2 * matrixFrobSq Q)
    exact ((add_le_add herr_θ herr_ν).trans_eq (by rw [← mul_add, hpair])).trans
      (hmul.trans_eq (by ring))

/-- Regularized matrix-game payoff error bound in terms of KL divergence and parameter sup-norm
distance under a half-width bound `M`. -/
theorem abs_entrRegMatrixPayoff_sub_value_le {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hQb : ∀ p q : B → ℝ, IsProbDist p → IsProbDist q → ‖Q *ᵥ (p - q)‖ ≤ M * l1NormVec (p - q))
    (θ : A → ℝ) (ν : B → ℝ) :
    |entrRegMatrixPayoff Q τ (softmax θ) (softmax ν) - entrRegMatrixValue Q τ| ≤
      M * pairKL (entrRegMatrixSaddle Q τ) (softmax θ, softmax ν) +
        2 * τ * (‖θ - mgMatrixOptTheta Q τ‖ + ‖ν - mgMatrixOptNu Q τ‖) := by
  set zStar := entrRegMatrixSaddle Q τ
  obtain ⟨hgS, hhS, hs⟩ := entrRegMatrixSaddle_spec Q hτ.le
  rw [← entrReg_saddle_val_eq Q hτ.le,
    entrRegMatrixPayoff_sub_saddle_eq Q hτ hgS hhS (isProbDist_softmax θ) (isProbDist_softmax ν) hs]
  have hbilin : |matrixPayoff Q (softmax θ - zStar.1) (softmax ν - zStar.2)| ≤
      M * pairKL zStar (softmax θ, softmax ν) := by
    rw [matrixPayoff_eq_vecInner_mulVec]
    have h1 := abs_sum_mul_le_l1NormVec_mul_norm (softmax θ - zStar.1)
      (Q *ᵥ (softmax ν - zStar.2))
    have h2 := hQb (softmax ν) zStar.2 (isProbDist_softmax ν) hhS
    have hp1 : l1NormVec (softmax θ - zStar.1) ^ 2 ≤ 2 * discreteKLDiv zStar.1 (softmax θ) := by
      rw [l1NormVec_sub_comm]
      exact l1NormVec_sq_le_two_mul_discreteKLDiv hgS (isProbDist_softmax θ)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
    have hp2 : l1NormVec (softmax ν - zStar.2) ^ 2 ≤ 2 * discreteKLDiv zStar.2 (softmax ν) := by
      rw [l1NormVec_sub_comm]
      exact l1NormVec_sq_le_two_mul_discreteKLDiv hhS (isProbDist_softmax ν)
        (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have ham : l1NormVec (softmax θ - zStar.1) * l1NormVec (softmax ν - zStar.2) ≤
        pairKL zStar (softmax θ, softmax ν) := by
      rw [pairKL_def]
      nlinarith only [hp1, hp2, sq_nonneg (l1NormVec (softmax θ - zStar.1) -
        l1NormVec (softmax ν - zStar.2))]
    have h3 : |vecInner (softmax θ - zStar.1) (Q *ᵥ (softmax ν - zStar.2))| ≤
        M * (l1NormVec (softmax θ - zStar.1) * l1NormVec (softmax ν - zStar.2)) :=
      (h1.trans (mul_le_mul_of_nonneg_left h2 (l1NormVec_nonneg _))).trans_eq (by ring)
    exact h3.trans (mul_le_mul_of_nonneg_left ham hM)
  obtain ⟨hsmG, hsmH⟩ := softmax_onpgLimit_eq Q hτ hgS hhS hs
  rw [← mgMatrixOptTheta_eq_onpgLimit] at hsmG
  rw [← mgMatrixOptNu_eq_onpgLimit] at hsmH
  have hkl1_nn : 0 ≤ discreteKLDiv (softmax θ) zStar.1 := by
    rw [← hsmG]
    exact discreteKLDiv_nonneg (softmax_nonneg _) (softmax_nonneg _) (sum_softmax _)
      (sum_softmax _) (fun a ha ↦ absurd ha (softmax_pos _ a).ne')
  have hkl2_nn : 0 ≤ discreteKLDiv (softmax ν) zStar.2 := by
    rw [← hsmH]
    exact discreteKLDiv_nonneg (softmax_nonneg _) (softmax_nonneg _) (sum_softmax _)
      (sum_softmax _) (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  have hkl1_le : discreteKLDiv (softmax θ) zStar.1 ≤ 2 * ‖θ - mgMatrixOptTheta Q τ‖ := by
    rw [← hsmG]; exact discreteKLDiv_softmax_le θ (mgMatrixOptTheta Q τ)
  have hkl2_le : discreteKLDiv (softmax ν) zStar.2 ≤ 2 * ‖ν - mgMatrixOptNu Q τ‖ := by
    rw [← hsmH]; exact discreteKLDiv_softmax_le ν (mgMatrixOptNu Q τ)
  have hkl_diff : |τ * discreteKLDiv (softmax θ) zStar.1 - τ * discreteKLDiv (softmax ν) zStar.2| ≤
      2 * τ * (‖θ - mgMatrixOptTheta Q τ‖ + ‖ν - mgMatrixOptNu Q τ‖) := by
    rw [abs_le]; constructor <;> nlinarith only [hτ, hkl1_nn, hkl2_nn, hkl1_le, hkl2_le]
  have htri : |matrixPayoff Q (softmax θ - zStar.1) (softmax ν - zStar.2) +
        τ * discreteKLDiv (softmax θ) zStar.1 - τ * discreteKLDiv (softmax ν) zStar.2| ≤
      |matrixPayoff Q (softmax θ - zStar.1) (softmax ν - zStar.2)| +
        |τ * discreteKLDiv (softmax θ) zStar.1 - τ * discreteKLDiv (softmax ν) zStar.2| := by
    simpa [add_sub_assoc] using
      abs_add_le (matrixPayoff Q (softmax θ - zStar.1) (softmax ν - zStar.2))
        (τ * discreteKLDiv (softmax θ) zStar.1 - τ * discreteKLDiv (softmax ν) zStar.2)
  linarith only [htri, hbilin, hkl_diff]

/-- Initial KL divergence from zero parameters `(0, 0)` (uniform softmax policies) is bounded by
`log |A| + log |B|`. -/
theorem pairKL_le_log_card_zero_init {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {gStar : A → ℝ} {hStar : B → ℝ}
    (hgStar : IsProbDist gStar) (hhStar : IsProbDist hStar) :
    pairKL (gStar, hStar) (softmax (0 : A → ℝ), softmax (0 : B → ℝ)) ≤
      Real.log (Fintype.card A) + Real.log (Fintype.card B) := by
  rw [pairKL_def, show softmax (0 : A → ℝ) = fun _ ↦ (Fintype.card A : ℝ)⁻¹ from
    funext softmax_zero, show softmax (0 : B → ℝ) = fun _ ↦ (Fintype.card B : ℝ)⁻¹ from
    funext softmax_zero]
  exact add_le_add (discreteKLDiv_uniform_right_le hgStar) (discreteKLDiv_uniform_right_le hhStar)

private lemma lyapunov_C_div_le {η τ K K' kl L : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hητ : η * τ ≤ 1 / 2) (hK : 0 ≤ K) (hKK' : K ≤ K') (hkl0 : 0 ≤ kl) (hklL : kl ≤ L) :
    2 * ((1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * K * kl)) / (η * τ) ≤
      16 * K' * L / τ ^ 2 := by
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hfac : 1 + (1 - η * τ) ^ 2 / (η * τ) ≤ 2 / (η * τ) := by
    have h1 : (1 - η * τ) ^ 2 ≤ 1 := by nlinarith only [hητ_pos, hητ]
    have h2 : (1 : ℝ) ≤ 1 / (η * τ) := (le_div_iff₀ hητ_pos).mpr (by linarith only [hητ])
    have h3 := div_le_div_of_nonneg_right h1 hητ_pos.le
    linarith only [h2, h3, show 1 / (η * τ) + 1 / (η * τ) = 2 / (η * τ) by ring]
  have hK' : 0 ≤ K' := hK.trans hKK'
  have hprod : 4 * η ^ 2 * K * kl ≤ 4 * η ^ 2 * K' * L :=
    mul_le_mul (mul_le_mul_of_nonneg_left hKK' (by positivity)) hklL hkl0 (by positivity)
  have h1 := mul_le_mul hfac hprod (by positivity) (by positivity)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
    hητ_pos.le).trans_eq (by field_simp [hη.ne', hτ.ne']; ring)

/-- Squared `ℓ²` norm upper bound `‖v‖₂² ≤ |A| * ‖v‖_∞²`. -/
theorem l2NormSq_le_card_mul_norm_sq {A : Type*} [Fintype A] (v : A → ℝ) :
    l2NormSq v ≤ (Fintype.card A : ℝ) * ‖v‖ ^ 2 := by
  rw [l2NormSq_apply]
  calc ∑ a : A, v a ^ 2
      ≤ ∑ _a : A, ‖v‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v a) 2
    _ = (Fintype.card A : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform inner-loop value and parameter convergence bounds for Algorithm 1 initialized at
`(0, 0)` over all stage matrices `Q` in `[-δ, 1 / (1 - γ) + δ]`. The polynomial constants
`B_val`, `B_param_inf`, and `B_param_l2` are independent of `Q` and state `s`. -/
theorem onpg_inner_value_and_param_uniform_bound {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Q : Matrix A B ℝ) {γ τ δ η : ℝ}
    (hγ1 : γ < 1) (hτ0 : 0 < τ) (hδ0 : 0 ≤ δ)
    (hQ : ∀ a b, -δ ≤ Q a b ∧ Q a b ≤ 1 / (1 - γ) + δ)
    (hη0 : 0 < η) (hstep1 : 2 * η * (τ + (1 / (2 * (1 - γ)) + δ)) ≤ 1)
    (hstep2 : 4 * η * (1 / (2 * (1 - γ)) + δ) ≤ 1) (t : ℕ) :
    let U := 1 / (1 - γ) + δ
    let L := Real.log (Fintype.card A) + Real.log (Fintype.card B)
    let B_val := U * (4 + 17 * L)
    let B_param_inf := (2 + 16 * L) * U ^ 2 / τ ^ 2
    let B_param_l2 := (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * B_param_inf
    let sT := onpgIter Q η τ 0 0 (t + 1)
    |entrRegMatrixPayoff Q τ (softmax sT.θ) (softmax sT.ν) - entrRegMatrixValue Q τ| ≤
        B_val * Real.sqrt ((1 - η * τ / 2) ^ t) ∧
      ‖sT.θ - mgMatrixOptTheta Q τ‖ ^ 2 + ‖sT.ν - mgMatrixOptNu Q τ‖ ^ 2 ≤
        (1 - η * τ / 2) ^ t * B_param_inf ∧
      l2NormSq (sT.θ - mgMatrixOptTheta Q τ) + l2NormSq (sT.ν - mgMatrixOptNu Q τ) ≤
        (1 - η * τ / 2) ^ t * B_param_l2 := by
  intro U L B_val B_param_inf B_param_l2 sT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hU : 0 ≤ U := add_nonneg (div_nonneg zero_le_one h1γ.le) hδ0
  set M := 1 / (2 * (1 - γ)) + δ
  have hM_eq : (U - (-δ)) / 2 = M := by
    dsimp only [U, M]; field_simp [h1γ.ne']; ring
  obtain ⟨hM_nn, hQb, hQa⟩ := halfWidth_mulVec_le Q hQ
  rw [hM_eq] at hM_nn hQb hQa
  have hM_le_U : M ≤ U := by
    have hhalf : 1 / (2 * (1 - γ)) ≤ 1 / (1 - γ) :=
      (div_le_div_iff₀ (by positivity) h1γ).mpr (by linarith only [h1γ])
    dsimp only [M, U]; linarith only [hhalf]
  have hQ_norm : ‖Q‖ ≤ U := norm_matrix_le_of_Icc hU fun a b ↦
    ⟨by linarith only [(hQ a b).1, div_nonneg zero_le_one h1γ.le], (hQ a b).2⟩
  have hL_nn : 0 ≤ L := add_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B)))
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ ≤ 1 / 2 := by nlinarith only [hstep1, hM_nn, hη0]
  have hr_nn : 0 ≤ (1 - η * τ / 2) ^ t := pow_nonneg (by linarith only [hητ_le]) t
  have hr_le1 : (1 - η * τ / 2) ^ t ≤ 1 :=
    pow_le_one₀ (by linarith only [hητ_le]) (by linarith only [hητ_pos])
  set zStar := entrRegMatrixSaddle Q τ
  obtain ⟨hgS, hhS, hs⟩ := entrRegMatrixSaddle_spec Q hτ0.le
  have hkl0_le : pairKL zStar (onpgPolicy (onpgIter Q η τ 0 0 0)) ≤ L :=
    pairKL_le_log_card_zero_init hgS hhS
  have hkl0_nn : 0 ≤ pairKL zStar (onpgPolicy (onpgIter Q η τ 0 0 0)) :=
    pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
      (fun a ha ↦ absurd ha (softmax_pos _ a).ne') (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
  obtain ⟨hinf_raw, hl2_raw⟩ := onpg_param_con_of_halfWidth Q hτ0 hη0 hM_nn hstep1 hstep2 hQb hQa
    0 0 hgS hhS hs t
  rw [← mgMatrixOptTheta_eq_onpgLimit, ← mgMatrixOptNu_eq_onpgLimit] at hinf_raw hl2_raw
  have hθS_sq : ‖(0 : A → ℝ) - mgMatrixOptTheta Q τ‖ ^ 2 ≤ U ^ 2 / τ ^ 2 := by
    have hnorm : ‖(0 : A → ℝ) - mgMatrixOptTheta Q τ‖ ≤ U / τ := by
      rw [zero_sub, norm_neg]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hU hτ0.le)).mpr fun a ↦ ?_
      change |-(Q *ᵥ zStar.2) a / τ| ≤ U / τ
      rw [abs_div, abs_neg, abs_of_pos hτ0]
      exact div_le_div_of_nonneg_right ((abs_mulVec_apply_le Q zStar.2 a).trans
        (by rw [l1NormVec_of_isProbDist hhS, mul_one]; exact hQ_norm)) hτ0.le
    simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hνS_sq : ‖(0 : B → ℝ) - mgMatrixOptNu Q τ‖ ^ 2 ≤ U ^ 2 / τ ^ 2 := by
    have hnorm : ‖(0 : B → ℝ) - mgMatrixOptNu Q τ‖ ≤ U / τ := by
      rw [zero_sub, norm_neg]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg hU hτ0.le)).mpr fun b ↦ ?_
      change |(Qᵀ *ᵥ zStar.1) b / τ| ≤ U / τ
      rw [abs_div, abs_of_pos hτ0]
      exact div_le_div_of_nonneg_right ((abs_mulVec_apply_le Qᵀ zStar.1 b).trans
        (by rw [matrixMaxNorm_transpose, l1NormVec_of_isProbDist hgS, mul_one]; exact hQ_norm))
        hτ0.le
    simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hC_inf := lyapunov_C_div_le hη0 hτ0 hητ_le (sq_nonneg M)
    (pow_le_pow_left₀ hM_nn hM_le_U 2) hkl0_nn hkl0_le
  have hV0_inf : ‖(0 : A → ℝ) - mgMatrixOptTheta Q τ‖ ^ 2 +
      ‖(0 : B → ℝ) - mgMatrixOptNu Q τ‖ ^ 2 +
      2 * ((1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * M ^ 2 *
        pairKL zStar (onpgPolicy (onpgIter Q η τ 0 0 0)))) / (η * τ) ≤ B_param_inf := by
    have heq : B_param_inf = U ^ 2 / τ ^ 2 + U ^ 2 / τ ^ 2 + 16 * U ^ 2 * L / τ ^ 2 := by
      dsimp only [B_param_inf]; ring
    linarith only [hθS_sq, hνS_sq, hC_inf, heq]
  have hinf : ‖sT.θ - mgMatrixOptTheta Q τ‖ ^ 2 + ‖sT.ν - mgMatrixOptNu Q τ‖ ^ 2 ≤
      (1 - η * τ / 2) ^ t * B_param_inf :=
    hinf_raw.trans (mul_le_mul_of_nonneg_left hV0_inf hr_nn)
  have hA_pos : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hB_pos : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hFrob : matrixFrobSq Q ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * U ^ 2 :=
    (matrixFrobSq_le_card_mul_norm_sq Q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Q) hQ_norm 2) (by positivity))
  have hl2_0θ := (l2NormSq_le_card_mul_norm_sq ((0 : A → ℝ) - mgMatrixOptTheta Q τ)).trans
    (mul_le_mul_of_nonneg_left hθS_sq (Nat.cast_nonneg _))
  have hl2_0ν := (l2NormSq_le_card_mul_norm_sq ((0 : B → ℝ) - mgMatrixOptNu Q τ)).trans
    (mul_le_mul_of_nonneg_left hνS_sq (Nat.cast_nonneg _))
  have hC_l2 := lyapunov_C_div_le hη0 hτ0 hητ_le (matrixFrobSq_nonneg Q) hFrob hkl0_nn hkl0_le
  have hV0_l2 : l2NormSq ((0 : A → ℝ) - mgMatrixOptTheta Q τ) +
      l2NormSq ((0 : B → ℝ) - mgMatrixOptNu Q τ) +
      2 * ((1 + (1 - η * τ) ^ 2 / (η * τ)) * (4 * η ^ 2 * matrixFrobSq Q *
        pairKL zStar (onpgPolicy (onpgIter Q η τ 0 0 0)))) / (η * τ) ≤ B_param_l2 := by
    have hAB : (Fintype.card A : ℝ) + (Fintype.card B : ℝ) ≤
        2 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by nlinarith only [hA_pos, hB_pos]
    have h0sum := mul_le_mul_of_nonneg_right hAB (div_nonneg (sq_nonneg U) (sq_nonneg τ))
    have heq : B_param_l2 = 2 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) * (U ^ 2 / τ ^ 2) +
        16 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) * U ^ 2) * L / τ ^ 2 := by
      dsimp only [B_param_l2, B_param_inf]; ring
    linarith only [hl2_0θ, hl2_0ν, h0sum, hC_l2, heq]
  have hl2 : l2NormSq (sT.θ - mgMatrixOptTheta Q τ) + l2NormSq (sT.ν - mgMatrixOptNu Q τ) ≤
      (1 - η * τ / 2) ^ t * B_param_l2 :=
    hl2_raw.trans (mul_le_mul_of_nonneg_left hV0_l2 hr_nn)
  refine ⟨?_, hinf, hl2⟩
  have hval := abs_entrRegMatrixPayoff_sub_value_le Q hτ0 hM_nn hQb sT.θ sT.ν
  have hkl_t1 : pairKL zStar (softmax sT.θ, softmax sT.ν) ≤ (1 - η * τ / 2) ^ t * L := by
    have hcen := (lemma_distribution_con_cen_bound Q hτ0 hη0 hM_nn hstep1 hstep2 hQb hQa 0 0
      hgS hhS hs (t + 1)).2.1
    have hpow_le : (1 - η * τ) ^ (t + 1) ≤ (1 - η * τ / 2) ^ t := by
      have h1 : (1 - η * τ) ^ (t + 1) ≤ (1 - η * τ) ^ t := by
        rw [pow_succ]
        nlinarith only [hητ_pos, pow_nonneg (show 0 ≤ 1 - η * τ by linarith only [hητ_le]) t]
      exact h1.trans (pow_le_pow_left₀ (by linarith only [hητ_le]) (by linarith only [hητ_pos]) t)
    exact hcen.trans (mul_le_mul hpow_le hkl0_le hkl0_nn hr_nn)
  have hrt_ge : (1 - η * τ / 2) ^ t ≤ Real.sqrt ((1 - η * τ / 2) ^ t) := by
    have hsq : ((1 - η * τ / 2) ^ t) ^ 2 ≤ Real.sqrt ((1 - η * τ / 2) ^ t) ^ 2 := by
      rw [Real.sq_sqrt hr_nn]; nlinarith only [hr_nn, hr_le1]
    simpa [Real.sqrt_sq hr_nn, Real.sqrt_sq (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hterm1 : M * pairKL zStar (softmax sT.θ, softmax sT.ν) ≤
      U * L * Real.sqrt ((1 - η * τ / 2) ^ t) := by
    have hkl_nn : 0 ≤ pairKL zStar (softmax sT.θ, softmax sT.ν) :=
      pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne') (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    exact ((mul_le_mul hM_le_U hkl_t1 hkl_nn hU).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hrt_ge (mul_nonneg hU hL_nn))
  have hterm2 : 2 * τ * (‖sT.θ - mgMatrixOptTheta Q τ‖ + ‖sT.ν - mgMatrixOptNu Q τ‖) ≤
      U * (4 + 16 * L) * Real.sqrt ((1 - η * τ / 2) ^ t) := by
    have hcs : (‖sT.θ - mgMatrixOptTheta Q τ‖ + ‖sT.ν - mgMatrixOptNu Q τ‖) ^ 2 ≤
        2 * ((1 - η * τ / 2) ^ t * B_param_inf) := by
      nlinarith only [hinf, sq_nonneg (‖sT.θ - mgMatrixOptTheta Q τ‖ - ‖sT.ν - mgMatrixOptNu Q τ‖)]
    have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * τ ^ 2)
    have h2 : 4 * τ ^ 2 * (2 * ((1 - η * τ / 2) ^ t * B_param_inf)) =
        (16 + 128 * L) * U ^ 2 * (1 - η * τ / 2) ^ t := by
      dsimp only [B_param_inf]; field_simp [hτ0.ne']; ring
    have h3 : 16 + 128 * L ≤ (4 + 16 * L) ^ 2 := by nlinarith only [hL_nn]
    have hsq : (2 * τ * (‖sT.θ - mgMatrixOptTheta Q τ‖ + ‖sT.ν - mgMatrixOptNu Q τ‖)) ^ 2 ≤
        (U * (4 + 16 * L) * Real.sqrt ((1 - η * τ / 2) ^ t)) ^ 2 := by
      rw [mul_pow (U * (4 + 16 * L)), Real.sq_sqrt hr_nn]
      calc (2 * τ * (‖sT.θ - mgMatrixOptTheta Q τ‖ + ‖sT.ν - mgMatrixOptNu Q τ‖)) ^ 2
          = 4 * τ ^ 2 * (‖sT.θ - mgMatrixOptTheta Q τ‖ + ‖sT.ν - mgMatrixOptNu Q τ‖) ^ 2 := by ring
        _ ≤ (16 + 128 * L) * U ^ 2 * (1 - η * τ / 2) ^ t := h1.trans_eq h2
        _ ≤ (4 + 16 * L) ^ 2 * U ^ 2 * (1 - η * τ / 2) ^ t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg U)) hr_nn
        _ = (U * (4 + 16 * L)) ^ 2 * (1 - η * τ / 2) ^ t := by ring
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs
  have hsum_eq : B_val * Real.sqrt ((1 - η * τ / 2) ^ t) =
      U * L * Real.sqrt ((1 - η * τ / 2) ^ t) +
        U * (4 + 16 * L) * Real.sqrt ((1 - η * τ / 2) ^ t) := by
    dsimp only [B_val]; ring
  linarith only [hval, hterm1, hterm2, hsum_eq]

end HalfWidthBridge

/-! ### 2. Algorithm 3 (`alg:markov_game`), Theorem 6.3, and Corollary 6.4 -/

section TabularMGConvergence

/-- Outer-loop state `(Q, θ, ν, V)` of Algorithm 3 (`alg:markov_game`, `Appendix.tex` lines
1313–1326). -/
structure TabMGONPGState (S A B : Type*) where
  /-- Current state-action Q-value matrix table `Q_t : S → Matrix A B ℝ`. -/
  Q : S → Matrix A B ℝ
  /-- Latest inner-loop Player 1 policy parameters `θ : S → A → ℝ`. -/
  θ : S → A → ℝ
  /-- Latest inner-loop Player 2 policy parameters `ν : S → B → ℝ`. -/
  ν : S → B → ℝ
  /-- Latest inner-loop state-value estimate `V : S → ℝ`. -/
  V : S → ℝ

/-- One outer iteration of Algorithm 3 (`alg:markov_game`): solve each state matrix `st.Q s` with
`T_inner` inner steps of Algorithm 1 initialized at `(0, 0)`, evaluate the regularized stage value
`V' s`, and update `Q' = mgQMat G V'`. -/
noncomputable def tabMGONPGStep {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ) (st : TabMGONPGState S A B) :
    TabMGONPGState S A B :=
  let θ' : S → A → ℝ := fun s ↦ (onpgIter (st.Q s) η τ 0 0 T_inner).θ
  let ν' : S → B → ℝ := fun s ↦ (onpgIter (st.Q s) η τ 0 0 T_inner).ν
  let V' : S → ℝ := fun s ↦ entrRegMatrixPayoff (st.Q s) τ (softmax (θ' s)) (softmax (ν' s))
  ⟨mgQMat G V', θ', ν', V'⟩

/-- Outer-loop iterates of Algorithm 3 (`alg:markov_game`), initialized at `Q_0 = 0`. -/
noncomputable def tabMGONPGIter {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ) : ℕ → TabMGONPGState S A B
  | 0 => ⟨0, 0, 0, 0⟩
  | t + 1 => tabMGONPGStep G τ η T_inner (tabMGONPGIter G τ η T_inner t)

/-- Player 1 parameter iterate output after running `T_inner` inner ONPG steps on `Q_t`
(`Appendix.tex` lines 1463–1484). -/
noncomputable def tabMGONPGTheta {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) : S → A → ℝ :=
  (tabMGONPGIter G τ η T_inner (t + 1)).θ

/-- Player 2 parameter iterate output after running `T_inner` inner ONPG steps on `Q_t`
(`Appendix.tex` lines 1463–1484). -/
noncomputable def tabMGONPGNu {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) : S → B → ℝ :=
  (tabMGONPGIter G τ η T_inner (t + 1)).ν

/-- Initial state of `tabMGONPGIter`. -/
@[simp] theorem tabMGONPGIter_zero {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ) :
    tabMGONPGIter G τ η T_inner 0 = ⟨0, 0, 0, 0⟩ := rfl

/-- Evaluation formula for `tabMGONPGTheta`. -/
theorem tabMGONPGTheta_apply {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) (s : S) :
    tabMGONPGTheta G τ η T_inner t s =
      (onpgIter ((tabMGONPGIter G τ η T_inner t).Q s) η τ 0 0 T_inner).θ := rfl

/-- Evaluation formula for `tabMGONPGNu`. -/
theorem tabMGONPGNu_apply {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) (s : S) :
    tabMGONPGNu G τ η T_inner t s =
      (onpgIter ((tabMGONPGIter G τ η T_inner t).Q s) η τ 0 0 T_inner).ν := rfl

/-- Shifted interval preservation: if `V ∈ [-δ - ε_v, 1 / (1 - γ) + δ + ε_v]` and
`ε_v ≤ (1 - γ) * δ`, then `mgQMat G V s a b ∈ [-δ, 1 / (1 - γ) + δ]`. -/
theorem mgQMat_mem_shifted_Icc {S A B : Type*} [Fintype S]
    (G : ZeroSumMarkovGame S A B) {V : S → ℝ} {δ ε_v : ℝ}
    (hεv0 : 0 ≤ ε_v) (hεv_le : ε_v ≤ (1 - G.γ) * δ)
    (hV : ∀ s', -δ - ε_v ≤ V s' ∧ V s' ≤ 1 / (1 - G.γ) + δ + ε_v)
    (s : S) (a : A) (b : B) :
    -δ ≤ mgQMat G V s a b ∧ mgQMat G V s a b ≤ 1 / (1 - G.γ) + δ := by
  have h1γ := G.one_sub_gamma_pos
  have hγ_nn := G.hγ_nonneg
  have hγ_le1 : G.γ ≤ 1 := G.hγ_lt_one.le
  have hsum_lo : -δ - ε_v ≤ ∑ s' : S, (G.trans s a b s').toReal * V s' :=
    calc -δ - ε_v = ∑ s' : S, (G.trans s a b s').toReal * (-δ - ε_v) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ s' : S, (G.trans s a b s').toReal * V s' := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hV s').1 ENNReal.toReal_nonneg
  have hsum_hi : ∑ s' : S, (G.trans s a b s').toReal * V s' ≤ 1 / (1 - G.γ) + δ + ε_v :=
    calc ∑ s' : S, (G.trans s a b s').toReal * V s'
        ≤ ∑ s' : S, (G.trans s a b s').toReal * (1 / (1 - G.γ) + δ + ε_v) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s').2 ENNReal.toReal_nonneg
      _ = 1 / (1 - G.γ) + δ + ε_v := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hγ_prod : G.γ * ε_v ≤ (1 - G.γ) * δ := by nlinarith only [hγ_le1, hεv0, hεv_le]
  have h1_id : 1 + G.γ * (1 / (1 - G.γ)) = 1 / (1 - G.γ) := by field_simp [h1γ.ne']; ring
  rw [mgQMat_apply]
  exact ⟨by nlinarith only [G.reward_nonneg s a b, hγ_nn, hsum_lo, hγ_prod],
    by nlinarith only [G.reward_le_one s a b, hγ_nn, hsum_hi, hγ_prod, h1_id]⟩

/-- **Inductive Q-box invariant and contraction (`eq:ref_Q_conv_cen`, `Appendix.tex` line 1446)**:
if inner ONPG solves every stage matrix in `[-δ, 1 / (1 - γ) + δ]` to value accuracy
`ε_v ≤ (1 - γ) * δ`, then every outer iterate `Q_t` remains in `[-δ, 1 / (1 - γ) + δ]` and
satisfies `‖Q_t s - Q*_τ s‖ ≤ γ^t / (1 - γ) + γ * ε_v / (1 - γ)`. -/
theorem tabMGONPG_Q_bound_and_err {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (G : ZeroSumMarkovGame S A A) {τ η δ ε_v : ℝ} (hτ0 : 0 < τ) (hδ0 : 0 ≤ δ)
    (hεv0 : 0 ≤ ε_v) (hεv_le : ε_v ≤ (1 - G.γ) * δ) (T_inner : ℕ)
    (hinner : ∀ (Q : Matrix A A ℝ),
      (∀ a b, -δ ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + δ) →
      let sT := onpgIter Q η τ 0 0 T_inner
      |entrRegMatrixPayoff Q τ (softmax sT.θ) (softmax sT.ν) - entrRegMatrixValue Q τ| ≤ ε_v)
    (t : ℕ) (s : S) :
    (∀ a b, -δ ≤ (tabMGONPGIter G τ η T_inner t).Q s a b ∧
        (tabMGONPGIter G τ η T_inner t).Q s a b ≤ 1 / (1 - G.γ) + δ) ∧
      ‖(tabMGONPGIter G τ η T_inner t).Q s - mgOptQ G τ s‖ ≤
        G.γ ^ t * (1 / (1 - G.γ)) + G.γ * ε_v / (1 - G.γ) := by
  have h1γ := G.one_sub_gamma_pos
  suffices h : ∀ k : ℕ,
      (∀ s' a b, -δ ≤ (tabMGONPGIter G τ η T_inner k).Q s' a b ∧
          (tabMGONPGIter G τ η T_inner k).Q s' a b ≤ 1 / (1 - G.γ) + δ) ∧
        (∀ s', ‖(tabMGONPGIter G τ η T_inner k).Q s' - mgOptQ G τ s'‖ ≤
          G.γ ^ k * (1 / (1 - G.γ)) + G.γ * ε_v / (1 - G.γ)) from
    ⟨(h t).1 s, (h t).2 s⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun s' a b ↦ ?_, fun s' ↦ ?_⟩
    · simp only [tabMGONPGIter_zero, Pi.zero_apply, Matrix.zero_apply]
      exact ⟨by linarith only [hδ0], add_nonneg (div_nonneg zero_le_one h1γ.le) hδ0⟩
    · simp only [tabMGONPGIter_zero, Pi.zero_apply, zero_sub, norm_neg, pow_zero, one_mul]
      have hQopt : ‖mgOptQ G τ s'‖ ≤ 1 / (1 - G.γ) :=
        norm_matrix_le_of_Icc (div_nonneg zero_le_one h1γ.le) fun a b ↦
          ⟨by linarith only [(mgOptQ_mem_Icc G hτ0.le s' a b).1, div_nonneg zero_le_one h1γ.le],
           (mgOptQ_mem_Icc G hτ0.le s' a b).2⟩
      have hnn : 0 ≤ G.γ * ε_v / (1 - G.γ) := div_nonneg (mul_nonneg G.hγ_nonneg hεv0) h1γ.le
      linarith only [hQopt, hnn]
  | succ k ih =>
    obtain ⟨hQ_box, hQ_err⟩ := ih
    set st := tabMGONPGIter G τ η T_inner k
    set V' : S → ℝ := (tabMGONPGIter G τ η T_inner (k + 1)).V
    have hV'_err : ∀ s', |V' s' - entrRegMatrixValue (st.Q s') τ| ≤ ε_v :=
      fun s' ↦ hinner (st.Q s') (hQ_box s')
    have hV'_box : ∀ s', -δ - ε_v ≤ V' s' ∧ V' s' ≤ 1 / (1 - G.γ) + δ + ε_v := fun s' ↦ by
      have hval := entrRegMatrixValue_mem_Icc (st.Q s') hτ0.le
        (fun a b ↦ (hQ_box s' a b).1) (fun a b ↦ (hQ_box s' a b).2)
      have habs := abs_le.mp (hV'_err s')
      exact ⟨by linarith only [hval.1, habs.1], by linarith only [hval.2, habs.2]⟩
    refine ⟨fun s' a b ↦ mgQMat_mem_shifted_Icc G hεv0 hεv_le hV'_box s' a b, fun s' ↦ ?_⟩
    have hεQ_nn : 0 ≤ G.γ ^ k * (1 / (1 - G.γ)) + G.γ * ε_v / (1 - G.γ) :=
      add_nonneg (mul_nonneg (pow_nonneg G.hγ_nonneg k) (div_nonneg zero_le_one h1γ.le))
        (div_nonneg (mul_nonneg G.hγ_nonneg hεv0) h1γ.le)
    have hcon := norm_mgQMat_sub_mgOptQ_le G hτ0.le st.Q V' hεv0 hεQ_nn hV'_err hQ_err s'
    exact hcon.trans_eq (by rw [pow_succ]; field_simp [h1γ.ne']; ring)

/-- **Parameter error decomposition (`Appendix.tex` eqs. (1465)–(1480), repaired `1 / τ²`
scaling)**: for any state `s`, parameter error splits into the inner optimization error and the
`(1 / τ²)`-Lipschitz equilibrium sensitivity term. -/
theorem thm_Markov_game_convergence_decomp {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : ZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 < τ)
    (Q : S → Matrix A B ℝ) (θ : S → A → ℝ) (ν : S → B → ℝ) (s : S) :
    l2NormSq (θ s - mgOptTheta G τ s) ≤
        2 * l2NormSq (θ s - mgMatrixOptTheta (Q s) τ) +
          (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq (mgOptQ G τ s)) *
            matrixFrobSq (Q s - mgOptQ G τ s) ∧
      l2NormSq (ν s - mgOptNu G τ s) ≤
        2 * l2NormSq (ν s - mgMatrixOptNu (Q s) τ) +
          (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq (mgOptQ G τ s)) *
            matrixFrobSq (Q s - mgOptQ G τ s) := by
  obtain ⟨hsθ, hsν⟩ := l2NormSq_mgMatrixOpt_sub_le (Q s) (mgOptQ G τ s) hτ
  rw [mgOptTheta_eq_matrixOpt, mgOptNu_eq_matrixOpt]
  have hspθ : θ s - mgMatrixOptTheta (mgOptQ G τ s) τ =
      (θ s - mgMatrixOptTheta (Q s) τ) +
        (mgMatrixOptTheta (Q s) τ - mgMatrixOptTheta (mgOptQ G τ s) τ) := by abel
  have hspν : ν s - mgMatrixOptNu (mgOptQ G τ s) τ =
      (ν s - mgMatrixOptNu (Q s) τ) +
        (mgMatrixOptNu (Q s) τ - mgMatrixOptNu (mgOptQ G τ s) τ) := by abel
  refine ⟨?_, ?_⟩
  · rw [hspθ]
    have htri := l2NormSq_add_le_two (θ s - mgMatrixOptTheta (Q s) τ)
      (mgMatrixOptTheta (Q s) τ - mgMatrixOptTheta (mgOptQ G τ s) τ)
    have hmul : 2 * l2NormSq (mgMatrixOptTheta (Q s) τ - mgMatrixOptTheta (mgOptQ G τ s) τ) ≤
        (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq (mgOptQ G τ s)) *
          matrixFrobSq (Q s - mgOptQ G τ s) :=
      (mul_le_mul_of_nonneg_left hsθ zero_le_two).trans_eq (by ring)
    linarith only [htri, hmul]
  · rw [hspν]
    have htri := l2NormSq_add_le_two (ν s - mgMatrixOptNu (Q s) τ)
      (mgMatrixOptNu (Q s) τ - mgMatrixOptNu (mgOptQ G τ s) τ)
    have hmul : 2 * l2NormSq (mgMatrixOptNu (Q s) τ - mgMatrixOptNu (mgOptQ G τ s) τ) ≤
        (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq (mgOptQ G τ s)) *
          matrixFrobSq (Q s - mgOptQ G τ s) :=
      (mul_le_mul_of_nonneg_left hsν zero_le_two).trans_eq (by ring)
    linarith only [htri, hmul]

private lemma sens_term_le_aux {S_card n τ γ Lf ε : ℝ} (hS1 : 1 ≤ S_card) (hn1 : 1 ≤ n)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (h1γ : 0 < 1 - γ) (hLf1 : 1 ≤ Lf) (hε : 0 < ε) :
    let M_sens := 3 * S_card * n * Lf / τ * (1 + 2 * n / (τ * (1 - γ)))
    let ε_Q := ε / M_sens
    1 ≤ M_sens ∧
      (4 / τ ^ 2) * (Lf + (4 / τ ^ 2) * Lf * (n ^ 2 / (1 - γ) ^ 2)) * (n ^ 2 * ε_Q ^ 2) ≤
        ε ^ 2 / (2 * S_card) := by
  intro M_sens ε_Q
  have hMs1 : 1 ≤ M_sens := by
    have h1 : 1 ≤ 3 * S_card * n * Lf / τ := by
      rw [le_div_iff₀ hτ0]; nlinarith only [hS1, hn1, hLf1, hτ1, mul_le_mul hS1 hn1 zero_le_one
        (by linarith only [hS1])]
    have h2 : 1 ≤ 1 + 2 * n / (τ * (1 - γ)) := le_add_of_nonneg_right (by positivity)
    dsimp only [M_sens]; nlinarith only [h1, h2]
  have hMs_pos : 0 < M_sens := lt_of_lt_of_le zero_lt_one hMs1
  refine ⟨hMs1, ?_⟩
  have hfac : 1 + (2 * n / (τ * (1 - γ))) ^ 2 ≤ (1 + 2 * n / (τ * (1 - γ))) ^ 2 := by
    have hnn : 0 ≤ 2 * n / (τ * (1 - γ)) := by positivity
    nlinarith only [hnn]
  have hL_eq : Lf + (4 / τ ^ 2) * Lf * (n ^ 2 / (1 - γ) ^ 2) =
      Lf * (1 + (2 * n / (τ * (1 - γ))) ^ 2) := by field_simp [hτ0.ne', h1γ.ne']; ring
  have h89 : 8 * S_card * Lf ≤ 9 * S_card ^ 2 * Lf ^ 2 := by
    have hSL : 1 ≤ S_card * Lf := by nlinarith only [hS1, hLf1]
    nlinarith only [hSL]
  have hM2 : 2 * S_card * ((4 / τ ^ 2) * (Lf * (1 + (2 * n / (τ * (1 - γ))) ^ 2)) * n ^ 2) ≤
      M_sens ^ 2 := by
    have h1 := mul_le_mul h89 hfac (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n / τ) ^ 2)
    have hLHS : 2 * S_card * ((4 / τ ^ 2) * (Lf * (1 + (2 * n / (τ * (1 - γ))) ^ 2)) * n ^ 2) =
        8 * S_card * Lf * (1 + (2 * n / (τ * (1 - γ))) ^ 2) * (n / τ) ^ 2 := by
      field_simp [hτ0.ne']; ring
    have hRHS : M_sens ^ 2 =
        9 * S_card ^ 2 * Lf ^ 2 * (1 + 2 * n / (τ * (1 - γ))) ^ 2 * (n / τ) ^ 2 := by
      dsimp only [M_sens]; field_simp [hτ0.ne']; ring
    linarith only [h2, hLHS, hRHS]
  rw [hL_eq, le_div_iff₀ (by positivity : 0 < 2 * S_card)]
  have hmul := mul_le_mul_of_nonneg_right hM2 (sq_nonneg ε_Q)
  have hR : M_sens ^ 2 * ε_Q ^ 2 = ε ^ 2 := by dsimp only [ε_Q]; field_simp [hMs_pos.ne']
  linarith only [hmul, hR]

/-- Explicit upper bound on `2 / (η * τ)` when `τ = min 1 ((1 - γ) * ε / (4 * log m))` and
`η = mgONPGStepsize γ τ m`. -/
theorem two_div_mgONPGStepsize_mul_tau_le {γ ε : ℝ} {m : ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) (hm : 2 ≤ m) :
    let n : ℝ := (m : ℝ)
    let τ := min 1 ((1 - γ) * ε / (4 * Real.log n))
    2 / (mgONPGStepsize γ τ m * τ) ≤
      (4 / (1 - γ)) * (max 1 (4 * Real.log n / ((1 - γ) * ε)) + Real.log n + 1) := by
  intro n τ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hn_gt1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by norm_num) hm)
  have hlog : 0 < Real.log n := Real.log_pos hn_gt1
  have hτ0 : 0 < τ := lt_min zero_lt_one (by positivity)
  have hD : 0 < 1 + τ * (Real.log n + 1 - γ) := by nlinarith only [hτ0, hlog, h1γ]
  have hrew : 2 / (mgONPGStepsize γ τ m * τ) =
      (4 / (1 - γ)) * (1 / τ + Real.log n + (1 - γ)) := by
    rw [mgONPGStepsize_def]; dsimp only [n]; field_simp [h1γ.ne', hτ0.ne', hD.ne']; ring
  have hinvτ : 1 / τ ≤ max 1 (4 * Real.log n / ((1 - γ) * ε)) := by
    rcases le_total 1 ((1 - γ) * ε / (4 * Real.log n)) with h | h
    · rw [show τ = 1 from min_eq_left h, div_one]; exact le_max_left _ _
    · rw [show τ = (1 - γ) * ε / (4 * Real.log n) from min_eq_right h, one_div_div]
      exact le_max_right _ _
  rw [hrew]; exact mul_le_mul_of_nonneg_left (by linarith only [hinvτ, hγ0]) (by positivity)

/-- Global sum of per-state squared `ℓ²` errors from decomposed per-state bounds. -/
theorem sum_l2NormSq_le_of_decomp {S A : Type*} [Fintype S] [Fintype A]
    {f g : S → A → ℝ} {a b : S → ℝ} {ε : ℝ} (hS : (0 : ℝ) < (Fintype.card S : ℝ))
    (hdec : ∀ s, l2NormSq (f s - g s) ≤ 2 * a s + b s)
    (ha : ∀ s, a s ≤ ε ^ 2 / (4 * (Fintype.card S : ℝ)))
    (hb : ∀ s, b s ≤ ε ^ 2 / (2 * (Fintype.card S : ℝ))) :
    ∑ s : S, l2NormSq (f s - g s) ≤ ε ^ 2 := by
  calc ∑ s : S, l2NormSq (f s - g s)
      ≤ ∑ _s : S, (ε ^ 2 / (Fintype.card S : ℝ)) := Finset.sum_le_sum fun s _ ↦ by
        have heq : 2 * (ε ^ 2 / (4 * (Fintype.card S : ℝ))) +
            ε ^ 2 / (2 * (Fintype.card S : ℝ)) = ε ^ 2 / (Fintype.card S : ℝ) := by
          field_simp [hS.ne']; ring
        linarith only [hdec s, ha s, hb s, heq]
    _ = ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hS.ne']

/-- **Theorem 6.3 (`thm:Markov_game_convergence`, `Markov.tex` lines 272–287)**:
for any symmetric finite two-player zero-sum Markov game `G`, `0 < τ ≤ 1`, `ε > 0`, and exact
stepsize `η = mgONPGStepsize G.γ τ |A|`, there exist explicit logarithmic iteration thresholds
`T_in` and `T_out` (incorporating the repaired `1 / τ²` sensitivity scaling) such that for all
`t_in ≥ T_in` and `t_out ≥ T_out`, Algorithm 3 satisfies `‖Q_{t_out} s - Q*_τ s‖ ≤ ε` for all `s`,
global `ℓ²` parameter errors `∑ s, ‖θ_{t_out} s - θ*_τ s‖₂² ≤ ε²` and
`∑ s, ‖ν_{t_out} s - ν*_τ s‖₂² ≤ ε²`, and hence per-state `max { l2Dist θ, l2Dist ν } ≤ ε`. -/
theorem thm_Markov_game_convergence {S A : Type*} [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] (G : ZeroSumMarkovGame S A A)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    let n : ℝ := (Fintype.card A : ℝ)
    let S_card : ℝ := (Fintype.card S : ℝ)
    let η := mgONPGStepsize G.γ τ (Fintype.card A)
    let U := 1 / (1 - G.γ) + τ / 2
    let L := 2 * Real.log n
    let B_val := U * (4 + 17 * L)
    let B_param := n ^ 2 * ((2 + 16 * L) * U ^ 2 / τ ^ 2)
    let M_sens := 3 * S_card * n / τ * (1 + 2 * n / (τ * (1 - G.γ)))
    let ε_Q := ε / M_sens
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (4 * S_card * B_param / ε ^ 2)
    let R_out := 2 / ((1 - G.γ) * ε_Q)
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (2 / (η * τ)) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        (∀ s, ‖(tabMGONPGIter G τ η t_in t_out).Q s - mgOptQ G τ s‖ ≤ ε) ∧
        (∑ s, l2NormSq (tabMGONPGTheta G τ η t_in t_out s - mgOptTheta G τ s) ≤ ε ^ 2) ∧
        (∑ s, l2NormSq (tabMGONPGNu G τ η t_in t_out s - mgOptNu G τ s) ≤ ε ^ 2) ∧
        (∀ s, max (l2Dist (tabMGONPGTheta G τ η t_in t_out s) (mgOptTheta G τ s))
            (l2Dist (tabMGONPGNu G τ η t_in t_out s) (mgOptNu G τ s)) ≤ ε) := by
  intro n S_card η U L B_val B_param M_sens ε_Q ε_v R_in R_out
  have h1γ := G.one_sub_gamma_pos
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ S_card := Nat.one_le_cast.mpr Fintype.card_pos
  have hL_nn : 0 ≤ L := by dsimp only [L]; exact mul_nonneg zero_le_two (Real.log_nonneg hn1)
  have hBv_nn : 0 ≤ B_val := by dsimp only [B_val, U]; positivity
  have hBp_nn : 0 ≤ B_param := by dsimp only [B_param, U]; positivity
  obtain ⟨hMs_ge1, hsens_raw⟩ := sens_term_le_aux hS1 hn1 hτ0 hτ1 h1γ le_rfl hε
  simp only [mul_one] at hMs_ge1 hsens_raw
  have hεQ_pos : 0 < ε_Q := div_pos hε (lt_of_lt_of_le zero_lt_one hMs_ge1)
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by positivity)
  obtain ⟨hη0, hstep1, hstep2⟩ : 0 < η ∧ 2 * η * (τ + (1 / (2 * (1 - G.γ)) + τ / 2)) ≤ 1 ∧
      4 * η * (1 / (2 * (1 - G.γ)) + τ / 2) ≤ 1 :=
    mgONPGStepsize_valid G.hγ_nonneg G.hγ_lt_one hτ0 hτ1 Fintype.card_pos (half_pos hτ0).le le_rfl
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ / 2 ≤ 1 := by
    have : 0 ≤ 1 / (2 * (1 - G.γ)) + τ / 2 := by positivity
    nlinarith only [hstep1, this, hη0]
  let x_in : ℝ := (2 / (η * τ)) * Real.log (max 1 R_in)
  let x_out : ℝ := (1 / (1 - G.γ)) * Real.log (max 1 R_out)
  refine ⟨Nat.ceil x_in + 1, Nat.ceil x_out + 1,
    nat_ceil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    nat_ceil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    fun t_in ht_in t_out ht_out ↦ ?_⟩
  obtain ⟨ht_in1, hge_in⟩ := ge_of_ge_nat_ceil_add_one ht_in
  obtain ⟨_, hge_out'⟩ := ge_of_ge_nat_ceil_add_one ht_out
  have hge_out : x_out ≤ (t_out : ℝ) := hge_out'.trans (by exact_mod_cast Nat.sub_le t_out 1)
  have ht_in_eq : (t_in - 1) + 1 = t_in := Nat.sub_add_cancel ht_in1
  have hdec_val := decay_of_ge_max_log_left hητ_pos hητ_le (sq_nonneg B_val)
    (sq_pos_of_pos hεv_pos) hge_in
  have hdec_param := decay_of_ge_max_log_right hητ_pos hητ_le (by positivity)
    (sq_pos_of_pos hε) hge_in
  have hinner_val : ∀ (Q : Matrix A A ℝ),
      (∀ a b, -(τ / 2) ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + τ / 2) →
      let sT := onpgIter Q η τ 0 0 t_in
      |entrRegMatrixPayoff Q τ (softmax sT.θ) (softmax sT.ν) - entrRegMatrixValue Q τ| ≤ ε_v := by
    intro Q hQ
    have hu := (onpg_inner_value_and_param_uniform_bound Q G.hγ_lt_one hτ0
      (half_pos hτ0).le hQ hη0 hstep1 hstep2 (t_in - 1)).1
    rw [ht_in_eq, show Real.log (Fintype.card A) + Real.log (Fintype.card A) = L by
      dsimp only [L, n]; ring] at hu
    exact hu.trans (sqrt_mul_le_of_sq (pow_nonneg (by linarith only [hητ_le]) _) hBv_nn hεv_pos.le
      hdec_val)
  have hQ_all := fun s ↦ tabMGONPG_Q_bound_and_err G hτ0 (half_pos hτ0).le hεv_pos.le
    (min_le_left _ _) t_in hinner_val t_out s
  have hQ_err_εQ : ∀ s, ‖(tabMGONPGIter G τ η t_in t_out).Q s - mgOptQ G τ s‖ ≤ ε_Q := fun s ↦
    q_err_le_of_iter_bound G.hγ_nonneg G.hγ_lt_one hεQ_pos hεv_pos (min_le_right _ _) hge_out
      (hQ_all s).2
  have hsens_state : ∀ s,
      (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq (mgOptQ G τ s)) *
        matrixFrobSq ((tabMGONPGIter G τ η t_in t_out).Q s - mgOptQ G τ s) ≤
      ε ^ 2 / (2 * S_card) := fun s ↦ by
    have hQopt_norm : ‖mgOptQ G τ s‖ ≤ 1 / (1 - G.γ) :=
      norm_matrix_le_of_Icc (div_nonneg zero_le_one h1γ.le) fun a b ↦
        ⟨by linarith only [(mgOptQ_mem_Icc G hτ0.le s a b).1, div_nonneg zero_le_one h1γ.le],
         (mgOptQ_mem_Icc G hτ0.le s a b).2⟩
    have hFopt : matrixFrobSq (mgOptQ G τ s) ≤ n ^ 2 / (1 - G.γ) ^ 2 :=
      ((matrixFrobSq_le_card_mul_norm_sq _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hQopt_norm 2) (by positivity))).trans_eq
        (by dsimp only [n]; field_simp [h1γ.ne'])
    have hFdiff : matrixFrobSq ((tabMGONPGIter G τ η t_in t_out).Q s - mgOptQ G τ s) ≤
        n ^ 2 * ε_Q ^ 2 :=
      ((matrixFrobSq_le_card_mul_norm_sq _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hQ_err_εQ s) 2) (by positivity))).trans_eq
        (by dsimp only [n]; ring)
    have hfac : (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * matrixFrobSq (mgOptQ G τ s)) ≤
        (4 / τ ^ 2) * (1 + (4 / τ ^ 2) * (n ^ 2 / (1 - G.γ) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFopt (by positivity : 0 ≤ 4 / τ ^ 2)))
        (by positivity)
    exact (mul_le_mul hfac hFdiff (matrixFrobSq_nonneg _) (by positivity)).trans hsens_raw
  have hinner_state : ∀ s,
      l2NormSq (tabMGONPGTheta G τ η t_in t_out s -
          mgMatrixOptTheta ((tabMGONPGIter G τ η t_in t_out).Q s) τ) ≤ ε ^ 2 / (4 * S_card) ∧
      l2NormSq (tabMGONPGNu G τ η t_in t_out s -
          mgMatrixOptNu ((tabMGONPGIter G τ η t_in t_out).Q s) τ) ≤ ε ^ 2 / (4 * S_card) :=
    fun s ↦ by
      set Q := (tabMGONPGIter G τ η t_in t_out).Q s
      have hu := (onpg_inner_value_and_param_uniform_bound Q G.hγ_lt_one hτ0
        (half_pos hτ0).le (hQ_all s).1 hη0 hstep1 hstep2 (t_in - 1)).2.2
      rw [ht_in_eq, show Real.log (Fintype.card A) + Real.log (Fintype.card A) = L by
        dsimp only [L, n]; ring,
        show (Fintype.card A : ℝ) * (Fintype.card A : ℝ) * ((2 + 16 * L) * U ^ 2 / τ ^ 2) =
          B_param by dsimp only [B_param, n]; ring] at hu
      have hbd : (1 - η * τ / 2) ^ (t_in - 1) * B_param ≤ ε ^ 2 / (4 * S_card) :=
        (le_div_iff₀ (by positivity : 0 < 4 * S_card)).mpr (by linarith only [hdec_param])
      rw [tabMGONPGTheta_apply, tabMGONPGNu_apply]
      exact ⟨by linarith only [hu, hbd,
          l2NormSq_nonneg ((onpgIter Q η τ 0 0 t_in).ν - mgMatrixOptNu Q τ)],
        by linarith only [hu, hbd,
          l2NormSq_nonneg ((onpgIter Q η τ 0 0 t_in).θ - mgMatrixOptTheta Q τ)]⟩
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := lt_of_lt_of_le zero_lt_one hS1
  have hsum_θ := sum_l2NormSq_le_of_decomp hS_pos
    (fun s ↦ (thm_Markov_game_convergence_decomp G hτ0 (tabMGONPGIter G τ η t_in t_out).Q
      (tabMGONPGTheta G τ η t_in t_out) (tabMGONPGNu G τ η t_in t_out) s).1)
    (fun s ↦ (hinner_state s).1) hsens_state
  have hsum_ν := sum_l2NormSq_le_of_decomp hS_pos
    (fun s ↦ (thm_Markov_game_convergence_decomp G hτ0 (tabMGONPGIter G τ η t_in t_out).Q
      (tabMGONPGTheta G τ η t_in t_out) (tabMGONPGNu G τ η t_in t_out) s).2)
    (fun s ↦ (hinner_state s).2) hsens_state
  exact ⟨fun s ↦ (hQ_err_εQ s).trans (div_le_self hε.le hMs_ge1), hsum_θ, hsum_ν,
    fun s ↦ max_le (l2Dist_le_of_sum_l2NormSq_le hε.le hsum_θ s)
      (l2Dist_le_of_sum_l2NormSq_le hε.le hsum_ν s)⟩

/-- **Corollary 6.4 (`cor:MG_relation_unreg`, `Markov.tex` lines 290–293)**:
setting `τ = min 1 ((1 - γ) * ε / (4 * log |A|))` and `η = mgONPGStepsize G.γ τ |A|`, explicit
logarithmic iteration thresholds `T_in = O((log n / ((1 - γ)² ε)) * log (1 / ε))` and
`T_out = O((1 / (1 - γ)) * log (1 / ε))` guarantee that Algorithm 3 outputs an unregularized
parameterized `ε`-Nash equilibrium (`IsParamEpsNashMG G 0 ε`) for all `t_in ≥ T_in`,
`t_out ≥ T_out`. -/
theorem cor_MG_relation_unreg {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (G : ZeroSumMarkovGame S A A) (hcard : 2 ≤ Fintype.card A) {ε : ℝ} (hε : 0 < ε) :
    let n : ℝ := (Fintype.card A : ℝ)
    let τ := min 1 ((1 - G.γ) * ε / (4 * Real.log n))
    let η := mgONPGStepsize G.γ τ (Fintype.card A)
    let ε_Q := τ * (1 - G.γ) ^ 2 * ε / 24
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let B_val := (1 / (1 - G.γ) + τ / 2) * (4 + 34 * Real.log n)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (4 * Real.log n / ((1 - G.γ) ^ 2 * ε / 12) ^ 2)
    let R_out := 2 / ((1 - G.γ) * ε_Q)
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (4 / (1 - G.γ)) * (max 1 (4 * Real.log n / ((1 - G.γ) * ε)) +
        Real.log n + 1) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        IsParamEpsNashMG G 0 ε (tabMGONPGTheta G τ η t_in t_out)
          (tabMGONPGNu G τ η t_in t_out) := by
  intro n τ η ε_Q ε_v B_val R_in R_out
  have h1γ := G.one_sub_gamma_pos
  have hn_gt1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by norm_num) hcard)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hτ0 : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hεQ_pos : 0 < ε_Q := by dsimp only [ε_Q]; positivity
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by positivity)
  have hBv_nn : 0 ≤ B_val := by dsimp only [B_val]; positivity
  obtain ⟨hη0, hstep1, hstep2⟩ : 0 < η ∧ 2 * η * (τ + (1 / (2 * (1 - G.γ)) + τ / 2)) ≤ 1 ∧
      4 * η * (1 / (2 * (1 - G.γ)) + τ / 2) ≤ 1 :=
    mgONPGStepsize_valid G.hγ_nonneg G.hγ_lt_one hτ0 hτ1 Fintype.card_pos (half_pos hτ0).le le_rfl
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ / 2 ≤ 1 := by
    have : 0 ≤ 1 / (2 * (1 - G.γ)) + τ / 2 := by positivity
    nlinarith only [hstep1, this, hη0]
  have h2_div := two_div_mgONPGStepsize_mul_tau_le G.hγ_nonneg G.hγ_lt_one hε hcard
  let x_in : ℝ := (2 / (η * τ)) * Real.log (max 1 R_in)
  let x_out : ℝ := (1 / (1 - G.γ)) * Real.log (max 1 R_out)
  refine ⟨Nat.ceil x_in + 1, Nat.ceil x_out + 1, ?_,
    nat_ceil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    fun t_in ht_in t_out ht_out ↦ ?_⟩
  · have h1 := nat_ceil_add_one_le (mul_nonneg (by positivity)
      (Real.log_nonneg (le_max_left (1 : ℝ) R_in)) : 0 ≤ x_in)
    have h2 := mul_le_mul_of_nonneg_right h2_div (Real.log_nonneg (le_max_left (1 : ℝ) R_in))
    linarith only [h1, h2]
  obtain ⟨ht_in1, hge_in⟩ := ge_of_ge_nat_ceil_add_one ht_in
  obtain ⟨_, hge_out'⟩ := ge_of_ge_nat_ceil_add_one ht_out
  have hge_out : x_out ≤ (t_out : ℝ) := hge_out'.trans (by exact_mod_cast Nat.sub_le t_out 1)
  have ht_in_eq : (t_in - 1) + 1 = t_in := Nat.sub_add_cancel ht_in1
  have hdec_val := decay_of_ge_max_log_left hητ_pos hητ_le (sq_nonneg B_val)
    (sq_pos_of_pos hεv_pos) hge_in
  have hdec_kl := decay_of_ge_max_log_right hητ_pos hητ_le (by positivity) (by positivity) hge_in
  have hinner_val : ∀ (Q : Matrix A A ℝ),
      (∀ a b, -(τ / 2) ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + τ / 2) →
      let sT := onpgIter Q η τ 0 0 t_in
      |entrRegMatrixPayoff Q τ (softmax sT.θ) (softmax sT.ν) - entrRegMatrixValue Q τ| ≤ ε_v := by
    intro Q hQ
    have hu := (onpg_inner_value_and_param_uniform_bound Q G.hγ_lt_one hτ0
      (half_pos hτ0).le hQ hη0 hstep1 hstep2 (t_in - 1)).1
    rw [ht_in_eq, show (1 / (1 - G.γ) + τ / 2) * (4 + 17 * (Real.log (Fintype.card A) +
      Real.log (Fintype.card A))) = B_val by dsimp only [B_val, n]; ring] at hu
    exact hu.trans (sqrt_mul_le_of_sq (pow_nonneg (by linarith only [hητ_le]) _) hBv_nn hεv_pos.le
      hdec_val)
  have hQ_all := fun s ↦ tabMGONPG_Q_bound_and_err G hτ0 (half_pos hτ0).le hεv_pos.le
    (min_le_left _ _) t_in hinner_val t_out s
  have hQ_err : ∀ s, ‖(tabMGONPGIter G τ η t_in t_out).Q s - mgOptQ G τ s‖ ≤ ε_Q := fun s ↦
    q_err_le_of_iter_bound G.hγ_nonneg G.hγ_lt_one hεQ_pos hεv_pos (min_le_right _ _) hge_out
      (hQ_all s).2
  have hl1_both : ∀ s,
      l1NormVec (softmax (tabMGONPGTheta G τ η t_in t_out s) - mgOptPolicyG G τ s) ≤
        (1 - G.γ) ^ 2 * ε / 6 ∧
      l1NormVec (softmax (tabMGONPGNu G τ η t_in t_out s) - mgOptPolicyH G τ s) ≤
        (1 - G.γ) ^ 2 * ε / 6 := fun s ↦ by
    set Q := (tabMGONPGIter G τ η t_in t_out).Q s
    set zS := entrRegMatrixSaddle Q τ
    obtain ⟨hgS, hhS, hs⟩ := entrRegMatrixSaddle_spec Q hτ0.le
    obtain ⟨hM_nn, hQb, hQa⟩ := halfWidth_mulVec_le Q (hQ_all s).1
    have hM_eq : (1 / (1 - G.γ) + τ / 2 - -(τ / 2)) / 2 = 1 / (2 * (1 - G.γ)) + τ / 2 := by
      field_simp [h1γ.ne']; ring
    rw [hM_eq] at hM_nn hQb hQa
    have hcen := (lemma_distribution_con_cen_bound Q hτ0 hη0 hM_nn hstep1 hstep2 hQb hQa 0 0
      hgS hhS hs t_in).2.1
    have hkl0 : pairKL zS (onpgPolicy (onpgIter Q η τ 0 0 0)) ≤ 2 * Real.log n :=
      (pairKL_le_log_card_zero_init hgS hhS).trans_eq (by dsimp only [n]; ring)
    have hkl0_nn : 0 ≤ pairKL zS (onpgPolicy (onpgIter Q η τ 0 0 0)) :=
      pairKL_nonneg hgS hhS (isProbDist_softmax _) (isProbDist_softmax _)
        (fun a ha ↦ absurd ha (softmax_pos _ a).ne') (fun b hb ↦ absurd hb (softmax_pos _ b).ne')
    have hpow : (1 - η * τ) ^ t_in ≤ (1 - η * τ / 2) ^ (t_in - 1) := by
      have hητ' : η * τ ≤ 1 / 2 := by nlinarith only [hstep1, hM_nn, hη0]
      rw [← ht_in_eq, pow_succ]
      have h1 : (1 - η * τ) ^ (t_in - 1) * (1 - η * τ) ≤ (1 - η * τ) ^ (t_in - 1) := by
        nlinarith only [hητ_pos, pow_nonneg (show 0 ≤ 1 - η * τ by linarith only [hητ']) (t_in - 1)]
      exact h1.trans (pow_le_pow_left₀ (by linarith only [hητ']) (by linarith only [hητ_pos]) _)
    have h2kl : 2 * pairKL zS (onpgPolicy (onpgIter Q η τ 0 0 t_in)) ≤
        ((1 - G.γ) ^ 2 * ε / 12) ^ 2 := by
      have hkl := hcen.trans (mul_le_mul hpow hkl0 hkl0_nn
        (pow_nonneg (by linarith only [hητ_le]) _))
      linarith only [hkl, hdec_kl]
    obtain ⟨hi1, hi2⟩ := l1_pair_le_of_pairKL (by positivity) hgS hhS (isProbDist_softmax _)
      (isProbDist_softmax _) (softmax_pos _) (softmax_pos _) h2kl
    have hsm := lemma_smooth_wrtQ_l1 Q (mgOptQ G τ s) hτ0
    have hsm_le : (2 / τ) * ‖Q - mgOptQ G τ s‖ ≤ (1 - G.γ) ^ 2 * ε / 12 :=
      (mul_le_mul_of_nonneg_left (hQ_err s) (by positivity)).trans_eq
        (by dsimp only [ε_Q]; field_simp [hτ0.ne']; ring)
    have hs1 : l1NormVec (zS.1 - mgOptPolicyG G τ s) ≤ (1 - G.γ) ^ 2 * ε / 12 := by
      rw [mgOptPolicyG_def]
      linarith only [hsm, hsm_le,
        l1NormVec_nonneg (zS.2 - (entrRegMatrixSaddle (mgOptQ G τ s) τ).2)]
    have hs2 : l1NormVec (zS.2 - mgOptPolicyH G τ s) ≤ (1 - G.γ) ^ 2 * ε / 12 := by
      rw [mgOptPolicyH_def]
      linarith only [hsm, hsm_le,
        l1NormVec_nonneg (zS.1 - (entrRegMatrixSaddle (mgOptQ G τ s) τ).1)]
    rw [tabMGONPGTheta_apply, tabMGONPGNu_apply]
    exact ⟨(l1_tri_le_twice hi1 hs1).trans_eq (by ring),
      (l1_tri_le_twice hi2 hs2).trans_eq (by ring)⟩
  obtain ⟨hb1, hb2⟩ := unreg_eps_budget_le h1γ hlog_pos (min_le_right _ _)
  exact isParamEpsNashMG_zero_of_l1_close G hτ0.le (by positivity) (by positivity) _ _
    (fun s ↦ (hl1_both s).1) (fun s ↦ (hl1_both s).2) hb1 hb2

end TabularMGConvergence

end Papers.arxiv_2210_12812
