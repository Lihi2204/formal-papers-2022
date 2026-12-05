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

public import Papers.arxiv_2211_14292.ErrorBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Uncompressed Momentum and Error-Accumulator Bounds (Lemmas 4–5)

Formalization of intermediate uncompressed momentum and error-accumulator bounds (Lemmas 4–5,
Appendix `\ref{app:lemmas}`) from Xiaoyun Li and Ping Li (*Analysis of Error Feedback in
Federated Non-Convex Optimization with Biased Compression*, `arXiv:2211.14292v1`):

- **Lemma 4**:
  - Uniform norm bound `uncompressedMom_norm_le` and summed second-moment bound
    `sum_uncompressedMom_norm_sq_le` for the uncompressed momentum sequence $m'_t$.
- **Lemma 5**:
  - Uniform error-accumulator norm bound `errorSeq_norm_sq_le`, geometric-decay expectation bound
    `avgErr_norm_sq_le`, and summed expectation bound `sum_avgErr_norm_sq_le` (instantiated for
    both Fed-EF-SGD and Fed-EF-AMS).

## Main declarations

- **Lemma 4**: `uncompressedMom_norm_le`, `memLp_uncompressedMom`,
  `sum_uncompressedMom_norm_sq_le`.
- **Lemma 5**: `errorSeq_norm_sq_le`, `avgErr_norm_sq_le`, `sum_avgErr_norm_sq_le_avgDelta`,
  `sum_avgErr_norm_sq_le`, `fedEfSgd_err_norm_sq_le`, `fedEfSgd_avgErr_norm_sq_le`,
  `fedEfSgd_sum_avgErr_norm_sq_le`, `fedEfAms_err_norm_sq_le`, `fedEfAms_sum_avgErr_norm_sq_le`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{lemma:m_t,m_t'}`: `uncompressedMom_norm_le`, `sum_uncompressedMom_norm_sq_le`.
- `\label{lemma:bound e_t}`: `errorSeq_norm_sq_le`, `avgErr_norm_sq_le`, `sum_avgErr_norm_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Shared recurrence, norm, and integrability helpers -/

section MomentumHelpers

lemma integrable_norm_sq_of_memLp'' {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have h1 : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ≥0∞).toReal) P :=
    memLp_one_iff_integrable.mp (hf.norm_rpow two_ne_zero (by norm_num))
  simpa using h1

lemma memLp_finsetSum'' {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

lemma norm_add_smul_sq_le'' {E : Type*} [NormedAddCommGroup E]
    (u v : E) {γ : ℝ} (hγ : 0 < γ) :
    ‖u + v‖ ^ 2 ≤ (1 + γ) * ‖u‖ ^ 2 + (1 + γ⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyoung : 2 * ‖u‖ * ‖v‖ ≤ γ * ‖u‖ ^ 2 + γ⁻¹ * ‖v‖ ^ 2 := by
    have h0 : 0 ≤ (γ * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hmul : γ⁻¹ * (γ * ‖u‖ - ‖v‖) ^ 2 =
        γ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + γ⁻¹ * ‖v‖ ^ 2 := by
      field_simp [hγ.ne']
      ring
    linarith [mul_nonneg (inv_nonneg.mpr hγ.le) h0]
  linarith

lemma norm_convex_comb_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (u v : E) :
    ‖β • u + (1 - β) • v‖ ^ 2 ≤ β * ‖u‖ ^ 2 + (1 - β) * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ β * (1 - β) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hβ1)) (sq_nonneg _)
  have hid :
      β * ‖u‖ ^ 2 + (1 - β) * ‖v‖ ^ 2 - ‖β • u + (1 - β) • v‖ ^ 2 =
        β * (1 - β) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (sub_nonneg.mpr hβ1),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  linarith

lemma sum_convex_recurrence_le {a b : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (ha0 : a 0 = 0) (ha_nonneg : ∀ t, 0 ≤ a t) (T : ℕ)
    (hstep : ∀ t < T, a (t + 1) ≤ β * a t + (1 - β) * b t) :
    ∑ t ∈ Finset.range T, a (t + 1) ≤ ∑ t ∈ Finset.range T, b t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsum : ∑ t ∈ Finset.range T, a (t + 1) ≤
      β * (∑ t ∈ Finset.range T, a t) + (1 - β) * (∑ t ∈ Finset.range T, b t) := by
    calc ∑ t ∈ Finset.range T, a (t + 1)
        ≤ ∑ t ∈ Finset.range T, (β * a t + (1 - β) * b t) :=
            Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = β * (∑ t ∈ Finset.range T, a t) + (1 - β) * (∑ t ∈ Finset.range T, b t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift : ∑ t ∈ Finset.range T, a t + a T = ∑ t ∈ Finset.range T, a (t + 1) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ', ha0, add_zero]
  have hbaT : 0 ≤ β * a T := mul_nonneg hβ0 (ha_nonneg T)
  have hβsum : β * ∑ t ∈ Finset.range T, a t =
      β * ∑ t ∈ Finset.range T, a (t + 1) - β * a T := by
    rw [← hshift]
    ring
  have hsub : (1 - β) * ∑ t ∈ Finset.range T, a (t + 1) =
      ∑ t ∈ Finset.range T, a (t + 1) - β * ∑ t ∈ Finset.range T, a (t + 1) := by ring
  have hsub2 : (1 - β) * ∑ t ∈ Finset.range T, b t =
      ∑ t ∈ Finset.range T, b t - β * ∑ t ∈ Finset.range T, b t := by ring
  have hmul : (1 - β) * ∑ t ∈ Finset.range T, a (t + 1) ≤
      (1 - β) * ∑ t ∈ Finset.range T, b t := by
    linarith
  exact le_of_mul_le_mul_left hmul h1β

lemma rec_geom_sum_le {u d : ℕ → ℝ} {α c : ℝ}
    (hα : 0 ≤ α) (_hc : 0 ≤ c) (hu0 : u 0 = 0) (T : ℕ)
    (hstep : ∀ τ < T, u (τ + 1) ≤ α * u τ + c * d τ) {t : ℕ} (ht : t < T) :
    u (t + 1) ≤ c * ∑ τ ∈ Finset.range (t + 1), α ^ (t - τ) * d τ := by
  induction t with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_self, pow_zero, one_mul]
    have h1 : u 1 ≤ α * u 0 + c * d 0 := by simpa using hstep 0 ht
    calc u 1 ≤ α * 0 + c * d 0 := by rw [← hu0]; exact h1
      _ = c * d 0 := by ring
  | succ t ih =>
    have hprev := ih (Nat.lt_of_succ_lt ht)
    have h1 := hstep (t + 1) ht
    have hmul : α * u (t + 1) ≤ α * (c * ∑ τ ∈ Finset.range (t + 1), α ^ (t - τ) * d τ) :=
      mul_le_mul_of_nonneg_left hprev hα
    have hsum :
        α * (c * ∑ τ ∈ Finset.range (t + 1), α ^ (t - τ) * d τ) + c * d (t + 1) =
        c * ∑ τ ∈ Finset.range (t + 2), α ^ (t + 1 - τ) * d τ := by
      rw [Finset.sum_range_succ (fun τ ↦ α ^ (t + 1 - τ) * d τ) (t + 1), Nat.sub_self,
        pow_zero, one_mul, mul_add, ← mul_assoc, mul_comm α c, mul_assoc, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτt : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
      rw [Nat.sub_add_comm hτt, pow_succ', mul_assoc]
    linarith

lemma geom_sum_reflect_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (m : ℕ) :
    (∑ τ ∈ Finset.range m, α ^ (m - 1 - τ)) ≤ (1 - α)⁻¹ := by
  rcases m with _ | t
  · simp [hα1.le]
  · simp only [Nat.add_sub_cancel]
    have href : (∑ τ ∈ Finset.range (t + 1), α ^ (t - τ)) = ∑ k ∈ Finset.range (t + 1), α ^ k := by
      simpa using Finset.sum_range_reflect (fun k ↦ α ^ k) (t + 1)
    rw [href, geom_sum_eq hα1.ne (t + 1)]
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hnum : 1 - α ^ (t + 1) ≤ 1 := by linarith [pow_nonneg hα0 (t + 1)]
    rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div, div_le_div_iff_of_pos_right h1α]
    exact hnum

lemma localDelta_norm_le {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t K : ℕ) (η_l G : ℝ) (hη_l : 0 ≤ η_l)
    (hgrad : ∀ i : Fin n, ∀ k < K, ∀ ω : Ω, ‖localGrad θ_t g t η_l i k ω‖ ≤ G)
    (i : Fin n) (ω : Ω) :
    ‖localDelta θ_t g t η_l K i ω‖ ≤ η_l * (K : ℝ) * G := by
  rw [localDelta_def, norm_smul, Real.norm_of_nonneg hη_l]
  have hsum : ‖∑ k ∈ Finset.range K, localGrad θ_t g t η_l i k ω‖ ≤ (K : ℝ) * G := by
    calc ‖∑ k ∈ Finset.range K, localGrad θ_t g t η_l i k ω‖
        ≤ ∑ k ∈ Finset.range K, ‖localGrad θ_t g t η_l i k ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range K, G :=
          Finset.sum_le_sum fun k hk ↦ hgrad i k (Finset.mem_range.mp hk) ω
      _ = (K : ℝ) * G := by simp
  calc η_l * ‖∑ k ∈ Finset.range K, localGrad θ_t g t η_l i k ω‖
      ≤ η_l * ((K : ℝ) * G) := mul_le_mul_of_nonneg_left hsum hη_l
    _ = η_l * (K : ℝ) * G := by ring

lemma avgDelta_norm_le {n d : ℕ} {Ω : Type*}
    (θ_t : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t K : ℕ) (η_l G : ℝ) (hη_l : 0 ≤ η_l) (hG : 0 ≤ G)
    (hgrad : ∀ i : Fin n, ∀ k < K, ∀ ω : Ω, ‖localGrad θ_t g t η_l i k ω‖ ≤ G)
    (ω : Ω) :
    ‖avgDelta θ_t g t η_l K ω‖ ≤ η_l * (K : ℝ) * G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [avgDelta_def, CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, smul_zero, norm_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [avgDelta_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum : ‖∑ i : Fin n, localDelta θ_t g t η_l K i ω‖ ≤
        (n : ℝ) * (η_l * (K : ℝ) * G) := by
      calc ‖∑ i : Fin n, localDelta θ_t g t η_l K i ω‖
          ≤ ∑ i : Fin n, ‖localDelta θ_t g t η_l K i ω‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, η_l * (K : ℝ) * G :=
            Finset.sum_le_sum fun i _ ↦ localDelta_norm_le θ_t g t K η_l G hη_l hgrad i ω
        _ = (n : ℝ) * (η_l * (K : ℝ) * G) := by simp
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, localDelta θ_t g t η_l K i ω‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (η_l * (K : ℝ) * G)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = η_l * (K : ℝ) * G := by field_simp [hn_pos.ne']

lemma err_step_sq_le {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (e d e_next : E)
    (hcomp : ‖e_next‖ ^ 2 ≤ q ^ 2 * ‖d + e‖ ^ 2) :
    ‖e_next‖ ^ 2 ≤ ((1 + q ^ 2) / 2) * ‖e‖ ^ 2 + (2 * q ^ 2 / (1 - q ^ 2)) * ‖d‖ ^ 2 := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hcomp
    have h0 : ‖e_next‖ ^ 2 = 0 := le_antisymm hcomp (sq_nonneg _)
    rw [h0]
    positivity
  · have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
    have h1q2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
    have hy := norm_add_smul_sq_le'' e d (γ := (1 - q ^ 2) / (2 * q ^ 2)) (by positivity)
    rw [add_comm d e] at hcomp
    have hmul := mul_le_mul_of_nonneg_left hcomp hq2_pos.le
    have hc1 : q ^ 2 * (1 + (1 - q ^ 2) / (2 * q ^ 2)) = (1 + q ^ 2) / 2 := by
      field_simp [hq2_pos.ne']
      ring
    have hc2 : q ^ 2 * (1 + ((1 - q ^ 2) / (2 * q ^ 2))⁻¹) ≤ 2 * q ^ 2 / (1 - q ^ 2) := by
      have hid : q ^ 2 * (1 + ((1 - q ^ 2) / (2 * q ^ 2))⁻¹) =
          q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) := by
        field_simp [hq2_pos.ne', h1q2_pos.ne']
        ring
      rw [hid, div_le_div_iff_of_pos_right h1q2_pos]
      nlinarith
    have hd_nonneg : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
    nlinarith

end MomentumHelpers

/-! ### Lemma 4: Uncompressed first-moment bounds -/

section Lemma4UncompressedMom

/-- **Lemma 4, Part 1**: uniform norm bound $\|m'_t(\omega)\| \le
\eta_l K G$ under bounded stochastic gradients. -/
theorem uncompressedMom_norm_le {n d : ℕ} {Ω : Type*}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l G β₁ : ℝ}
    (hgrad : HasBoundedGradients g θ T K η_l G)
    (hη_l : 0 ≤ η_l) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    {t : ℕ} (ht : t ≤ T) (ω : Ω) :
    ‖uncompressedMom θ g K η_l β₁ t ω‖ ≤ η_l * (K : ℝ) * G := by
  have hG := hgrad.1
  induction t with
  | zero =>
    simp only [uncompressedMom_zero, norm_zero]
    positivity
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hprev := ih (Nat.le_of_succ_le ht)
    have havg : ‖avgDelta (θ t) g t η_l K ω‖ ≤ η_l * (K : ℝ) * G :=
      avgDelta_norm_le (θ t) g t K η_l G hη_l hG (hgrad.2 t ht_lt) ω
    rw [uncompressedMom_succ]
    calc ‖β₁ • uncompressedMom θ g K η_l β₁ t ω + (1 - β₁) • avgDelta (θ t) g t η_l K ω‖
        ≤ ‖β₁ • uncompressedMom θ g K η_l β₁ t ω‖ +
            ‖(1 - β₁) • avgDelta (θ t) g t η_l K ω‖ := norm_add_le _ _
      _ = β₁ * ‖uncompressedMom θ g K η_l β₁ t ω‖ +
            (1 - β₁) * ‖avgDelta (θ t) g t η_l K ω‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁0,
            Real.norm_of_nonneg (sub_nonneg.mpr hβ₁1)]
      _ ≤ β₁ * (η_l * (K : ℝ) * G) + (1 - β₁) * (η_l * (K : ℝ) * G) := by
          nlinarith
      _ = η_l * (K : ℝ) * G := by ring

/-- Square-integrability of `uncompressedMom θ g K η_l β₁ t` for $t \le T$. -/
lemma memLp_uncompressedMom {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g β₁ : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    {t : ℕ} (ht : t ≤ T) :
    MemLp (uncompressedMom θ g K η_l β₁ t) 2 P := by
  induction t with
  | zero =>
    change MemLp (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) 2 P
    exact memLp_const 0
  | succ t ih =>
    have hfun : uncompressedMom θ g K η_l β₁ (t + 1) = fun ω ↦
        β₁ • uncompressedMom θ g K η_l β₁ t ω + (1 - β₁) • avgDelta (θ t) g t η_l K ω := rfl
    rw [hfun]
    exact ((ih (Nat.le_of_succ_le ht)).const_smul β₁).add
      ((memLp_avgDelta hvar (Nat.lt_of_succ_le ht)).const_smul (1 - β₁))

/-- **Lemma 4, Part 2**: summed second-moment bound for $m'_t$. -/
theorem sum_uncompressedMom_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g β₁ : ℝ}
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖uncompressedMom θ g K η_l β₁ (t + 1) ω‖ ^ 2 ∂P ≤
      (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
        20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  let a : ℕ → ℝ := fun t ↦ ∫ ω, ‖uncompressedMom θ g K η_l β₁ t ω‖ ^ 2 ∂P
  let b : ℕ → ℝ := fun t ↦ ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P
  have ha0 : a 0 = 0 := by simp [a]
  have ha_nonneg : ∀ t, 0 ≤ a t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ t < T, a (t + 1) ≤ β₁ * a t + (1 - β₁) * b t := by
    intro t ht
    have hm_int : Integrable (fun ω ↦ ‖uncompressedMom θ g K η_l β₁ t ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (memLp_uncompressedMom hvar ht.le)
    have hd_int : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (memLp_avgDelta hvar ht)
    have hsucc_int : Integrable (fun ω ↦ ‖uncompressedMom θ g K η_l β₁ (t + 1) ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (memLp_uncompressedMom hvar ht)
    have hrhs_int : Integrable (fun ω ↦
        β₁ * ‖uncompressedMom θ g K η_l β₁ t ω‖ ^ 2 +
          (1 - β₁) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
      (hm_int.const_mul β₁).add (hd_int.const_mul (1 - β₁))
    refine (integral_mono hsucc_int hrhs_int fun ω ↦ ?_).trans_eq ?_
    · exact norm_convex_comb_sq_le hβ₁0 hβ₁1.le _ _
    · rw [integral_add (hm_int.const_mul β₁) (hd_int.const_mul (1 - β₁)),
        integral_const_mul, integral_const_mul]
  have hsum_rec := sum_convex_recurrence_le hβ₁0 hβ₁1 ha0 ha_nonneg T hstep
  have hsum_delta : ∑ t ∈ Finset.range T, b t ≤
      (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
        20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    calc ∑ t ∈ Finset.range T, b t
        ≤ ∑ t ∈ Finset.range T,
            ((2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
              ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
              (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
              20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) :=
            Finset.sum_le_sum fun t ht ↦
              avgDelta_norm_sq_bound hsmooth hvar hη_l_nonneg hη_l (Finset.mem_range.mp ht)
      _ = (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
            20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  exact hsum_rec.trans hsum_delta

end Lemma4UncompressedMom

/-! ### Lemma 5: Error-accumulator norm and expectation bounds -/

section Lemma5BoundErr

/-- **Lemma 5, Part 1 (general)**: uniform pointwise norm bound
$\|e_{t,i}(\omega)\|^2 \le \frac{4 \eta_l^2 q_{\mathcal{C}}^2 K^2 G^2}{(1 - q_{\mathcal{C}}^2)^2}$
for any error-feedback accumulator sequence $e_{t+1,i} = e_{t,i} + \Delta_{t,i} -
\mathcal{C}(\Delta_{t,i} + e_{t,i})$ with $e_{0,i} = 0$. -/
theorem errorSeq_norm_sq_le {n d : ℕ} {Ω : Type*}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC : IsDeviateCompressor C q_C)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l G : ℝ}
    (hgrad : HasBoundedGradients g θ T K η_l G) (hη_l : 0 ≤ η_l)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    {t : ℕ} (ht : t ≤ T) (i : Fin n) (ω : Ω) :
    ‖e t ω i‖ ^ 2 ≤ 4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 := by
  have hG := hgrad.1
  have hq0 := hC.nonneg
  have hq1 := hC.lt_one
  have h1q2 : 0 < 1 - q_C ^ 2 := sub_pos.mpr (by nlinarith)
  let M : ℝ := 4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2
  have hM_nonneg : 0 ≤ M := by positivity
  induction t with
  | zero =>
    rw [he0 ω i, norm_zero, zero_pow two_ne_zero]
    exact hM_nonneg
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hprev : ‖e t ω i‖ ^ 2 ≤ M := ih ht_lt.le
    let Δ := localDelta (θ t) g t η_l K i ω
    have hΔ : ‖Δ‖ ≤ η_l * (K : ℝ) * G :=
      localDelta_norm_le (θ t) g t K η_l G hη_l (hgrad.2 t ht_lt) i ω
    have hΔ_sq : ‖Δ‖ ^ 2 ≤ η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔ 2
    have hcomp : ‖e (t + 1) ω i‖ ^ 2 ≤ q_C ^ 2 * ‖Δ + e t ω i‖ ^ 2 := by
      rw [he_succ t ht_lt ω i, add_comm (e t ω i) Δ, norm_sub_rev]
      exact hC.norm_sub_sq_le (Δ + e t ω i)
    have hstep : ‖e (t + 1) ω i‖ ^ 2 ≤
        ((1 + q_C ^ 2) / 2) * ‖e t ω i‖ ^ 2 + (2 * q_C ^ 2 / (1 - q_C ^ 2)) * ‖Δ‖ ^ 2 :=
      err_step_sq_le hq0 hq1 (e t ω i) Δ (e (t + 1) ω i) hcomp
    have hc1 : 0 ≤ (1 + q_C ^ 2) / 2 := by positivity
    have hc2 : 0 ≤ 2 * q_C ^ 2 / (1 - q_C ^ 2) := by positivity
    calc ‖e (t + 1) ω i‖ ^ 2
        ≤ ((1 + q_C ^ 2) / 2) * M +
            (2 * q_C ^ 2 / (1 - q_C ^ 2)) * (η_l ^ 2 * (K : ℝ) ^ 2 * G ^ 2) := by
            nlinarith
      _ = M := by
          dsimp only [M]
          field_simp [h1q2.ne']
          ring

/-- Square-integrability of an error-feedback accumulator sequence `e t ω i` for $t \le T$. -/
lemma memLp_errorSeq {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    {t : ℕ} (ht : t ≤ T) (i : Fin n) :
    MemLp (fun ω ↦ e t ω i) 2 P := by
  induction t with
  | zero =>
    have hzero : (fun ω ↦ e 0 ω i) = 0 := funext fun ω ↦ he0 ω i
    rw [hzero]
    exact MemLp.zero
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hprev := ih ht_lt.le
    have hΔ := memLp_localDelta hvar ht_lt i
    have hsum : MemLp (fun ω ↦ localDelta (θ t) g t η_l K i ω + e t ω i) 2 P := hΔ.add hprev
    have hcomp := memLp_comp_deviate_of_memLp hC_meas hC hsum
    have hfun : (fun ω ↦ e (t + 1) ω i) = fun ω ↦
        (e t ω i + localDelta (θ t) g t η_l K i ω) -
          C (localDelta (θ t) g t η_l K i ω + e t ω i) :=
      funext fun ω ↦ he_succ t ht_lt ω i
    rw [hfun]
    exact (hprev.add hΔ).sub hcomp

/-- **Lemma 5, Part 2 (geometric sum)**: expectation bound on
$\mathbb{E}[\|\bar{e}_{t+1}\|^2]$ for $t < T$. -/
theorem avgErr_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (θ t) g t η_l K i ω) (fun t i ω ↦ e t ω i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) {t : ℕ} (ht : t < T) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i‖ ^ 2 ∂P ≤
      (4 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2)) *
        ∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P +
        (16 * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hL := hsmooth.1
  have hq0 : 0 ≤ q := hdisc.1.trans hqA
  let avgErr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, e s ω i
  let u : ℕ → ℝ := fun s ↦ ∫ ω, ‖avgErr s ω‖ ^ 2 ∂P
  let d_seq : ℕ → ℝ := fun s ↦ ∫ ω, ‖avgDelta (θ s) g s η_l K ω‖ ^ 2 ∂P
  have hu0 : u 0 = 0 := by simp [u, avgErr, he0]
  have hmem_err : ∀ s ≤ T, MemLp (avgErr s) 2 P := fun s hs ↦
    (memLp_finsetSum'' Finset.univ fun i _ ↦
      memLp_errorSeq hC_meas hC hvar e he0 he_succ hs i).const_smul (n : ℝ)⁻¹
  have hstep : ∀ τ < T,
      u (τ + 1) ≤ ((1 + q ^ 2) / 2) * u τ + (2 * q ^ 2 / (1 - q ^ 2)) * d_seq τ := by
    intro τ hτ
    have heq_avg : ∀ ω, avgErr (τ + 1) ω =
        avgErr τ ω + avgDelta (θ τ) g τ η_l K ω -
          (n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ τ) g τ η_l K i ω + e τ ω i) := by
      intro ω
      simp only [avgErr, avgDelta_def, he_succ τ hτ]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
    have hcomp_int :
        ∫ ω, ‖avgErr (τ + 1) ω‖ ^ 2 ∂P ≤
          q ^ 2 * ∫ ω, ‖avgDelta (θ τ) g τ η_l K ω + avgErr τ ω‖ ^ 2 ∂P := by
      have hdisc_τ := hdisc.2.2 τ hτ
      have hrew_l : ∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ τ) g τ η_l K i ω + e τ ω i) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, (localDelta (θ τ) g τ η_l K i ω + e τ ω i) =
          -(avgErr (τ + 1) ω) := by
        intro ω
        rw [heq_avg ω]
        simp only [avgErr, avgDelta_def, Finset.sum_add_distrib, smul_add]
        abel
      have hrew_r : ∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, (localDelta (θ τ) g τ η_l K i ω + e τ ω i) =
          avgDelta (θ τ) g τ η_l K ω + avgErr τ ω := fun ω ↦ by
        simp only [avgErr, avgDelta_def, Finset.sum_add_distrib, smul_add]
      simp_rw [hrew_l, norm_neg, hrew_r] at hdisc_τ
      have hq_sq : q_A ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hdisc.1]) hqA
      have hrhs_nn : 0 ≤ ∫ ω, ‖avgDelta (θ τ) g τ η_l K ω + avgErr τ ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact hdisc_τ.trans (mul_le_mul_of_nonneg_right hq_sq hrhs_nn)
    have hu_int : Integrable (fun ω ↦ ‖avgErr τ ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (hmem_err τ hτ.le)
    have hd_int : Integrable (fun ω ↦ ‖avgDelta (θ τ) g τ η_l K ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' (memLp_avgDelta hvar hτ)
    have hsum_int : Integrable (fun ω ↦ ‖avgDelta (θ τ) g τ η_l K ω + avgErr τ ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp'' ((memLp_avgDelta hvar hτ).add (hmem_err τ hτ.le))
    rcases hq0.eq_or_lt with hq_zero | hq_pos
    · have hu_nn : 0 ≤ u τ := integral_nonneg fun _ ↦ sq_nonneg _
      have hd_nn : 0 ≤ d_seq τ := integral_nonneg fun _ ↦ sq_nonneg _
      have h1q2_nn : 0 ≤ 1 - q ^ 2 := sub_nonneg.mpr (by nlinarith)
      rw [← hq_zero] at hcomp_int
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hcomp_int
      have hc1 : 0 ≤ ((1 + q ^ 2) / 2) * u τ := by positivity
      have hc2 : 0 ≤ (2 * q ^ 2 / (1 - q ^ 2)) * d_seq τ := by positivity
      linarith
    · have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
      have h1q2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
      set γ : ℝ := (1 - q ^ 2) / (2 * q ^ 2)
      have hγ : 0 < γ := by positivity
      have hrhs_int : Integrable (fun ω ↦
          (1 + γ) * ‖avgErr τ ω‖ ^ 2 + (1 + γ⁻¹) * ‖avgDelta (θ τ) g τ η_l K ω‖ ^ 2) P :=
        (hu_int.const_mul (1 + γ)).add (hd_int.const_mul (1 + γ⁻¹))
      have hy_int : ∫ ω, ‖avgDelta (θ τ) g τ η_l K ω + avgErr τ ω‖ ^ 2 ∂P ≤
          (1 + γ) * u τ + (1 + γ⁻¹) * d_seq τ := by
        refine (integral_mono hsum_int hrhs_int fun ω ↦ ?_).trans_eq ?_
        · rw [add_comm (avgDelta (θ τ) g τ η_l K ω) (avgErr τ ω)]
          exact norm_add_smul_sq_le'' (avgErr τ ω) (avgDelta (θ τ) g τ η_l K ω) hγ
        · rw [integral_add (hu_int.const_mul (1 + γ)) (hd_int.const_mul (1 + γ⁻¹)),
            integral_const_mul, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hy_int hq2_pos.le
      have hc1 : q ^ 2 * (1 + γ) = (1 + q ^ 2) / 2 := by
        dsimp only [γ]
        field_simp [hq2_pos.ne']
        ring
      have hc2 : q ^ 2 * (1 + γ⁻¹) ≤ 2 * q ^ 2 / (1 - q ^ 2) := by
        have hid : q ^ 2 * (1 + γ⁻¹) = q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) := by
          dsimp only [γ]
          field_simp [hq2_pos.ne', h1q2_pos.ne']
          ring
        rw [hid, div_le_div_iff_of_pos_right h1q2_pos]
        nlinarith
      have hd_nn : 0 ≤ d_seq τ := integral_nonneg fun _ ↦ sq_nonneg _
      have hprod : q ^ 2 * ((1 + γ) * u τ + (1 + γ⁻¹) * d_seq τ) =
          (q ^ 2 * (1 + γ)) * u τ + (q ^ 2 * (1 + γ⁻¹)) * d_seq τ := by ring
      have hu_nn : 0 ≤ u τ := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hα0 : 0 ≤ (1 + q ^ 2) / 2 := by positivity
  have hα1 : (1 + q ^ 2) / 2 < 1 := by linarith [show q ^ 2 < 1 by nlinarith]
  have hc0 : 0 ≤ 2 * q ^ 2 / (1 - q ^ 2) := by positivity
  have hgeom := rec_geom_sum_le hα0 hc0 hu0 T hstep ht
  let A : ℝ := 2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2
  let B : ℝ := (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
    20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)
  have hsum_d :
      ∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) * d_seq τ ≤
        A * (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P) +
        (2 / (1 - q ^ 2)) * B := by
    have hpt : ∀ τ ∈ Finset.range (t + 1),
        ((1 + q ^ 2) / 2) ^ (t - τ) * d_seq τ ≤
          ((1 + q ^ 2) / 2) ^ (t - τ) *
            (A * ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P + B) := by
      intro τ hτ
      have hτT : τ < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)) ht
      have hbd0 := avgDelta_norm_sq_bound hsmooth hvar hη_l_nonneg hη_l hτT
      have hrhs_eq :
          (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
              ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P +
            (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
            20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) =
          A * ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P + B := by
        dsimp only [A, B]
        ring
      have hbd : d_seq τ ≤ A * ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P + B :=
        hbd0.trans_eq hrhs_eq
      exact mul_le_mul_of_nonneg_left hbd (pow_nonneg hα0 _)
    have hexp :
        (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          (A * ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P + B)) =
        A * (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P) +
        (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ)) * B := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ A, mul_assoc,
        ← Finset.mul_sum, ← Finset.sum_mul]
    have href : (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ)) ≤ 2 / (1 - q ^ 2) := by
      have hgr := geom_sum_reflect_le hα0 hα1 (t + 1)
      have hinv : (1 - (1 + q ^ 2) / 2)⁻¹ = 2 / (1 - q ^ 2) := by
        rw [inv_eq_one_div, div_eq_div_iff (by linarith) h1q2.ne']
        ring
      simpa [hinv] using hgr
    have hB_nn : 0 ≤ B := by positivity
    nlinarith [Finset.sum_le_sum hpt]
  have hfinal := hgeom.trans (mul_le_mul_of_nonneg_left hsum_d hc0)
  have hid1 : (2 * q ^ 2 / (1 - q ^ 2)) * A =
      4 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) := by
    dsimp only [A]
    ring
  have hid2 : (2 * q ^ 2 / (1 - q ^ 2)) * ((2 / (1 - q ^ 2)) * B) =
      (16 * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    dsimp only [B]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp [h1q2.ne']
    ring
  have hdist : (2 * q ^ 2 / (1 - q ^ 2)) *
      (A * (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
        ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P) +
      (2 / (1 - q ^ 2)) * B) =
      ((2 * q ^ 2 / (1 - q ^ 2)) * A) *
        (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P) +
      (2 * q ^ 2 / (1 - q ^ 2)) * ((2 / (1 - q ^ 2)) * B) := by ring
  have hgoal_eq :
      ((2 * q ^ 2 / (1 - q ^ 2)) * A) *
          (∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
            ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P) +
        (2 * q ^ 2 / (1 - q ^ 2)) * ((2 / (1 - q ^ 2)) * B) =
      (4 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2)) *
        ∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖clientAvgGrad gradF (θ τ ω)‖ ^ 2 ∂P +
        (16 * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    rw [hid1, hid2, ← add_assoc]
  exact (hfinal.trans_eq hdist).trans_eq hgoal_eq

/-- **Lemma 5, Part 2 (in terms of $\overline{\Delta}_t$)**: summed
expectation bound $\sum_{t=0}^{T-1} \mathbb{E}[\|\bar{e}_{t+1}\|^2] \le
\frac{4 q^2}{(1 - q^2)^2} \sum_{t=0}^{T-1} \mathbb{E}[\|\overline{\Delta}_t\|^2]$. -/
theorem sum_avgErr_norm_sq_le_avgDelta {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (θ t) g t η_l K i ω) (fun t i ω ↦ e t ω i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i‖ ^ 2 ∂P ≤
      (4 * q ^ 2 / (1 - q ^ 2) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
  have hq0 : 0 ≤ q := hdisc.1.trans hqA
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  let avgErr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, e s ω i
  let u : ℕ → ℝ := fun s ↦ ∫ ω, ‖avgErr s ω‖ ^ 2 ∂P
  let b : ℕ → ℝ := fun s ↦
    (4 * q ^ 2 / (1 - q ^ 2) ^ 2) * ∫ ω, ‖avgDelta (θ s) g s η_l K ω‖ ^ 2 ∂P
  have hu0 : u 0 = 0 := by simp [u, avgErr, he0]
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hmem_err : ∀ s ≤ T, MemLp (avgErr s) 2 P := fun s hs ↦
    (memLp_finsetSum'' Finset.univ fun i _ ↦
      memLp_errorSeq hC_meas hC hvar e he0 he_succ hs i).const_smul (n : ℝ)⁻¹
  have hstep : ∀ t < T, u (t + 1) ≤ ((1 + q ^ 2) / 2) * u t + (1 - (1 + q ^ 2) / 2) * b t := by
    intro t ht
    have heq_avg : ∀ ω, avgErr (t + 1) ω =
        avgErr t ω + avgDelta (θ t) g t η_l K ω -
          (n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ t) g t η_l K i ω + e t ω i) := by
      intro ω
      simp only [avgErr, avgDelta_def, he_succ t ht]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
    have hcomp_int :
        ∫ ω, ‖avgErr (t + 1) ω‖ ^ 2 ∂P ≤
          q ^ 2 * ∫ ω, ‖avgDelta (θ t) g t η_l K ω + avgErr t ω‖ ^ 2 ∂P := by
      have hdisc_t := hdisc.2.2 t ht
      have hrew_l : ∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ t) g t η_l K i ω + e t ω i) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, (localDelta (θ t) g t η_l K i ω + e t ω i) =
          -(avgErr (t + 1) ω) := by
        intro ω
        rw [heq_avg ω]
        simp only [avgErr, avgDelta_def, Finset.sum_add_distrib, smul_add]
        abel
      have hrew_r : ∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, (localDelta (θ t) g t η_l K i ω + e t ω i) =
          avgDelta (θ t) g t η_l K ω + avgErr t ω := fun ω ↦ by
        simp only [avgErr, avgDelta_def, Finset.sum_add_distrib, smul_add]
      simp_rw [hrew_l, norm_neg, hrew_r] at hdisc_t
      have hq_sq : q_A ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hdisc.1]) hqA
      have hrhs_nn : 0 ≤ ∫ ω, ‖avgDelta (θ t) g t η_l K ω + avgErr t ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact hdisc_t.trans (mul_le_mul_of_nonneg_right hq_sq hrhs_nn)
    have hcoeff_b : (1 - (1 + q ^ 2) / 2) * b t =
        (2 * q ^ 2 / (1 - q ^ 2)) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      dsimp only [b]
      field_simp [h1q2.ne']
      ring
    rw [hcoeff_b]
    rcases hq0.eq_or_lt with hq_zero | hq_pos
    · have hu_nn_t : 0 ≤ u t := hu_nn t
      have hd_nn : 0 ≤ ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      rw [← hq_zero] at hcomp_int
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hcomp_int
      have hc1 : 0 ≤ ((1 + q ^ 2) / 2) * u t := by positivity
      have hc2 : 0 ≤ (2 * q ^ 2 / (1 - q ^ 2)) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
        positivity
      linarith
    · have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
      set γ : ℝ := (1 - q ^ 2) / (2 * q ^ 2)
      have hγ : 0 < γ := by positivity
      have hu_int : Integrable (fun ω ↦ ‖avgErr t ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp'' (hmem_err t ht.le)
      have hd_int : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp'' (memLp_avgDelta hvar ht)
      have hsum_int : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω + avgErr t ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp'' ((memLp_avgDelta hvar ht).add (hmem_err t ht.le))
      have hrhs_int : Integrable (fun ω ↦
          (1 + γ) * ‖avgErr t ω‖ ^ 2 + (1 + γ⁻¹) * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        (hu_int.const_mul (1 + γ)).add (hd_int.const_mul (1 + γ⁻¹))
      have hy_int : ∫ ω, ‖avgDelta (θ t) g t η_l K ω + avgErr t ω‖ ^ 2 ∂P ≤
          (1 + γ) * u t + (1 + γ⁻¹) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
        refine (integral_mono hsum_int hrhs_int fun ω ↦ ?_).trans_eq ?_
        · rw [add_comm (avgDelta (θ t) g t η_l K ω) (avgErr t ω)]
          exact norm_add_smul_sq_le'' (avgErr t ω) (avgDelta (θ t) g t η_l K ω) hγ
        · rw [integral_add (hu_int.const_mul (1 + γ)) (hd_int.const_mul (1 + γ⁻¹)),
            integral_const_mul, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hy_int hq2_pos.le
      have hc1 : q ^ 2 * (1 + γ) = (1 + q ^ 2) / 2 := by
        dsimp only [γ]
        field_simp [hq2_pos.ne']
        ring
      have hc2 : q ^ 2 * (1 + γ⁻¹) ≤ 2 * q ^ 2 / (1 - q ^ 2) := by
        have hid : q ^ 2 * (1 + γ⁻¹) = q ^ 2 * (1 + q ^ 2) / (1 - q ^ 2) := by
          dsimp only [γ]
          field_simp [hq2_pos.ne', h1q2.ne']
          ring
        rw [hid, div_le_div_iff_of_pos_right h1q2]
        nlinarith
      have hd_nn : 0 ≤ ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hut_nn : 0 ≤ u t := hu_nn t
      nlinarith
  have hβ0 : 0 ≤ (1 + q ^ 2) / 2 := by positivity
  have hβ1 : (1 + q ^ 2) / 2 < 1 := by linarith [show q ^ 2 < 1 by nlinarith]
  have hsum_rec := sum_convex_recurrence_le hβ0 hβ1 hu0 hu_nn T hstep
  refine hsum_rec.trans_eq ?_
  dsimp only [b]
  rw [← Finset.mul_sum]

/-- **Lemma 5, Part 2 (summed over $T$ rounds)**: summed expectation
bound on $\sum_{t=0}^{T-1} \mathbb{E}[\|\bar{e}_{t+1}\|^2]$. -/
theorem sum_avgErr_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (e : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d))
    (he0 : ∀ ω i, e 0 ω i = 0)
    (he_succ : ∀ t < T, ∀ ω i,
      e (t + 1) ω i =
        e t ω i + localDelta (θ t) g t η_l K i ω -
          C (localDelta (θ t) g t η_l K i ω + e t ω i))
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (θ t) g t η_l K i ω) (fun t i ω ↦ e t ω i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e (t + 1) ω i‖ ^ 2 ∂P ≤
      (8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
        (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
  have hq0 : 0 ≤ q := hdisc.1.trans hqA
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hrec := sum_avgErr_norm_sq_le_avgDelta hC_meas hC hvar e he0 he_succ hdisc hqA hq1
  have hsum_d :
      ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P ≤
        (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
          (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
          20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    calc ∑ t ∈ Finset.range T, ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P
        ≤ ∑ t ∈ Finset.range T,
            ((2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
              ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
              (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
              20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) :=
            Finset.sum_le_sum fun t ht ↦
              avgDelta_norm_sq_bound hsmooth hvar hη_l_nonneg hη_l (Finset.mem_range.mp ht)
      _ = (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            (4 * (T : ℝ) * η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 +
            20 * (T : ℝ) * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  have hc_nn : 0 ≤ 4 * q ^ 2 / (1 - q ^ 2) ^ 2 := by positivity
  refine (hrec.trans (mul_le_mul_of_nonneg_left hsum_d hc_nn)).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [h1q2.ne']
  ring

/-- Fed-EF-SGD specialization of Lemma 5 Part 1 (`errorSeq_norm_sq_le`). -/
theorem fedEfSgd_err_norm_sq_le {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l G : ℝ}
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l G)
    (hη_l : 0 ≤ η_l) {t : ℕ} (ht : t ≤ T) (i : Fin n) (ω : Ω) :
    ‖(fedEfSgdSeq θ₀ C g K η η_l t ω).err i‖ ^ 2 ≤
      4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 :=
  errorSeq_norm_sq_le hC hgrad hη_l
    (fun s ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ht i ω

/-- Fed-EF-SGD specialization of Lemma 5 Part 2 (`avgErr_norm_sq_le`). -/
theorem fedEfSgd_avgErr_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) {t : ℕ} (ht : t < T) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfSgdSeq θ₀ C g K η η_l (t + 1) ω).err i‖ ^ 2 ∂P ≤
      (4 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2)) *
        ∑ τ ∈ Finset.range (t + 1), ((1 + q ^ 2) / 2) ^ (t - τ) *
          ∫ ω, ‖clientAvgGrad gradF ((fedEfSgdSeq θ₀ C g K η η_l τ ω).theta)‖ ^ 2 ∂P +
        (16 * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
  avgErr_norm_sq_le hC_meas hC hsmooth hvar hη_l_nonneg hη_l
    (fun s ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hdisc hqA hq1 ht

/-- Fed-EF-SGD specialization of Lemma 5 Part 2 (`sum_avgErr_norm_sq_le`). -/
theorem fedEfSgd_sum_avgErr_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).theta) T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (fun ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfSgdSeq θ₀ C g K η η_l t ω).err i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) :
    ∑ t ∈ Finset.range T,
        ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (fedEfSgdSeq θ₀ C g K η η_l (t + 1) ω).err i‖ ^ 2 ∂P ≤
      (8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2) *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfSgdSeq θ₀ C g K η η_l t ω).theta)‖ ^ 2 ∂P +
        (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
  sum_avgErr_norm_sq_le hC_meas hC hsmooth hvar hη_l_nonneg hη_l
    (fun s ω' ↦ (fedEfSgdSeq θ₀ C g K η η_l s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hdisc hqA hq1

/-- Fed-EF-AMS specialization of Lemma 5 Part 1 (`errorSeq_norm_sq_le`). -/
theorem fedEfAms_err_norm_sq_le {n d : ℕ} {Ω : Type*}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C : ℝ}
    (hC : IsDeviateCompressor C q_C)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε G : ℝ}
    (hgrad : HasBoundedGradients g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l G)
    (hη_l : 0 ≤ η_l) {t : ℕ} (ht : t ≤ T) (i : Fin n) (ω : Ω) :
    ‖(fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i‖ ^ 2 ≤
      4 * η_l ^ 2 * q_C ^ 2 * (K : ℝ) ^ 2 * G ^ 2 / (1 - q_C ^ 2) ^ 2 :=
  errorSeq_norm_sq_le hC hgrad hη_l
    (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ht i ω

/-- Fed-EF-AMS specialization of Lemma 5 Part 2 (`sum_avgErr_norm_sq_le`). -/
theorem fedEfAms_sum_avgErr_norm_sq_le {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} {η η_l β₁ β₂ ε σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g
      (fun t ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta) T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω').theta) g t η_l K i ω)
      (fun t i ω ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).err i) T q_A)
    (hqA : q_A ≤ q) (hq1 : q < 1) :
    ∑ t ∈ Finset.range T,
        ∫ ω, ‖(n : ℝ)⁻¹ •
          ∑ i : Fin n, (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε (t + 1) ω).err i‖ ^ 2 ∂P ≤
      (8 * q ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (60 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 + 1) /
        (1 - q ^ 2) ^ 2) *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF ((fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε t ω).theta)‖ ^ 2 ∂P +
        (16 * (T : ℝ) * η_l ^ 2 * q ^ 2 * (K : ℝ) / ((1 - q ^ 2) ^ 2 * (n : ℝ))) * σ ^ 2 +
        (80 * (T : ℝ) * η_l ^ 4 * q ^ 2 * (K : ℝ) ^ 3 * L ^ 2 / (1 - q ^ 2) ^ 2) *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) :=
  sum_avgErr_norm_sq_le hC_meas hC hsmooth hvar hη_l_nonneg hη_l
    (fun s ω' ↦ (fedEfAmsSeq θ₀ C g K η η_l β₁ β₂ ε s ω').err)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hdisc hqA hq1

end Lemma5BoundErr

end Papers.arxiv_2211_14292
