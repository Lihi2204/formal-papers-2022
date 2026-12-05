module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2201_04526.FormalComposition
import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Papers.arxiv_2201_04526.FormalExtractionTaylor

/-!
# Truncated Polynomial Formal-Composition Remainder Estimate

Provides triangular sum reindexing (`reidx_triangular_sum`) and the `O(‖h‖^(m+1))` formal
composition truncation bound (`trunc_poly_compose_err`) used by `FormalExtraction`.
-/

public section

open Asymptotics Metric Set
open scoped BigOperators

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_add_distrib)

section FormalExtractionAux

/-- Triangular finite-sum reindexing
`∑ k < N, ∑ j < N - k, g k j = ∑ r < N, ∑ k ≤ r, g k (r - k)`. -/
theorem reidx_triangular_sum {E : Type*} [AddCommMonoid E] (N_lim : ℕ) (g : ℕ → ℕ → E) :
    (∑ k ∈ range N_lim, ∑ j ∈ range (N_lim - k), g k j) =
      ∑ r ∈ range N_lim, ∑ k ∈ range (r + 1), g k (r - k) := by
  induction N_lim with
  | zero => simp
  | succ K ihK =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.range_one, Finset.sum_singleton,
      Finset.sum_range_succ, ← ihK]
    have hstep k (hk : k ∈ range K) : (∑ j ∈ range (K + 1 - k), g k j) =
        (∑ j ∈ range (K - k), g k j) + g k (K - k) := by
      have hk' : k < K := Finset.mem_range.mp hk
      rw [show K + 1 - k = K - k + 1 by omega, Finset.sum_range_succ]
    rw [sum_congr rfl hstep, sum_add_distrib, add_assoc]
    congr 1
    rw [Finset.sum_range_succ (fun k ↦ g k (K - k)) K, Nat.sub_self]

/-- Truncating `∑_{k ≤ m} h^k • F_ser k (x, ∑_{j ≤ m} h^j • c j x)` to degree `m` agrees with
`∑_{r ≤ m} h^r • formalComposeCoeff F_ser c r x` up to `K_T * ‖h‖^(m + 1)`. -/
theorem trunc_poly_compose_err {N : ℕ} {U : Set ℂ} {U_y : Set (Fin N → ℂ)}
    (hUy : IsOpen U_y) {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF_ser : ∀ k, DifferentiableOn ℂ (F_ser k) (U ×ˢ U_y))
    {x : ℂ} (hx : x ∈ U) (c : ℕ → ℂ → Fin N → ℂ) (hc0 : c 0 x ∈ U_y)
    {y₀ : Fin N → ℂ} {δ_y : ℝ} (hδ_y : 0 < δ_y) (hball_y : Metric.ball y₀ δ_y ⊆ U_y)
    (m : ℕ) {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ 1)
    (hP_ball_r₁ : ∀ h ∈ Metric.ball (0 : ℂ) r₁,
      (∑ j ∈ range (m + 1), h ^ j • c j x) ∈ Metric.ball y₀ (δ_y / 4)) :
    ∃ K_T > 0, ∀ h ∈ Metric.ball (0 : ℂ) (r₁ / 2),
      ‖(∑ k ∈ range (m + 1),
          h ^ k • F_ser k (x, ∑ j ∈ range (m + 1), h ^ j • c j x)) -
        ∑ r ∈ range (m + 1), h ^ r • formalComposeCoeff F_ser c r x‖ ≤ K_T * ‖h‖ ^ (m + 1) := by
  let P (h : ℂ) := ∑ j ∈ range (m + 1), h ^ j • c j x
  have hP_diff : Differentiable ℂ P := Differentiable.fun_sum fun j _ ↦
    (differentiable_pow j).smul_const (c j x)
  have hT_k k : HasUniformGevrey1On (ball 0 (r₁ / 2)) (fun h ↦ F_ser k (x, P h))
      (fun j ↦ (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun u ↦ F_ser k (x, P u)) 0) :=
    hasUniformGevrey1On_analytic_taylor hr₁ ((hF_ser k).comp
      ((differentiableOn_const x).prodMk hP_diff.differentiableOn) fun h hh ↦
      ⟨hx, hball_y (ball_subset_ball (by linarith) (hP_ball_r₁ h hh))⟩)
  let a_c (k j : ℕ) := (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun u ↦ F_ser k (x, P u)) 0
  have hterm k : ∃ C_k > 0, ∀ h ∈ ball (0 : ℂ) (r₁ / 2),
      ‖h ^ k • (F_ser k (x, P h) - ∑ j ∈ range (m + 1 - k), h ^ j • a_c k j)‖ ≤
        C_k * ‖h‖ ^ (m + 1) := by
    obtain ⟨Ck, hCk, Mk, _, hbk⟩ := hasUniformGevrey1On_iff.mp (hT_k k)
    refine ⟨Ck * Mk ^ (m + 1 - k) * ((m + 1 - k).factorial : ℝ) + 1, by positivity,
      fun h hh ↦ ?_⟩
    rw [norm_smul, norm_pow]
    rcases le_or_gt k (m + 1) with hk | hk
    · have h1 := mul_le_mul_of_nonneg_left (hbk (m + 1 - k) h hh)
        (by positivity : 0 ≤ ‖h‖ ^ k)
      refine h1.trans ?_
      rw [mul_left_comm (‖h‖ ^ k), ← pow_add, Nat.add_sub_cancel' hk]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hk0 : m + 1 - k = 0 := Nat.sub_eq_zero_of_le hk.le
      rw [hk0, Finset.range_zero, Finset.sum_empty, sub_zero]
      have hh1 : ‖h‖ ≤ 1 := (mem_ball_zero_iff.mp hh).le.trans (by linarith)
      have hbk0 : ‖F_ser k (x, P h)‖ ≤ Ck := by
        have := hbk 0 h hh
        rwa [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, mul_one, mul_one, pow_zero, mul_one] at this
      calc ‖h‖ ^ k * ‖F_ser k (x, P h)‖
          ≤ ‖h‖ ^ k * Ck := mul_le_mul_of_nonneg_left hbk0 (by positivity)
        _ ≤ ‖h‖ ^ (m + 1) * Ck := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (norm_nonneg h) hh1 hk.le) hCk.le
        _ ≤ (Ck * Mk ^ 0 * ((0 : ℕ).factorial : ℝ) + 1) * ‖h‖ ^ (m + 1) := by
            rw [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_one, mul_comm]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  choose C_fun hC_pos hC_bd using hterm
  have hcomp_eq (h : ℂ) : (∑ k ∈ range (m + 1), ∑ j ∈ range (m + 1 - k),
        h ^ (k + j) • a_c k j) =
      ∑ r ∈ range (m + 1), h ^ r • formalComposeCoeff F_ser c r x := by
    rw [reidx_triangular_sum (m + 1) (fun k j ↦ h ^ (k + j) • a_c k j)]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [formalComposeCoeff_def, Finset.smul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel' hk']; dsimp [a_c, P]; congr 2
    exact iteratedDeriv_comp_trunc_eq hUy ((hF_ser k).comp
      ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hy ↦ ⟨hx, hy⟩)
      hc0 (by omega)
  refine ⟨∑ k ∈ range (m + 1), C_fun k,
    Finset.sum_pos (fun k _ ↦ hC_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩,
    fun h hh ↦ ?_⟩
  rw [← hcomp_eq h]
  have heq : (∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h)) -
        ∑ k ∈ range (m + 1), ∑ j ∈ range (m + 1 - k), h ^ (k + j) • a_c k j =
      ∑ k ∈ range (m + 1),
        h ^ k • (F_ser k (x, P h) - ∑ j ∈ range (m + 1 - k), h ^ j • a_c k j) := by
    rw [← Finset.sum_sub_distrib]; refine sum_congr rfl fun k _ ↦ ?_
    rw [smul_sub, Finset.smul_sum]; congr 1; exact sum_congr rfl fun j _ ↦ by
      change h ^ (k + j) • a_c k j = h ^ k • (h ^ j • a_c k j)
      rw [pow_add, mul_smul]
  rw [heq]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hC_bd k h hh).trans_eq
    (Finset.sum_mul _ _ _).symm)

end FormalExtractionAux

end Papers.arxiv_2201_04526
