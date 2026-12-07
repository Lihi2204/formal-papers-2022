module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to a
   generalized self-dual Chern-Simons equation on finite graphs", arXiv:2202.02525v3,
   https://arxiv.org/abs/2202.02525v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02525.GraphSobolev
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Monotone Iterative Scheme and Critical Threshold $\hat{\lambda}$

This module formalizes the nonlinearity bounds, necessary condition on $\lambda$, monotone
supersolution-subsolution iteration, strict negativity of solutions, and critical threshold
$\hat{\lambda}$ in Section 3 of Yuanyang Hu (`arXiv:2202.02525v3`):

- **Nonlinearity $F(y) = e^y (e^y - 1)^5$**: `csNonlinearity`, global minimum
  $-5^5 / 6^6$ (`csNonlinearity_ge_neg_const`, `csNonlinearity_min_attained`), and
  derivative lower bound $F'(y) \ge -1$ (`csNonlinearity_deriv_ge_neg_one`).
- **Necessary condition (`main.tex:170-173`)**: `necessary_lambda_ge_criticalLowerBound`,
  proving $\lambda \ge \frac{6^6}{5^5}\frac{4\pi N}{\mathrm{Vol}(V)}$ whenever a solution exists.
- **Monotone scheme `\eqref{9}` & Lemma 3.1 (`\label{2}`)**: `monotoneSeq`,
  `monotoneSeq_antitone`, `subsolution_le_monotoneSeq`, and
  `exists_reducedSolution_of_subsolution`.
- **Lemma 3.2 (`main.tex:231-242`)**: `exists_reducedSolution_of_large_lambda` for sufficiently
  large $\lambda > 0$.
- **Lemma 3.3 (`\label{3}`)**: `solution_lt_zero`, proving $u < 0$ on $V$ for every solution
  of `\eqref{E1}` when $\lambda > 0$ and $N \ge 1$.
- **Lemma 3.4 (`\label{3.4}`)**: `criticalLambda` and `exists_critical_lambda`, proving the
  existence of $\hat{\lambda} \ge \frac{4\pi N}{\mathrm{Vol}(V)}\frac{6^6}{5^5}$ such that
  `\eqref{E1}` admits a solution for $\lambda \ge \hat{\lambda}$ and no solution for
  $0 < \lambda < \hat{\lambda}$, together with the minimal solution $U$ at $\hat{\lambda}$.

## Main declarations

- `csNonlinearity`, `csNonlinearity_ge_neg_const`, `necessary_lambda_ge_criticalLowerBound`
- `monotoneSeq`, `monotoneSeq_antitone`, `subsolution_le_monotoneSeq`,
  `exists_reducedSolution_of_subsolution`, `exists_reducedSolution_of_large_lambda`
- `solution_lt_zero`, `criticalLambda`, `exists_critical_lambda`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02525v3`):
- Section 3, $F(y) \ge -5^5/6^6$ & necessary condition (`main.tex:170-173`):
  `csNonlinearity`, `csNonlinearity_ge_neg_const`, `necessary_lambda_ge_criticalLowerBound`
- Section 3, `\eqref{9}` & Lemma 3.1 (`\label{2}`):
  `monotoneSeq`, `monotoneSeq_antitone`, `subsolution_le_monotoneSeq`,
  `exists_reducedSolution_of_subsolution`
- Section 3, Lemma 3.2 (`main.tex:231-242`), Lemma 3.3 (`\label{3}`), Lemma 3.4 (`\label{3.4}`):
  `exists_reducedSolution_of_large_lambda`, `solution_lt_zero`, `criticalLambda`,
  `exists_critical_lambda`
-/

@[expose] public section

open Finset Filter Topology

namespace Papers.arxiv_2202_02525

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Nonlinearity $F(y) = e^y (e^y - 1)^5$ and Necessary Condition -/

section Nonlinearity

/-- The Chern–Simons nonlinearity $F(y) = e^y (e^y - 1)^5$. -/
noncomputable def csNonlinearity (y : ℝ) : ℝ :=
  Real.exp y * (Real.exp y - 1) ^ 5

/-- Definitional equality for `csNonlinearity`. -/
theorem csNonlinearity_def (y : ℝ) :
    csNonlinearity y = Real.exp y * (Real.exp y - 1) ^ 5 := rfl

/-- Derivative $F'(y) = e^y (e^y - 1)^4 (6 e^y - 1)$. -/
theorem hasDerivAt_csNonlinearity (y : ℝ) :
    HasDerivAt csNonlinearity
      (Real.exp y * (Real.exp y - 1) ^ 4 * (6 * Real.exp y - 1)) y := by
  have hexp : HasDerivAt (fun z ↦ Real.exp z) (Real.exp y) y := Real.hasDerivAt_exp y
  have hsub : HasDerivAt (fun z ↦ Real.exp z - 1) (Real.exp y) y := hexp.sub_const 1
  exact (hexp.mul (hsub.pow 5)).congr_deriv (by norm_num; ring)

/-- Global lower bound $F(y) \ge -5^5 / 6^6$ for all $y \in \mathbb{R}$. -/
theorem csNonlinearity_ge_neg_const (y : ℝ) :
    -(5 ^ 5 / 6 ^ 6 : ℝ) ≤ csNonlinearity y := by
  rw [csNonlinearity_def]
  set t : ℝ := Real.exp y
  have hid : 6 ^ 6 * (t * (t - 1) ^ 5 + 5 ^ 5 / 6 ^ 6) =
      (6 * t - 1) ^ 2 * ((36 * t ^ 2 - 84 * t + 50) ^ 2 +
        252 * (t - 3 / 2) ^ 2 + 58) := by
    ring
  have hpos : 0 ≤ (6 * t - 1) ^ 2 * ((36 * t ^ 2 - 84 * t + 50) ^ 2 +
      252 * (t - 3 / 2) ^ 2 + 58) := by
    positivity
  linarith

/-- Sharpness of the minimum $-5^5 / 6^6$, attained at $y = -\log 6$. -/
theorem csNonlinearity_min_attained :
    csNonlinearity (-Real.log 6) = -(5 ^ 5 / 6 ^ 6 : ℝ) := by
  rw [csNonlinearity_def, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Global derivative lower bound $F'(y) \ge -1$ for all $y \in \mathbb{R}$. -/
theorem csNonlinearity_deriv_ge_neg_one (y : ℝ) :
    -(1 : ℝ) ≤ Real.exp y * (Real.exp y - 1) ^ 4 * (6 * Real.exp y - 1) := by
  set t : ℝ := Real.exp y
  have ht0 : 0 < t := Real.exp_pos y
  by_cases h6 : 0 ≤ 6 * t - 1
  · have hnonneg : 0 ≤ t * (t - 1) ^ 4 * (6 * t - 1) := by positivity
    linarith
  · push Not at h6
    have ht_lt1 : t < 1 := by linarith
    have hpow_le : (t - 1) ^ 4 ≤ 1 := by
      have h1 : 0 ≤ 1 - t := by linarith
      have h2 : 1 - t ≤ 1 := by linarith
      have h3 : (1 - t) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ h1 h2 4
      linarith [show (t - 1) ^ 4 = (1 - t) ^ 4 by ring]
    have hpow_nn : 0 ≤ (t - 1) ^ 4 := by positivity
    have hprod1 : t * (t - 1) ^ 4 ≤ 1 := by nlinarith
    have hprod2 : -1 ≤ 6 * t - 1 := by linarith
    nlinarith

/-- Derivative upper bound $F'(y) \le 1$ for all $y \le 0$. -/
theorem csNonlinearity_deriv_le_one {y : ℝ} (hy : y ≤ 0) :
    Real.exp y * (Real.exp y - 1) ^ 4 * (6 * Real.exp y - 1) ≤ 1 := by
  set t : ℝ := Real.exp y
  have ht0 : 0 < t := Real.exp_pos y
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr hy
  have hpow_nn : 0 ≤ (t - 1) ^ 4 := by positivity
  by_cases h6 : 6 * t - 1 ≤ 0
  · have hnonpos : t * (t - 1) ^ 4 * (6 * t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht0.le hpow_nn) h6
    linarith
  · push Not at h6
    by_cases hhalf : t ≤ 1 / 2
    · have hpow_le : (t - 1) ^ 4 ≤ 1 := by
        have h1 : 0 ≤ 1 - t := by linarith
        have h2 : 1 - t ≤ 1 := by linarith
        have h3 : (1 - t) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ h1 h2 4
        linarith [show (t - 1) ^ 4 = (1 - t) ^ 4 by ring]
      have hprod1 : t * (t - 1) ^ 4 ≤ 1 / 2 := by nlinarith
      have hprod2 : 6 * t - 1 ≤ 2 := by linarith
      nlinarith
    · push Not at hhalf
      have hpow_le : (t - 1) ^ 4 ≤ 1 / 16 := by
        have h1 : 0 ≤ 1 - t := by linarith
        have h2 : 1 - t ≤ 1 / 2 := by linarith
        have h3 : (1 - t) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ h1 h2 4
        linarith [show (t - 1) ^ 4 = (1 - t) ^ 4 by ring,
          show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
      have hprod1 : t * (t - 1) ^ 4 ≤ 1 / 16 := by nlinarith
      have hprod2 : 6 * t - 1 ≤ 5 := by linarith
      nlinarith

/-- Strictly negative sign $F(y) < 0$ for all $y < 0$. -/
theorem csNonlinearity_neg_of_neg {y : ℝ} (hy : y < 0) :
    csNonlinearity y < 0 := by
  rw [csNonlinearity_def]
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp_lt1 : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy
  have hsub_neg : Real.exp y - 1 < 0 := by linarith
  have hpow_neg : (Real.exp y - 1) ^ 5 < 0 := Odd.pow_neg (by decide) hsub_neg
  exact mul_neg_of_pos_of_neg hexp_pos hpow_neg

/-- $\lim_{y \to -\infty} F(y) = 0$. -/
theorem csNonlinearity_tendsto_atBot :
    Tendsto csNonlinearity atBot (𝓝 0) := by
  have h1 : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
  have h2 : Tendsto (fun y ↦ (Real.exp y - 1) ^ 5) atBot (𝓝 ((0 - 1 : ℝ) ^ 5)) :=
    (h1.sub_const 1).pow 5
  have h0 : (0 : ℝ) * (0 - 1 : ℝ) ^ 5 = 0 := by norm_num
  have hmul : Tendsto (fun y ↦ Real.exp y * (Real.exp y - 1) ^ 5) atBot (𝓝 0) :=
    h0 ▸ h1.mul h2
  exact hmul

/-- **Necessary condition (`main.tex:170-173`).**
If `\eqref{E1}` admits a solution for `lam > 0`, then `criticalLowerBound μ N ≤ lam`. -/
theorem necessary_lambda_ge_criticalLowerBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} (hG : IsPositiveWeightedGraph G w μ)
    {N : ℕ} {p : Fin N → V} {lam : ℝ} (hlam : 0 < lam)
    {u : V → ℝ} (hu : IsChernSimonsSolution G w μ p lam u) :
    criticalLowerBound μ N ≤ lam := by
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG
  have hint0 : graphIntegral μ (graphLaplacian G w μ u) = 0 :=
    graphIntegral_graphLaplacian_eq_zero hG u
  have hrhs : graphIntegral μ (graphLaplacian G w μ u) =
      lam * graphIntegral μ (fun x ↦ csNonlinearity (u x)) + 4 * Real.pi * N := by
    have heq : graphLaplacian G w μ u =
        lam • (fun x ↦ csNonlinearity (u x)) +
          (4 * Real.pi) • (fun x ↦ ∑ s : Fin N, diracMass μ (p s) x) := by
      ext x
      rw [hu x, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        csNonlinearity_def, mul_assoc]
    rw [heq, graphIntegral_add, graphIntegral_smul, graphIntegral_smul,
      graphIntegral_sum_diracMass hG p]
  have hF_low : -(5 ^ 5 / 6 ^ 6 : ℝ) * graphVol μ ≤
      graphIntegral μ (fun x ↦ csNonlinearity (u x)) := by
    have h1 : graphIntegral μ (fun _ : V ↦ -(5 ^ 5 / 6 ^ 6 : ℝ)) ≤
        graphIntegral μ (fun x ↦ csNonlinearity (u x)) := by
      rw [graphIntegral_def, graphIntegral_def]
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (csNonlinearity_ge_neg_const (u x)) (hG.2.2.2 x).le
    rwa [graphIntegral_const] at h1
  have hmul_low : lam * (-(5 ^ 5 / 6 ^ 6 : ℝ) * graphVol μ) ≤
      lam * graphIntegral μ (fun x ↦ csNonlinearity (u x)) :=
    mul_le_mul_of_nonneg_left hF_low hlam.le
  rw [criticalLowerBound_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    mul_div_assoc', div_le_iff₀ hvol_pos]
  nlinarith

end Nonlinearity

/-! ### 2. Monotone Iterative Scheme `\eqref{9}` and Lemma 3.1 (`\label{2}`) -/

section MonotoneScheme

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- Single step of the monotone iterative scheme `\eqref{9}` solving
$(\Delta - K) W_{n} = \lambda F(u_0 + W_{n-1}) - K W_{n-1} + \frac{4\pi N}{\mathrm{Vol}(V)}$
for $K > 0$. -/
noncomputable def monotoneSeqStep (hG : IsPositiveWeightedGraph G w μ) (u₀ : V → ℝ)
    (N : ℕ) (lam K : ℝ) (hK : 0 < K) (W_prev : V → ℝ) : V → ℝ :=
  Classical.choose (exists_shiftedLaplacian_eq hG hK fun x ↦
    lam * csNonlinearity (u₀ x + W_prev x) - K * W_prev x +
      4 * Real.pi * N / graphVol μ)

/-- Specification satisfied by `monotoneSeqStep`. -/
theorem monotoneSeqStep_spec (hG : IsPositiveWeightedGraph G w μ) (u₀ : V → ℝ)
    (N : ℕ) (lam K : ℝ) (hK : 0 < K) (W_prev : V → ℝ) (x : V) :
    graphLaplacian G w μ (monotoneSeqStep hG u₀ N lam K hK W_prev) x -
        K * monotoneSeqStep hG u₀ N lam K hK W_prev x =
      lam * csNonlinearity (u₀ x + W_prev x) - K * W_prev x +
        4 * Real.pi * N / graphVol μ :=
  Classical.choose_spec (exists_shiftedLaplacian_eq hG hK fun x ↦
    lam * csNonlinearity (u₀ x + W_prev x) - K * W_prev x +
      4 * Real.pi * N / graphVol μ) x

/-- The monotone iterative sequence $\{W_n\}_{n \ge 0}$ defined by `\eqref{9}` with initial
iterate $W_0 = -u_0$. -/
noncomputable def monotoneSeq (hG : IsPositiveWeightedGraph G w μ) (u₀ : V → ℝ)
    (N : ℕ) (lam K : ℝ) (hK : 0 < K) : ℕ → V → ℝ
  | 0 => -u₀
  | n + 1 => monotoneSeqStep hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK n)

@[simp] theorem monotoneSeq_zero (hG : IsPositiveWeightedGraph G w μ) (u₀ : V → ℝ)
    (N : ℕ) (lam K : ℝ) (hK : 0 < K) :
    monotoneSeq hG u₀ N lam K hK 0 = -u₀ := rfl

@[simp] theorem monotoneSeq_succ (hG : IsPositiveWeightedGraph G w μ) (u₀ : V → ℝ)
    (N : ℕ) (lam K : ℝ) (hK : 0 < K) (n : ℕ) :
    monotoneSeq hG u₀ N lam K hK (n + 1) =
      monotoneSeqStep hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK n) := rfl

private lemma csNonlinearity_sub_ge_sub_of_nonpos {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    a - b ≤ csNonlinearity a - csNonlinearity b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope csNonlinearity
      (fun y ↦ Real.exp y * (Real.exp y - 1) ^ 4 * (6 * Real.exp y - 1)) hlt
      (fun y _ ↦ (hasDerivAt_csNonlinearity y).continuousAt.continuousWithinAt)
      (fun y _ ↦ hasDerivAt_csNonlinearity y)
    have hderiv := csNonlinearity_deriv_le_one (hc_mem.2.le.trans hb)
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hba.ne'] at hc
    have hprod := mul_le_mul_of_nonneg_right hderiv hba.le
    linarith

/-- **Lemma 3.1 (`\label{2}`), Part 1 — Monotone Decrease of Scheme `\eqref{9}`.**
When `0 < lam ≤ K` and $u_0$ solves `\eqref{5}`, the iterates satisfy
$W_{n+1} \le W_n$ on $V$ for all $n \ge 0$, hence $W_n \le W_m$ whenever $m \le n$. -/
theorem monotoneSeq_antitone (hG : IsPositiveWeightedGraph G w μ) {N : ℕ} {p : Fin N → V}
    {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x)
    {lam K : ℝ} (hlam : 0 < lam) (hK_ge : lam ≤ K) :
    ∀ {m n : ℕ}, m ≤ n → ∀ x : V,
      monotoneSeq hG u₀ N lam K (hlam.trans_le hK_ge) n x ≤
        monotoneSeq hG u₀ N lam K (hlam.trans_le hK_ge) m x := by
  have hK : 0 < K := hlam.trans_le hK_ge
  have hstep1 : ∀ x : V,
      monotoneSeq hG u₀ N lam K hK 1 x ≤ monotoneSeq hG u₀ N lam K hK 0 x := by
    have hle : ∀ x : V,
        0 ≤ graphLaplacian G w μ (monotoneSeq hG u₀ N lam K hK 1 -
          monotoneSeq hG u₀ N lam K hK 0) x -
          K * (monotoneSeq hG u₀ N lam K hK 1 - monotoneSeq hG u₀ N lam K hK 0) x := by
      intro x
      rw [graphLaplacian_sub, Pi.sub_apply, Pi.sub_apply, monotoneSeq_succ, monotoneSeq_zero]
      have hspec := monotoneSeqStep_spec hG u₀ N lam K hK (-u₀) x
      have hlap_neg : graphLaplacian G w μ (-u₀) x = -graphLaplacian G w μ u₀ x := by
        have h1 : -u₀ = (-1 : ℝ) • u₀ := by ext y; simp
        rw [h1, graphLaplacian_smul]
        simp
      have hF0 : csNonlinearity (u₀ x + (-u₀) x) = 0 := by
        simp [csNonlinearity_def]
      have hdirac : 0 ≤ 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun s _ ↦ diracMass_nonneg (hG.2.2.2 (p s)) x)
      rw [hlap_neg, hu₀ x]
      rw [hF0] at hspec
      simp only [Pi.neg_apply] at hspec ⊢
      linarith
    have hmp := maxPrinciple_of_pos hG hK hle
    intro x
    have hx := hmp x
    simp only [Pi.sub_apply] at hx
    linarith
  have hsucc_bound : ∀ k : ℕ,
      (∀ x : V, monotoneSeq hG u₀ N lam K hK (k + 1) x ≤ monotoneSeq hG u₀ N lam K hK k x) ∧
      (∀ x : V, monotoneSeq hG u₀ N lam K hK k x ≤ -u₀ x) := by
    intro k
    induction k with
    | zero => exact ⟨hstep1, fun x ↦ by simp⟩
    | succ k ih =>
      have hk_bound : ∀ x : V, monotoneSeq hG u₀ N lam K hK (k + 1) x ≤ -u₀ x :=
        fun x ↦ (ih.1 x).trans (ih.2 x)
      refine ⟨?_, hk_bound⟩
      have hle : ∀ x : V,
          0 ≤ graphLaplacian G w μ (monotoneSeq hG u₀ N lam K hK (k + 2) -
            monotoneSeq hG u₀ N lam K hK (k + 1)) x -
            K * (monotoneSeq hG u₀ N lam K hK (k + 2) -
              monotoneSeq hG u₀ N lam K hK (k + 1)) x := by
        intro x
        rw [graphLaplacian_sub, Pi.sub_apply, Pi.sub_apply,
          monotoneSeq_succ (n := k + 1), monotoneSeq_succ (n := k)]
        have hs1 := monotoneSeqStep_spec hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK (k + 1)) x
        have hs0 := monotoneSeqStep_spec hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK k) x
        rw [monotoneSeq_succ] at hs1
        have hdiff_le : monotoneSeq hG u₀ N lam K hK (k + 1) x ≤
            monotoneSeq hG u₀ N lam K hK k x := ih.1 x
        have hb_nonpos : u₀ x + monotoneSeq hG u₀ N lam K hK k x ≤ 0 := by
          linarith [ih.2 x]
        have hF_diff := csNonlinearity_sub_ge_sub_of_nonpos
          (add_le_add_right hdiff_le (u₀ x)) hb_nonpos
        have hmul_lam : lam * (monotoneSeq hG u₀ N lam K hK (k + 1) x -
            monotoneSeq hG u₀ N lam K hK k x) ≤
            lam * (csNonlinearity (u₀ x + monotoneSeq hG u₀ N lam K hK (k + 1) x) -
              csNonlinearity (u₀ x + monotoneSeq hG u₀ N lam K hK k x)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam.le
        rw [monotoneSeq_succ] at hmul_lam
        have hK_mul : K * (monotoneSeqStep hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK k) x -
            monotoneSeq hG u₀ N lam K hK k x) ≤
            lam * (monotoneSeqStep hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK k) x -
              monotoneSeq hG u₀ N lam K hK k x) :=
          mul_le_mul_of_nonpos_right hK_ge
            (by rw [← monotoneSeq_succ]; exact sub_nonpos.mpr hdiff_le)
        linarith
      have hmp := maxPrinciple_of_pos hG hK hle
      intro x
      have hx := hmp x
      simp only [Pi.sub_apply] at hx
      linarith
  intro m n hmn x
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact le_rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · exact ((hsucc_bound n).1 x).trans (ih hle)
    · exact le_rfl

/-- **Lemma 3.1 (`\label{2}`), Part 2 — Subsolution Lower Bound for Scheme `\eqref{9}`.**
For any subsolution `W₋` of `\eqref{6}` (`IsReducedSubsolution G w μ u₀ N lam W₋`),
`W₋ ≤ W_n` on $V$ for all $n \ge 0$. -/
theorem subsolution_le_monotoneSeq (hG : IsPositiveWeightedGraph G w μ) {N : ℕ} {p : Fin N → V}
    {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x)
    {lam K : ℝ} (hlam : 0 < lam) (hK_ge : lam ≤ K)
    {W_sub : V → ℝ} (hsub : IsReducedSubsolution G w μ u₀ N lam W_sub) :
    ∀ (n : ℕ) (x : V),
      W_sub x ≤ monotoneSeq hG u₀ N lam K (hlam.trans_le hK_ge) n x := by
  have hK : 0 < K := hlam.trans_le hK_ge
  have h0 : ∀ x : V, W_sub x ≤ monotoneSeq hG u₀ N lam K hK 0 x := by
    have : Nonempty V := hG.1.nonempty
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x ↦ W_sub x + u₀ x)
      Finset.univ_nonempty
    by_cases hpos : 0 < W_sub x₀ + u₀ x₀
    · exfalso
      have hlap_nonpos : graphLaplacian G w μ (W_sub + u₀) x₀ ≤ 0 :=
        graphLaplacian_nonpos_of_isMax hG fun x ↦ hx₀ x (Finset.mem_univ x)
      have hF_pos : 0 < csNonlinearity (u₀ x₀ + W_sub x₀) := by
        rw [csNonlinearity_def]
        have hexp_gt1 : 1 < Real.exp (u₀ x₀ + W_sub x₀) :=
          Real.one_lt_exp_iff.mpr (by linarith)
        have h1 : 0 < Real.exp (u₀ x₀ + W_sub x₀) := Real.exp_pos _
        have h2 : 0 < (Real.exp (u₀ x₀ + W_sub x₀) - 1) ^ 5 := pow_pos (by linarith) 5
        positivity
      have hdirac : 0 ≤ 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x₀ :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun s _ ↦ diracMass_nonneg (hG.2.2.2 (p s)) x₀)
      have hsub_x₀ := hsub x₀
      rw [mul_assoc, ← csNonlinearity_def] at hsub_x₀
      have hlap_x₀ : graphLaplacian G w μ (W_sub + u₀) x₀ =
          graphLaplacian G w μ W_sub x₀ + graphLaplacian G w μ u₀ x₀ := by
        rw [graphLaplacian_add, Pi.add_apply]
      rw [hlap_x₀, hu₀ x₀] at hlap_nonpos
      nlinarith
    · push Not at hpos
      intro x
      have hx := hx₀ x (Finset.mem_univ x)
      rw [monotoneSeq_zero, Pi.neg_apply]
      linarith
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hle : ∀ x : V,
        0 ≤ graphLaplacian G w μ (W_sub - monotoneSeq hG u₀ N lam K hK (n + 1)) x -
          K * (W_sub - monotoneSeq hG u₀ N lam K hK (n + 1)) x := by
      intro x
      rw [graphLaplacian_sub, Pi.sub_apply, Pi.sub_apply, monotoneSeq_succ]
      have hs := monotoneSeqStep_spec hG u₀ N lam K hK (monotoneSeq hG u₀ N lam K hK n) x
      have hsub_x := hsub x
      rw [mul_assoc, ← csNonlinearity_def] at hsub_x
      have hdiff_le : W_sub x ≤ monotoneSeq hG u₀ N lam K hK n x := ih x
      have hb_nonpos : u₀ x + monotoneSeq hG u₀ N lam K hK n x ≤ 0 := by
        have hle0 := monotoneSeq_antitone hG hu₀ hlam hK_ge (Nat.zero_le n) x
        rw [monotoneSeq_zero, Pi.neg_apply] at hle0
        linarith
      have hF_diff := csNonlinearity_sub_ge_sub_of_nonpos
        (add_le_add_right hdiff_le (u₀ x)) hb_nonpos
      have hmul_lam : lam * (W_sub x - monotoneSeq hG u₀ N lam K hK n x) ≤
          lam * (csNonlinearity (u₀ x + W_sub x) -
            csNonlinearity (u₀ x + monotoneSeq hG u₀ N lam K hK n x)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam.le
      have hK_mul : K * (W_sub x - monotoneSeq hG u₀ N lam K hK n x) ≤
          lam * (W_sub x - monotoneSeq hG u₀ N lam K hK n x) :=
        mul_le_mul_of_nonpos_right hK_ge (sub_nonpos.mpr hdiff_le)
      linarith
    have hmp := maxPrinciple_of_pos hG hK hle
    intro x
    have hx := hmp x
    simp only [Pi.sub_apply] at hx
    linarith

/-- Pointwise infimum limit of the monotone scheme `\eqref{9}` with $K = \lambda > 0$. -/
noncomputable def monotoneLimit (hG : IsPositiveWeightedGraph G w μ) (u₀ : V → ℝ)
    (N : ℕ) (lam : ℝ) (hlam : 0 < lam) (x : V) : ℝ :=
  ⨅ n : ℕ, monotoneSeq hG u₀ N lam lam hlam n x

/-- Existence of a solution to `\eqref{6}` above any given subsolution `W₋`, obtained as the
monotone limit `monotoneLimit` of scheme `\eqref{9}` with $K = \lambda$. -/
theorem exists_reducedSolution_of_subsolution (hG : IsPositiveWeightedGraph G w μ)
    {N : ℕ} {p : Fin N → V} {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x)
    {lam : ℝ} (hlam : 0 < lam)
    {W_sub : V → ℝ} (hsub : IsReducedSubsolution G w μ u₀ N lam W_sub) :
    IsReducedChernSimonsSolution G w μ u₀ N lam (monotoneLimit hG u₀ N lam hlam) ∧
      ∀ x : V, W_sub x ≤ monotoneLimit hG u₀ N lam hlam x ∧
        monotoneLimit hG u₀ N lam hlam x ≤ -u₀ x := by
  let W := monotoneSeq hG u₀ N lam lam hlam
  let w_lim := monotoneLimit hG u₀ N lam hlam
  have hant : ∀ x : V, Antitone (fun n : ℕ ↦ W n x) :=
    fun x _ _ hmn ↦ monotoneSeq_antitone hG hu₀ hlam le_rfl hmn x
  have hlow : ∀ x : V, BddBelow (Set.range (fun n : ℕ ↦ W n x)) := by
    intro x
    refine ⟨W_sub x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact subsolution_le_monotoneSeq hG hu₀ hlam le_rfl hsub n x
  have hlim : ∀ x : V, Tendsto (fun n : ℕ ↦ W n x) atTop (𝓝 (w_lim x)) :=
    fun x ↦ tendsto_atTop_ciInf (hant x) (hlow x)
  have hsol : IsReducedChernSimonsSolution G w μ u₀ N lam w_lim := by
    intro x
    have hlim_shift : Tendsto (fun n : ℕ ↦ W (n + 1) x) atTop (𝓝 (w_lim x)) :=
      (hlim x).comp (tendsto_add_atTop_nat 1)
    have hlim_lap : Tendsto (fun n : ℕ ↦ graphLaplacian G w μ (W (n + 1)) x) atTop
        (𝓝 (graphLaplacian G w μ w_lim x)) := by
      classical
      simp only [graphLaplacian_def, Finset.sum_filter, decide_eq_true_eq]
      refine (tendsto_finset_sum' Finset.univ fun y _ ↦ ?_).mul_const _
      by_cases hadj : G.Adj x y
      · simp only [hadj, ↓reduceIte]
        exact ((hlim y).comp (tendsto_add_atTop_nat 1) |>.sub
          ((hlim x).comp (tendsto_add_atTop_nat 1))).const_mul _
      · simp [hadj]
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        lam * csNonlinearity (u₀ x + W n x) - lam * W n x +
          4 * Real.pi * N / graphVol μ + lam * W (n + 1) x) atTop
        (𝓝 (lam * csNonlinearity (u₀ x + w_lim x) - lam * w_lim x +
          4 * Real.pi * N / graphVol μ + lam * w_lim x)) := by
      have hF_cont : Continuous csNonlinearity := by
        change Continuous (fun y ↦ Real.exp y * (Real.exp y - 1) ^ 5)
        fun_prop
      exact (((hF_cont.tendsto _).comp (tendsto_const_nhds.add (hlim x))).const_mul lam |>.sub
        ((hlim x).const_mul lam) |>.add tendsto_const_nhds).add (hlim_shift.const_mul lam)
    have heq_seq : (fun n : ℕ ↦ graphLaplacian G w μ (W (n + 1)) x) =
        (fun n : ℕ ↦ lam * csNonlinearity (u₀ x + W n x) - lam * W n x +
          4 * Real.pi * N / graphVol μ + lam * W (n + 1) x) := by
      ext n
      have hs := monotoneSeqStep_spec hG u₀ N lam lam hlam (W n) x
      dsimp only [W]
      rw [monotoneSeq_succ]
      linarith
    rw [heq_seq] at hlim_lap
    have heq := tendsto_nhds_unique hlim_lap hlim_rhs
    rw [csNonlinearity_def] at heq
    linarith
  refine ⟨hsol, fun x ↦ ⟨?_, ?_⟩⟩
  · exact le_ciInf fun n ↦ subsolution_le_monotoneSeq hG hu₀ hlam le_rfl hsub n x
  · exact (ciInf_le (hlow x) 0).trans (by simp [W])

end MonotoneScheme

/-! ### 3. Large-$\lambda$ Existence (Lemma 3.2), Strict Negativity (Lemma 3.3),
and $\hat{\lambda}$ (Lemma 3.4) -/

section CriticalThreshold

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- **Lemma 3.2 (`main.tex:231-242`) — Existence of Solutions for Large $\lambda > 0$.**
There exists `Λ₀ > 0` such that for every `lam ≥ Λ₀`, `\eqref{6}` admits a solution on `V`. -/
theorem exists_reducedSolution_of_large_lambda (hG : IsPositiveWeightedGraph G w μ)
    {N : ℕ} {p : Fin N → V} {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ lam : ℝ, Λ₀ ≤ lam →
      ∃ v : V → ℝ, IsReducedChernSimonsSolution G w μ u₀ N lam v := by
  have : Nonempty V := hG.1.nonempty
  obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image Finset.univ u₀ Finset.univ_nonempty
  let Q₀ : ℝ := max 1 (u₀ x_max + 1)
  let W_sub : V → ℝ := fun _ ↦ -Q₀
  have hneg_y : ∀ x : V, u₀ x + W_sub x < 0 := by
    intro x
    have hx := hx_max x (Finset.mem_univ x)
    have hQ : u₀ x_max + 1 ≤ Q₀ := le_max_right _ _
    dsimp only [W_sub]
    linarith
  obtain ⟨x_f, _, hx_f⟩ := Finset.exists_max_image Finset.univ
    (fun x ↦ csNonlinearity (u₀ x + W_sub x)) Finset.univ_nonempty
  let m₀ : ℝ := csNonlinearity (u₀ x_f + W_sub x_f)
  have hm₀_neg : m₀ < 0 := csNonlinearity_neg_of_neg (hneg_y x_f)
  have hneg_m₀_pos : 0 < -m₀ := neg_pos.mpr hm₀_neg
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG
  let Λ₀ : ℝ := 4 * Real.pi * N / (graphVol μ * (-m₀)) + 1
  have hΛ₀_pos : 0 < Λ₀ := by positivity
  refine ⟨Λ₀, hΛ₀_pos, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hΛ₀_pos.trans_le hlam
  have hsub : IsReducedSubsolution G w μ u₀ N lam W_sub := by
    intro x
    have hlap : graphLaplacian G w μ W_sub x = 0 := by
      simp [W_sub, graphLaplacian_const]
    rw [hlap, mul_assoc, ← csNonlinearity_def]
    have hFx : csNonlinearity (u₀ x + W_sub x) ≤ m₀ := hx_f x (Finset.mem_univ x)
    have h1 : lam * csNonlinearity (u₀ x + W_sub x) ≤ lam * m₀ :=
      mul_le_mul_of_nonneg_left hFx hlam_pos.le
    have h2 : lam * m₀ ≤ Λ₀ * m₀ :=
      mul_le_mul_of_nonpos_right hlam hm₀_neg.le
    have h3 : Λ₀ * m₀ + 4 * Real.pi * N / graphVol μ = m₀ := by
      dsimp only [Λ₀]
      have hne1 : graphVol μ ≠ 0 := hvol_pos.ne'
      have hne2 : m₀ ≠ 0 := hm₀_neg.ne
      field_simp
      ring
    linarith
  exact ⟨monotoneLimit hG u₀ N lam hlam_pos,
    (exists_reducedSolution_of_subsolution hG hu₀ hlam_pos hsub).1⟩

/-- **Lemma 3.3 (`\label{3}`) — Strict Negativity of Solutions.**
If `lam > 0`, `N ≥ 1`, and `u` solves `\eqref{E1}` on a connected positive-weighted finite graph,
then `u(x) < 0` for all `x ∈ V`. -/
theorem solution_lt_zero (hG : IsPositiveWeightedGraph G w μ) {N : ℕ} (hN : 0 < N)
    {p : Fin N → V} {lam : ℝ} (hlam : 0 < lam)
    {u : V → ℝ} (hu : IsChernSimonsSolution G w μ p lam u) :
    ∀ x : V, u x < 0 := by
  have : Nonempty V := hG.1.nonempty
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁⟩ := hnot
  have hM_nonneg : 0 ≤ u x₀ := hx₁.trans (hx₀ x₁ (Finset.mem_univ x₁))
  have h4pi_pos : 0 < 4 * Real.pi := by positivity
  have hmax_prop : ∀ z : V, u z = u x₀ →
      (∀ y : V, G.Adj z y → u y = u x₀) ∧ ∑ s : Fin N, diracMass μ (p s) z = 0 := by
    intro z hz
    have hlap_nonpos : graphLaplacian G w μ u z ≤ 0 :=
      graphLaplacian_nonpos_of_isMax hG fun y ↦ hz ▸ hx₀ y (Finset.mem_univ y)
    have hF_nonneg : 0 ≤ csNonlinearity (u z) := by
      rw [csNonlinearity_def, hz]
      have hexp_ge1 : 1 ≤ Real.exp (u x₀) := Real.one_le_exp hM_nonneg
      have h1 : 0 ≤ Real.exp (u x₀) := (Real.exp_pos _).le
      have h2 : 0 ≤ (Real.exp (u x₀) - 1) ^ 5 := pow_nonneg (by linarith) 5
      positivity
    have hlamF_nonneg : 0 ≤ lam * csNonlinearity (u z) := mul_nonneg hlam.le hF_nonneg
    have hdirac_nonneg : 0 ≤ ∑ s : Fin N, diracMass μ (p s) z :=
      Finset.sum_nonneg fun s _ ↦ diracMass_nonneg (hG.2.2.2 (p s)) z
    have h4pi_dirac : 0 ≤ 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) z :=
      mul_nonneg h4pi_pos.le hdirac_nonneg
    have heq_z := hu z
    rw [mul_assoc, ← csNonlinearity_def] at heq_z
    have hlap_zero : graphLaplacian G w μ u z = 0 := by nlinarith
    have hdirac_zero : ∑ s : Fin N, diracMass μ (p s) z = 0 := by nlinarith
    refine ⟨fun y hadj ↦ ?_, hdirac_zero⟩
    classical
    rw [graphLaplacian_def, mul_eq_zero] at hlap_zero
    rcases hlap_zero with hsum_zero | hμz
    · have hnonpos_terms : ∀ b ∈ Finset.univ.filter (G.Adj z), w b z * (u b - u z) ≤ 0 := by
        intro b hb
        have hadj_b : G.Adj z b := (Finset.mem_filter.mp hb).2
        have hw_pos : 0 < w b z := hG.2.2.1 b z hadj_b.symm
        have hu_le : u b - u z ≤ 0 := by linarith [hx₀ b (Finset.mem_univ b)]
        exact mul_nonpos_of_nonneg_of_nonpos hw_pos.le hu_le
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos_terms).mp hsum_zero y
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj⟩)
      rcases mul_eq_zero.mp hterm_zero with hw0 | hdiff0
      · exact absurd hw0 (hG.2.2.1 y z hadj.symm).ne'
      · linarith
    · exact absurd (inv_eq_zero.mp hμz) (hG.2.2.2 z).ne'
  have hwalk : ∀ {a b : V} (q : G.Walk a b), u a = u x₀ → u b = u x₀ := by
    intro a b q
    induction q with
    | nil => exact fun h ↦ h
    | cons hadj _ ih => exact fun h ↦ ih ((hmax_prop _ h).1 _ hadj)
  let p₀ : V := p ⟨0, hN⟩
  obtain ⟨walk⟩ := hG.1 x₀ p₀
  have hup₀ : u p₀ = u x₀ := hwalk walk rfl
  have hdirac_p₀ : ∑ s : Fin N, diracMass μ (p s) p₀ = 0 := (hmax_prop p₀ hup₀).2
  have hdirac_pos : 0 < ∑ s : Fin N, diracMass μ (p s) p₀ := by
    have hle : diracMass μ p₀ p₀ ≤ ∑ s : Fin N, diracMass μ (p s) p₀ :=
      Finset.single_le_sum (f := fun s : Fin N ↦ diracMass μ (p s) p₀)
        (fun s _ ↦ diracMass_nonneg (hG.2.2.2 (p s)) p₀) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
    have hself : 0 < diracMass μ p₀ p₀ := by
      rw [diracMass_self]
      exact inv_pos.mpr (hG.2.2.2 p₀)
    linarith
  linarith

/-- The critical threshold
$\hat{\lambda} = \inf \{\lambda > 0 \mid \text{\eqref{E1} admits a solution}\}$. -/
noncomputable def criticalLambda (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) {N : ℕ} (p : Fin N → V) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ ∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam u}

/-- **Lemma 3.4 (`\label{3.4}`) — Critical Threshold $\hat{\lambda}$ and Threshold Solution $U$.**
For `hG : IsPositiveWeightedGraph G w μ` and `hN : 0 < N`:
1. $\hat{\lambda} \ge \frac{6^6}{5^5}\frac{4\pi N}{\mathrm{Vol}(V)}$ (`criticalLowerBound μ N`).
2. For every $\lambda \ge \hat{\lambda}$, `\eqref{E1}` admits a solution on $V$; more specifically,
   given any background potential $u_0$ solving `\eqref{5}`, there exists a solution $U$ of
   `\eqref{6}` at $\lambda = \hat{\lambda}$ with $u_0 + U < 0$ on $V$.
3. For every $0 < \lambda < \hat{\lambda}$, `\eqref{E1}` admits no solution on $V$. -/
theorem exists_critical_lambda (hG : IsPositiveWeightedGraph G w μ) {N : ℕ} (hN : 0 < N)
    (p : Fin N → V) {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x) :
    criticalLowerBound μ N ≤ criticalLambda G w μ p ∧
      (∃ U : V → ℝ, IsReducedChernSimonsSolution G w μ u₀ N (criticalLambda G w μ p) U ∧
        ∀ x : V, u₀ x + U x < 0) ∧
      (∀ lam : ℝ, criticalLambda G w μ p ≤ lam →
        ∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam u) ∧
      (∀ lam : ℝ, 0 < lam → lam < criticalLambda G w μ p →
        ¬ ∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam u) := by
  let A : Set ℝ := {lam : ℝ | 0 < lam ∧ ∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam u}
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG
  have hcrit_pos : 0 < criticalLowerBound μ N := by
    rw [criticalLowerBound_def]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hA_bdd : BddBelow A := by
    refine ⟨criticalLowerBound μ N, ?_⟩
    rintro lam ⟨hlam, _, hu⟩
    exact necessary_lambda_ge_criticalLowerBound hG hlam hu
  obtain ⟨Λ₀, hΛ₀_pos, hΛ₀⟩ := exists_reducedSolution_of_large_lambda hG hu₀
  have hA_ne : A.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hΛ₀ Λ₀ le_rfl
    refine ⟨Λ₀, hΛ₀_pos, u₀ + v₀, ?_⟩
    exact (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ Λ₀ v₀).mp hv₀
  have hA_up : ∀ {lam₀ lam : ℝ}, lam₀ ∈ A → lam₀ ≤ lam → lam ∈ A := by
    rintro lam₀ lam ⟨hlam₀, u, hu⟩ hle
    have hlam : 0 < lam := hlam₀.trans_le hle
    have hu_neg : ∀ x : V, u x < 0 := solution_lt_zero hG hN hlam₀ hu
    let v' : V → ℝ := u - u₀
    have hv'_sol : IsReducedChernSimonsSolution G w μ u₀ N lam₀ v' := by
      rw [isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀]
      have heq : u₀ + v' = u := by ext x; dsimp [v']; ring
      rwa [heq]
    have hv'_sub : IsReducedSubsolution G w μ u₀ N lam v' := by
      intro x
      have h1 := hv'_sol x
      have hy : u₀ x + v' x < 0 := by
        have heq : u₀ x + v' x = u x := by dsimp [v']; ring
        rw [heq]
        exact hu_neg x
      have hF_neg : csNonlinearity (u₀ x + v' x) < 0 := csNonlinearity_neg_of_neg hy
      have hmul : lam * csNonlinearity (u₀ x + v' x) ≤ lam₀ * csNonlinearity (u₀ x + v' x) :=
        mul_le_mul_of_nonpos_right hle hF_neg.le
      rw [csNonlinearity_def, ← mul_assoc, ← mul_assoc] at hmul
      linarith
    obtain ⟨w_sol, hw_sol⟩ := exists_reducedSolution_of_subsolution hG hu₀ hlam hv'_sub
    exact ⟨hlam, u₀ + monotoneLimit hG u₀ N lam hlam,
      (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ lam
        (monotoneLimit hG u₀ N lam hlam)).mp w_sol⟩
  have hcrit_ge : criticalLowerBound μ N ≤ criticalLambda G w μ p := by
    refine le_csInf hA_ne ?_
    rintro lam ⟨hlam, _, hu⟩
    exact necessary_lambda_ge_criticalLowerBound hG hlam hu
  have hcrit_pos' : 0 < criticalLambda G w μ p := hcrit_pos.trans_le hcrit_ge
  have hno_sol : ∀ lam : ℝ, 0 < lam → lam < criticalLambda G w μ p →
      ¬ ∃ u : V → ℝ, IsChernSimonsSolution G w μ p lam u := by
    intro lam hlam hlt hu
    have hmem : lam ∈ A := ⟨hlam, hu⟩
    have hle : criticalLambda G w μ p ≤ lam := csInf_le hA_bdd hmem
    linarith
  have hgt_mem : ∀ lam : ℝ, criticalLambda G w μ p < lam → lam ∈ A := by
    intro lam hlt
    obtain ⟨lam₀, hlam₀_mem, hlam₀_lt⟩ := (csInf_lt_iff hA_bdd hA_ne).mp hlt
    exact hA_up hlam₀_mem hlam₀_lt.le
  -- Maximal reduced solution u_lam for lam > criticalLambda
  let seqLam : ℕ → ℝ := fun k ↦ criticalLambda G w μ p + 1 / ((k : ℝ) + 1)
  have hseqLam_gt : ∀ k : ℕ, criticalLambda G w μ p < seqLam k := by
    intro k
    dsimp [seqLam]
    have : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    linarith
  have hseqLam_pos : ∀ k : ℕ, 0 < seqLam k :=
    fun k ↦ hcrit_pos'.trans (hseqLam_gt k)
  have hseqLam_anti : Antitone seqLam := by
    intro m n hmn
    dsimp [seqLam]
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  have hseqLam_tendsto : Tendsto seqLam atTop (𝓝 (criticalLambda G w μ p)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seqLam] using tendsto_const_nhds.add h0
  let uSeq : ℕ → V → ℝ := fun k ↦ monotoneLimit hG u₀ N (seqLam k) (hseqLam_pos k)
  have huSeq_sol : ∀ k : ℕ, IsReducedChernSimonsSolution G w μ u₀ N (seqLam k) (uSeq k) := by
    intro k
    obtain ⟨_, u, hu⟩ := hgt_mem (seqLam k) (hseqLam_gt k)
    let v' : V → ℝ := u - u₀
    have hv'_sol : IsReducedChernSimonsSolution G w μ u₀ N (seqLam k) v' := by
      rw [isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀]
      have heq : u₀ + v' = u := by ext x; dsimp [v']; ring
      rwa [heq]
    have hv'_sub : IsReducedSubsolution G w μ u₀ N (seqLam k) v' :=
      fun x ↦ (hv'_sol x).ge
    exact (exists_reducedSolution_of_subsolution hG hu₀ (hseqLam_pos k) hv'_sub).1
  have huSeq_neg : ∀ (k : ℕ) (x : V), u₀ x + uSeq k x < 0 := by
    intro k x
    have hsol_E1 : IsChernSimonsSolution G w μ p (seqLam k) (u₀ + uSeq k) :=
      (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ (seqLam k) (uSeq k)).mp
        (huSeq_sol k)
    exact solution_lt_zero hG hN (hseqLam_pos k) hsol_E1 x
  have huSeq_anti : ∀ x : V, Antitone (fun k : ℕ ↦ uSeq k x) := by
    intro x m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have hlam_le : seqLam n ≤ seqLam m := hseqLam_anti hmn
      have hsub_m : IsReducedSubsolution G w μ u₀ N (seqLam m) (uSeq n) := by
        intro y
        have h1 := huSeq_sol n y
        have hF_neg : csNonlinearity (u₀ y + uSeq n y) < 0 :=
          csNonlinearity_neg_of_neg (huSeq_neg n y)
        have hmul : seqLam m * csNonlinearity (u₀ y + uSeq n y) ≤
            seqLam n * csNonlinearity (u₀ y + uSeq n y) :=
          mul_le_mul_of_nonpos_right hlam_le hF_neg.le
        rw [csNonlinearity_def, ← mul_assoc, ← mul_assoc] at hmul
        linarith
      exact ((exists_reducedSolution_of_subsolution hG hu₀ (hseqLam_pos m) hsub_m).2 x).1
  -- Partition V into V₁ (diverging to -∞) and V₂ (bounded below, converging)
  let V₂ : Set V := {x : V | BddBelow (Set.range (fun k : ℕ ↦ uSeq k x))}
  have hV₂_conv : ∀ x ∈ V₂, ∃ Ux : ℝ, Tendsto (fun k : ℕ ↦ uSeq k x) atTop (𝓝 Ux) :=
    fun x hx ↦ ⟨⨅ k : ℕ, uSeq k x, tendsto_atTop_ciInf (huSeq_anti x) hx⟩
  have hV₁_bot : ∀ x ∉ V₂, Tendsto (fun k : ℕ ↦ uSeq k x) atTop atBot := by
    intro x hx
    rw [tendsto_atTop_atBot]
    intro b
    by_contra hnot
    push Not at hnot
    have hbdd : BddBelow (Set.range (fun k : ℕ ↦ uSeq k x)) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨k, rfl⟩
      obtain ⟨k₀, hk₀_ge, hk₀_gt⟩ := hnot k
      exact (le_of_lt hk₀_gt).trans (huSeq_anti x hk₀_ge)
    exact hx hbdd
  have hV₂_ne : V₂.Nonempty := by
    by_contra hV₂_empty
    rw [Set.not_nonempty_iff_eq_empty] at hV₂_empty
    have hall_bot : ∀ x : V, Tendsto (fun k : ℕ ↦ uSeq k x) atTop atBot := by
      intro x
      have hx : x ∉ V₂ := by simp [hV₂_empty]
      exact hV₁_bot x hx
    have hF_zero : ∀ x : V,
        Tendsto (fun k : ℕ ↦ csNonlinearity (u₀ x + uSeq k x)) atTop (𝓝 0) := by
      intro x
      exact csNonlinearity_tendsto_atBot.comp
        (tendsto_atBot_add_const_left atTop (u₀ x) (hall_bot x))
    have hint_lim : Tendsto (fun k : ℕ ↦
        seqLam k * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + uSeq k x)) +
          4 * Real.pi * N) atTop (𝓝 (4 * Real.pi * N)) := by
      have hsum_lim : Tendsto (fun k : ℕ ↦
          graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + uSeq k x))) atTop (𝓝 0) := by
        simp only [graphIntegral_def]
        have h0 : (0 : ℝ) = ∑ x : V, μ x * 0 := by simp
        rw [h0]
        exact tendsto_finset_sum' Finset.univ fun x _ ↦ (hF_zero x).const_mul (μ x)
      simpa using (hseqLam_tendsto.mul hsum_lim).add tendsto_const_nhds
    have hint_zero : ∀ k : ℕ,
        seqLam k * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + uSeq k x)) +
          4 * Real.pi * N = 0 := by
      intro k
      have hlap0 : graphIntegral μ (graphLaplacian G w μ (uSeq k)) = 0 :=
        graphIntegral_graphLaplacian_eq_zero hG (uSeq k)
      have heq : graphLaplacian G w μ (uSeq k) =
          seqLam k • (fun x ↦ csNonlinearity (u₀ x + uSeq k x)) +
            fun _ ↦ 4 * Real.pi * N / graphVol μ := by
        ext x
        rw [huSeq_sol k x, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          csNonlinearity_def, mul_assoc]
      rw [heq, graphIntegral_add, graphIntegral_smul, graphIntegral_const] at hlap0
      have hvol_ne : graphVol μ ≠ 0 := hvol_pos.ne'
      rw [div_mul_cancel₀ _ hvol_ne] at hlap0
      exact hlap0
    have h4piN : (0 : ℝ) = 4 * Real.pi * N :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hint_zero k).symm) hint_lim
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith [show (0 : ℝ) < 4 * Real.pi * N by positivity]
  have hall_V₂ : ∀ x : V, x ∈ V₂ := by
    have hwalk_V₂ : ∀ {a b : V} (q : G.Walk a b), a ∈ V₂ → b ∈ V₂ := by
      intro a b q
      induction q with
      | nil => exact fun h ↦ h
      | @cons x_curr y_next z_end hadj _ ih =>
        intro hx_curr
        apply ih
        by_contra hy_not
        obtain ⟨Ux, hUx⟩ := hV₂_conv x_curr hx_curr
        have hy_bot := hV₁_bot y_next hy_not
        have hlap_bot : Tendsto (fun k : ℕ ↦ graphLaplacian G w μ (uSeq k) x_curr)
            atTop atBot := by
          classical
          simp only [graphLaplacian_def, Finset.sum_filter, decide_eq_true_eq]
          refine Tendsto.atBot_mul_const (inv_pos.mpr (hG.2.2.2 x_curr)) ?_
          have hsplit : (fun k : ℕ ↦ ∑ y : V,
              if G.Adj x_curr y then w y x_curr * (uSeq k y - uSeq k x_curr) else 0) =
              (fun k : ℕ ↦ w y_next x_curr * (uSeq k y_next - uSeq k x_curr) +
                ∑ y ∈ Finset.univ.erase y_next,
                  if G.Adj x_curr y then w y x_curr * (uSeq k y - uSeq k x_curr) else 0) := by
            ext k
            have h1 := (Finset.add_sum_erase Finset.univ
              (fun y : V ↦ if G.Adj x_curr y then w y x_curr * (uSeq k y - uSeq k x_curr) else 0)
              (Finset.mem_univ y_next)).symm
            simpa only [hadj, ↓reduceIte] using h1
          rw [hsplit]
          -- Bound the remaining sum from above since each term is bounded above by -u₀
          have hrest_above : ∃ C_rest : ℝ, ∀ k : ℕ,
              ∑ y ∈ Finset.univ.erase y_next,
                (if G.Adj x_curr y then w y x_curr * (uSeq k y - uSeq k x_curr) else 0) ≤
                  C_rest := by
            refine ⟨∑ y ∈ Finset.univ.erase y_next,
              (if G.Adj x_curr y then w y x_curr * (-u₀ y - (Ux - 1)) else 0),
              fun k ↦ Finset.sum_le_sum fun y _ ↦ ?_⟩
            by_cases hadj_y : G.Adj x_curr y
            · simp only [hadj_y, ↓reduceIte]
              have hw_pos : 0 < w y x_curr := hG.2.2.1 y x_curr hadj_y.symm
              have hy_le : uSeq k y ≤ -u₀ y := by
                have h := huSeq_neg k y
                linarith
              have hx_ge : Ux - 1 ≤ uSeq k x_curr := by
                have hinf : Ux ≤ uSeq k x_curr := by
                  have heq : Ux = ⨅ m : ℕ, uSeq m x_curr :=
                    tendsto_nhds_unique hUx (tendsto_atTop_ciInf (huSeq_anti x_curr) hx_curr)
                  rw [heq]
                  exact ciInf_le hx_curr k
                linarith
              exact mul_le_mul_of_nonneg_left (by linarith) hw_pos.le
            · simp [hadj_y]
          obtain ⟨C_rest, hC_rest⟩ := hrest_above
          have hfirst' : Tendsto (fun k : ℕ ↦
              w y_next x_curr * (uSeq k y_next - uSeq k x_curr)) atTop atBot := by
            have hw_pos : 0 < w y_next x_curr := hG.2.2.1 y_next x_curr hadj.symm
            have hdiff : Tendsto (fun k : ℕ ↦ uSeq k y_next - uSeq k x_curr) atTop atBot := by
              rw [tendsto_atBot] at hy_bot ⊢
              intro b
              have hclose : ∀ᶠ k in atTop, Ux - 1 < uSeq k x_curr :=
                hUx.eventually (lt_mem_nhds (by linarith))
              filter_upwards [hy_bot (b + Ux - 1), hclose] with k hk1 hk2
              linarith
            exact Tendsto.const_mul_atBot hw_pos hdiff
          rw [tendsto_atBot] at hfirst' ⊢
          intro b
          filter_upwards [hfirst' (b - C_rest)] with k hk
          linarith [hC_rest k]
        have hlap_low : ∀ k : ℕ,
            -(criticalLambda G w μ p + 1) * (5 ^ 5 / 6 ^ 6 : ℝ) ≤
              graphLaplacian G w μ (uSeq k) x_curr := by
          intro k
          rw [huSeq_sol k x_curr, mul_assoc, ← csNonlinearity_def]
          have h1 : -(5 ^ 5 / 6 ^ 6 : ℝ) ≤ csNonlinearity (u₀ x_curr + uSeq k x_curr) :=
            csNonlinearity_ge_neg_const _
          have h2 : seqLam k ≤ criticalLambda G w μ p + 1 := by
            dsimp [seqLam]
            have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
            linarith
          have h3 : 0 < seqLam k := hseqLam_pos k
          have h4 : 0 < 4 * Real.pi * N / graphVol μ := by
            have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            positivity
          nlinarith
        rw [tendsto_atBot] at hlap_bot
        obtain ⟨k, hk⟩ :=
          (hlap_bot (-(criticalLambda G w μ p + 1) * (5 ^ 5 / 6 ^ 6 : ℝ) - 1)).exists
        linarith [hlap_low k]
    obtain ⟨x_base, hx_base⟩ := hV₂_ne
    intro x
    obtain ⟨walk⟩ := hG.1 x_base x
    exact hwalk_V₂ walk hx_base
  let U : V → ℝ := fun x ↦ ⨅ k : ℕ, uSeq k x
  have hU_lim : ∀ x : V, Tendsto (fun k : ℕ ↦ uSeq k x) atTop (𝓝 (U x)) :=
    fun x ↦ tendsto_atTop_ciInf (huSeq_anti x) (hall_V₂ x)
  have hU_sol : IsReducedChernSimonsSolution G w μ u₀ N (criticalLambda G w μ p) U := by
    intro x
    have hlim_lap : Tendsto (fun k : ℕ ↦ graphLaplacian G w μ (uSeq k) x) atTop
        (𝓝 (graphLaplacian G w μ U x)) := by
      classical
      simp only [graphLaplacian_def, Finset.sum_filter, decide_eq_true_eq]
      refine (tendsto_finset_sum' Finset.univ fun y _ ↦ ?_).mul_const _
      by_cases hadj : G.Adj x y
      · simp only [hadj, ↓reduceIte]
        exact ((hU_lim y).sub (hU_lim x)).const_mul _
      · simp [hadj]
    have hF_cont : Continuous csNonlinearity := by
      change Continuous (fun y ↦ Real.exp y * (Real.exp y - 1) ^ 5)
      fun_prop
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        seqLam k * csNonlinearity (u₀ x + uSeq k x) + 4 * Real.pi * N / graphVol μ) atTop
        (𝓝 (criticalLambda G w μ p * csNonlinearity (u₀ x + U x) +
          4 * Real.pi * N / graphVol μ)) :=
      (hseqLam_tendsto.mul ((hF_cont.tendsto _).comp
        (tendsto_const_nhds.add (hU_lim x)))).add tendsto_const_nhds
    have heq_seq : (fun k : ℕ ↦ graphLaplacian G w μ (uSeq k) x) =
        (fun k : ℕ ↦ seqLam k * csNonlinearity (u₀ x + uSeq k x) +
          4 * Real.pi * N / graphVol μ) := by
      ext k
      rw [huSeq_sol k x, csNonlinearity_def, mul_assoc]
    rw [heq_seq] at hlim_lap
    have heq := tendsto_nhds_unique hlim_lap hlim_rhs
    rw [csNonlinearity_def] at heq
    linarith
  have hU_neg : ∀ x : V, u₀ x + U x < 0 := by
    intro x
    have hsol_E1 : IsChernSimonsSolution G w μ p (criticalLambda G w μ p) (u₀ + U) :=
      (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ (criticalLambda G w μ p) U).mp
        hU_sol
    exact solution_lt_zero hG hN hcrit_pos' hsol_E1 x
  have hcrit_mem : criticalLambda G w μ p ∈ A :=
    ⟨hcrit_pos', u₀ + U,
      (isReducedChernSimonsSolution_iff_isChernSimonsSolution hu₀ (criticalLambda G w μ p) U).mp
        hU_sol⟩
  refine ⟨hcrit_ge, ⟨U, hU_sol, hU_neg⟩, fun lam hlam ↦ ?_, hno_sol⟩
  obtain ⟨_, u, hu⟩ := hA_up hcrit_mem hlam
  exact ⟨u, hu⟩

end CriticalThreshold

end Papers.arxiv_2202_02525
