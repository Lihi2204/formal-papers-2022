module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quasi-Vandermonde Positivity (Lemma 1) and Recursive Controllable Volume (Theorem 2)

This module formalizes Lemma 1 and Theorem 2 of
`arXiv:2210.08480v1` under standard Lean axioms:

- **Lemma 1** (`quasiVandermondeDet_ne_zero`, `quasiVandermondeDet_pos`,
  `volumeFactorSum_pos_of_strictMono`, `volumeFactorSum_nonneg_of_strictMono`): for strictly
  increasing positive eigenvalues `0 < λ_1 < ⋯ < λ_n` and strictly increasing exponents
  `0 ≤ k_1 < ⋯ < k_n`, the quasi-Vandermonde determinant `F_{λ_1 ⋯ λ_n}^{k_1 ⋯ k_n}` is strictly
  positive, proved via Descartes/Rolle induction and intermediate-value
  continuation from asymptotic dominance.
- **Theorem 2 recurrences and base cases** (`quasiVandermondeDet_vandermonde`,
  `volumeFactorSum_self`, `volumeFactorSum_fin_one`, `volumeFactorSum_rec`,
  `volumeFactorSum_first_col_rec`): Vandermonde base case `N = n`, geometric-series base case `n
  = 1`, last-column
  recurrence, and first-column recurrence.
- **Theorem 2 diagonal and similarity-transformed Lebesgue volume formulas**
  (`zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_strictMono`,
  `zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_pos`,
  `volumeReal_singleInputReachableRegion_diagonal_of_pos`,
  `volumeReal_singleInputReachableRegion_of_conj_diagonal_pos`), together with the sharp
  negative-eigenvalue repair (`zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_neg`,
  `volumeReal_singleInputReachableRegion_diagonal_of_neg`) and explicit `N = 3, n = 2`
  counterexamples (`errata_thm2_neg_eigenvalues_counterexample`,
  `errata_thm2_volumeReal_neg_eigenvalues_counterexample`) showing that `\label{eq:e220214}` fails
  verbatim for negative eigenvalues when `N > n`.

## Main declarations

- `Papers.arxiv_2210_08480.quasiVandermondeDet_pos`: Lemma 1.
- `Papers.arxiv_2210_08480.volumeFactorSum_rec`,
  `Papers.arxiv_2210_08480.volumeFactorSum_first_col_rec`,
  `Papers.arxiv_2210_08480.volumeFactorSum_fin_one`,
  `Papers.arxiv_2210_08480.volumeFactorSum_self`: Theorem 2 recurrences and base cases
  (`\label{eq:e220215}`–`\label{eq:e220218}`).
- `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_diagonal_of_pos`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_of_conj_diagonal_pos`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_diagonal_of_neg`,
  `Papers.arxiv_2210_08480.errata_thm2_volumeReal_neg_eigenvalues_counterexample`: Theorem 2
  volume formulas, negative-eigenvalue repair, and counterexample.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{le:L22020101}`, `\label{eq:e220226}`:
  `Papers.arxiv_2210_08480.quasiVandermondeDet_ne_zero`,
  `Papers.arxiv_2210_08480.quasiVandermondeDet_pos`.
- `\label{th:t22020102}`, `\label{eq:e220214}`–`\label{eq:e220218}`,
  `\label{eq:e220267}`:
  `Papers.arxiv_2210_08480.volumeFactorSum_self`,
  `Papers.arxiv_2210_08480.volumeFactorSum_fin_one`,
  `Papers.arxiv_2210_08480.volumeFactorSum_rec`,
  `Papers.arxiv_2210_08480.volumeFactorSum_first_col_rec`,
  `Papers.arxiv_2210_08480.zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_pos`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_diagonal_of_pos`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_of_conj_diagonal_pos`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_diagonal_of_neg`,
  `Papers.arxiv_2210_08480.errata_thm2_neg_eigenvalues_counterexample`,
  `Papers.arxiv_2210_08480.errata_thm2_volumeReal_neg_eigenvalues_counterexample`.
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory

/-! ### 1. Lemma 1: Positivity of quasi-Vandermonde determinants -/

/-- A generalized polynomial `∑ j, c_j x^{k_j}` with strictly increasing exponents `k_j` that
vanishes at `n` distinct positive points `0 < λ_1 < ⋯ < λ_n` has all coefficients equal to zero
(proved by induction on `n` via Rolle's theorem). -/
private theorem eq_zero_of_sum_mul_pow_eq_zero :
    ∀ {n : ℕ} {lam : Fin n → ℝ} {k : Fin n → ℕ} {c : Fin n → ℝ},
      (∀ i, 0 < lam i) → StrictMono lam → StrictMono k →
      (∀ i : Fin n, ∑ j : Fin n, c j * lam i ^ k j = 0) → c = 0
  | 0, _, _, c, _, _, _, _ => funext fun j ↦ j.elim0
  | n + 1, lam, k, c, hlam_pos, hlam_mono, hk_mono, hsum => by
    let m : Fin n → ℕ := fun j ↦ k j.succ - k 0 - 1
    have hm_add : ∀ j : Fin n, m j + 1 = k j.succ - k 0 := fun j ↦ by
      have := hk_mono (Fin.succ_pos j); dsimp [m]; omega
    have hm_mono : StrictMono m := fun j₁ j₂ hlt ↦ by
      have := hk_mono (Fin.succ_pos j₁); have := hk_mono (Fin.succ_lt_succ_iff.mpr hlt)
      dsimp [m]; omega
    let g : ℝ → ℝ := fun x ↦ c 0 + ∑ j : Fin n, c j.succ * x ^ (m j + 1)
    have hmul_g : ∀ x : ℝ, x ^ k 0 * g x = ∑ j : Fin (n + 1), c j * x ^ k j := fun x ↦ by
      rw [Fin.sum_univ_succ]; dsimp [g]; rw [mul_add, Finset.mul_sum]; congr 1; · ring
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hm_add j, mul_left_comm (x ^ k 0), ← pow_add,
        Nat.add_sub_of_le (hk_mono.monotone (Fin.zero_le j.succ))]
    have hg_zero : ∀ i : Fin (n + 1), g (lam i) = 0 := fun i ↦ by
      have h1 : lam i ^ k 0 * g (lam i) = 0 := by rw [hmul_g, hsum i]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero (k 0) (ne_of_gt (hlam_pos i)))
    have hderiv_g : ∀ x : ℝ,
        HasDerivAt g (∑ j : Fin n, (c j.succ * ((m j + 1 : ℕ) : ℝ)) * x ^ m j) x := fun x ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ ∑ j : Fin n, c j.succ * x ^ (m j + 1))
          (∑ j : Fin n, (c j.succ * ((m j + 1 : ℕ) : ℝ)) * x ^ m j) x := by
        convert HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
          (hasDerivAt_pow (m j + 1) x).const_mul (c j.succ) using 1
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
      exact h1.const_add (c 0)
    have hcont_g : Continuous g :=
      Differentiable.continuous fun x ↦ (hderiv_g x).differentiableAt
    have hrolle : ∀ i : Fin n,
        ∃ x ∈ Set.Ioo (lam i.castSucc) (lam i.succ), deriv g x = 0 := fun i ↦
      exists_deriv_eq_zero (hlam_mono Fin.castSucc_lt_succ) hcont_g.continuousOn
        (by rw [hg_zero i.castSucc, hg_zero i.succ])
    choose ξ hξ_mem hξ_deriv using hrolle
    have hξ_pos : ∀ i : Fin n, 0 < ξ i := fun i ↦ lt_trans (hlam_pos i.castSucc) (hξ_mem i).1
    have hξ_mono : StrictMono ξ := fun i₁ i₂ hlt ↦
      lt_trans (lt_of_lt_of_le (hξ_mem i₁).2
        (hlam_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) (hξ_mem i₂).1
    have hξ_sum : ∀ i : Fin n,
        ∑ j : Fin n, (c j.succ * ((m j + 1 : ℕ) : ℝ)) * ξ i ^ m j = 0 := fun i ↦ by
      rw [← (hderiv_g (ξ i)).deriv, hξ_deriv i]
    have hc_succ_mul := eq_zero_of_sum_mul_pow_eq_zero hξ_pos hξ_mono hm_mono hξ_sum
    have hc_succ : ∀ j : Fin n, c j.succ = 0 := fun j ↦
      (mul_eq_zero.mp (congrFun hc_succ_mul j)).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m j)))
    have hc0 : c 0 = 0 := by
      have h0 := hg_zero 0; dsimp [g] at h0
      rwa [Finset.sum_eq_zero fun j _ ↦ by rw [hc_succ j, zero_mul], add_zero] at h0
    ext i; exact Fin.cases hc0 hc_succ i

/-- The quasi-Vandermonde determinant `quasiVandermondeDet lam k` is nonzero whenever `lam` is
strictly positive and strictly increasing and `k` is strictly increasing. -/
theorem quasiVandermondeDet_ne_zero {n : ℕ} {lam : Fin n → ℝ} {k : Fin n → ℕ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) (hk_mono : StrictMono k) :
    quasiVandermondeDet lam k ≠ 0 := by
  rw [quasiVandermondeDet_def]
  intro hdet; obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hc_ne (eq_zero_of_sum_mul_pow_eq_zero hlam_pos hlam_mono hk_mono fun i ↦ ?_)
  simpa [quasiVandermondeMatrix_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul i

/-- **Lemma 1**: For strictly increasing positive
eigenvalues `0 < λ_1 < ⋯ < λ_n` and strictly increasing exponents `0 ≤ k_1 < ⋯ < k_n`, the
quasi-Vandermonde determinant `F_{λ_1 ⋯ λ_n}^{k_1 ⋯ k_n}` is strictly positive. -/
theorem quasiVandermondeDet_pos :
    ∀ {n : ℕ} {lam : Fin n → ℝ} {k : Fin n → ℕ},
      (∀ i, 0 < lam i) → StrictMono lam → StrictMono k → 0 < quasiVandermondeDet lam k
  | 0, lam, k, _, _, _ => by simp
  | n + 1, lam, k, hlam_pos, hlam_mono, hk_mono => by
    let lam₀ : Fin n → ℝ := lam ∘ Fin.castSucc
    let k₀ : Fin n → ℕ := k ∘ Fin.castSucc
    have hlam₀_pos : ∀ i : Fin n, 0 < lam₀ i := fun i ↦ hlam_pos i.castSucc
    have hlam₀_mono : StrictMono lam₀ := hlam_mono.comp (fun _ _ h ↦ h)
    have hk₀_mono : StrictMono k₀ := hk_mono.comp (fun _ _ h ↦ h)
    have hd_pos : 0 < quasiVandermondeDet lam₀ k₀ :=
      quasiVandermondeDet_pos hlam₀_pos hlam₀_mono hk₀_mono
    let Φ : ℝ → ℝ := fun x ↦ quasiVandermondeDet (Fin.snoc lam₀ x) k
    have hΦ_last : Φ (lam (Fin.last n)) = quasiVandermondeDet lam k := by
      dsimp [Φ, lam₀]; congr 1; ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
    have hΦ_ne : ∀ x ≥ lam (Fin.last n), Φ x ≠ 0 := fun x hx ↦ by
      have hpos : ∀ i : Fin (n + 1), 0 < (Fin.snoc lam₀ x : Fin (n + 1) → ℝ) i := fun i ↦
        Fin.lastCases (by rw [Fin.snoc_last]; exact lt_of_lt_of_le (hlam_pos _) hx)
          (fun j ↦ by rw [Fin.snoc_castSucc]; exact hlam₀_pos j) i
      have hmono : StrictMono (Fin.snoc lam₀ x) := fun i j hij ↦ by
        induction i using Fin.lastCases with
        | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
        | cast i =>
          induction j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_lt_of_le (hlam_mono (Fin.castSucc_lt_last i)) hx
          | cast j =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hlam₀_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      exact quasiVandermondeDet_ne_zero hpos hmono hk_mono
    let cof : Fin (n + 1) → ℝ := fun j ↦ (-1 : ℝ) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
      (Matrix.of fun r c : Fin n ↦ lam₀ r ^ k (j.succAbove c)).det
    have hΦ_expand : ∀ x : ℝ, Φ x = (∑ j : Fin n, cof j.castSucc * x ^ k j.castSucc) +
        quasiVandermondeDet lam₀ k₀ * x ^ k (Fin.last n) := fun x ↦ by
      dsimp [Φ]; rw [quasiVandermondeDet_def, Matrix.det_succ_row _ (Fin.last n)]
      have hterm : ∀ j : Fin (n + 1), (-1 : ℝ) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
          quasiVandermondeMatrix (Fin.snoc lam₀ x) k (Fin.last n) j *
          ((quasiVandermondeMatrix (Fin.snoc lam₀ x) k).submatrix
            (Fin.last n).succAbove j.succAbove).det = cof j * x ^ k j := fun j ↦ by
        have hsub : (quasiVandermondeMatrix (Fin.snoc lam₀ x) k).submatrix
            (Fin.last n).succAbove j.succAbove =
            Matrix.of fun r c : Fin n ↦ lam₀ r ^ k (j.succAbove c) := by
          ext r c; simp [quasiVandermondeMatrix_apply, Fin.succAbove_last, Fin.snoc_castSucc]
        rw [hsub, quasiVandermondeMatrix_apply, Fin.snoc_last]; dsimp [cof]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fin.sum_univ_castSucc]; congr 2
      dsimp [cof, k₀]; rw [quasiVandermondeDet_def]
      have hpow : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hpow, one_mul]; congr 1; ext r c
      simp [quasiVandermondeMatrix_apply, Fin.succAbove_last]
    let d : ℝ := quasiVandermondeDet lam₀ k₀
    let S : ℝ := ∑ j : Fin n, |cof j.castSucc|
    let M : ℝ := max (lam (Fin.last n)) (max 1 ((S + 1) / d))
    have hM_ge_lam : lam (Fin.last n) ≤ M := le_max_left _ _
    have hM_ge_one : 1 ≤ M := le_trans (le_max_left 1 _) (le_max_right _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
    have hM_gt_S : S < d * M := by
      have h1 : (S + 1) / d ≤ M := le_trans (le_max_right 1 _) (le_max_right _ _)
      have h2 : S + 1 ≤ d * M := by rw [mul_comm]; exact (div_le_iff₀ hd_pos).mp h1
      linarith
    have hΦ_M_pos : 0 < Φ M := by
      rw [hΦ_expand M]
      have hsum_bound :
          (∑ j : Fin n, |cof j.castSucc| * M ^ k j.castSucc) * M ≤ S * M ^ k (Fin.last n) := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [← pow_succ]
        exact pow_le_pow_right₀ hM_ge_one (Nat.succ_le_of_lt (hk_mono (Fin.castSucc_lt_last j)))
      have hneg_bound :
          -(∑ j : Fin n, cof j.castSucc * M ^ k j.castSucc) ≤
            ∑ j : Fin n, |cof j.castSucc| * M ^ k j.castSucc := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [neg_mul_eq_neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg (le_of_lt hM_pos) _)
      have hstrict : (-(∑ j : Fin n, cof j.castSucc * M ^ k j.castSucc)) * M <
          (d * M ^ k (Fin.last n)) * M :=
        calc (-(∑ j : Fin n, cof j.castSucc * M ^ k j.castSucc)) * M
            ≤ (∑ j : Fin n, |cof j.castSucc| * M ^ k j.castSucc) * M :=
              mul_le_mul_of_nonneg_right hneg_bound (le_of_lt hM_pos)
          _ ≤ S * M ^ k (Fin.last n) := hsum_bound
          _ < (d * M) * M ^ k (Fin.last n) := mul_lt_mul_of_pos_right hM_gt_S (pow_pos hM_pos _)
          _ = (d * M ^ k (Fin.last n)) * M := by ring
      have := lt_of_mul_lt_mul_right hstrict (le_of_lt hM_pos); linarith
    have hcont_Φ : Continuous Φ := by rw [funext hΦ_expand]; fun_prop
    by_contra hnot_pos; push Not at hnot_pos; rw [← hΦ_last] at hnot_pos
    obtain ⟨x, hx_mem, hx_eq⟩ :=
      intermediate_value_Icc hM_ge_lam hcont_Φ.continuousOn ⟨hnot_pos, le_of_lt hΦ_M_pos⟩
    exact hΦ_ne x hx_mem.1 hx_eq

/-- When `n ≤ N` and `lam : Fin n → ℝ` is strictly positive and strictly increasing, the sum
`volumeFactorSum N lam` of quasi-Vandermonde determinants is strictly positive. -/
theorem volumeFactorSum_pos_of_strictMono {n N : ℕ} {lam : Fin n → ℝ}
    (hnN : n ≤ N) (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) :
    0 < volumeFactorSum N lam := by
  rw [volumeFactorSum_def]
  exact Finset.sum_pos
    (fun ι _ ↦ quasiVandermondeDet_pos hlam_pos hlam_mono (fun _ _ h ↦ ι.strictMono h))
    ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hnN⟩) (fun _ _ h ↦ h),
      Finset.mem_univ _⟩

/-- When `lam : Fin n → ℝ` is strictly positive and strictly increasing, the sum
`volumeFactorSum N lam` is always nonnegative. -/
theorem volumeFactorSum_nonneg_of_strictMono {n : ℕ} (N : ℕ) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) :
    0 ≤ volumeFactorSum N lam := by
  rw [volumeFactorSum_def]
  exact Finset.sum_nonneg fun ι _ ↦
    le_of_lt (quasiVandermondeDet_pos hlam_pos hlam_mono (fun _ _ h ↦ ι.strictMono h))

/-! ### 2. Theorem 2: Recurrences, base cases, and diagonal zonotope volume -/

/-- For the consecutive exponent tuple `k_j = j`, `quasiVandermondeDet` reduces to the classical
Vandermonde determinant `∏_{i < j} (λ_j - λ_i)`. -/
theorem quasiVandermondeDet_vandermonde {n : ℕ} (lam : Fin n → ℝ) :
    quasiVandermondeDet lam (fun j : Fin n ↦ (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (lam j - lam i) := by
  have hmat : quasiVandermondeMatrix lam (fun j : Fin n ↦ (j : ℕ)) = Matrix.vandermonde lam := by
    ext i j; simp [quasiVandermondeMatrix_apply, Matrix.vandermonde]
  rw [quasiVandermondeDet_def, hmat, Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl; ext j; simp

private lemma orderEmbedding_fin_le_val {n N : ℕ} (ι : Fin n ↪o Fin N) :
    ∀ (k : ℕ) (hk : k < n), k ≤ (ι ⟨k, hk⟩ : ℕ)
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have := orderEmbedding_fin_le_val ι k (Nat.lt_of_succ_lt hk)
    have : (ι ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) < (ι ⟨k + 1, hk⟩ : ℕ) :=
      ι.strictMono (Nat.lt_succ_self k)
    omega

private lemma orderEmbedding_fin_self_val_le {n : ℕ} (ι : Fin n ↪o Fin n) :
    ∀ (d k : ℕ) (hk : k < n), n - 1 - k = d → (ι ⟨k, hk⟩ : ℕ) ≤ k
  | 0, k, hk, _ => by have := (ι ⟨k, hk⟩).2; omega
  | d + 1, k, hk, _ => by
    have hk1 : k + 1 < n := by omega
    have := orderEmbedding_fin_self_val_le ι d (k + 1) hk1 (by omega)
    have : (ι ⟨k, hk⟩ : ℕ) < (ι ⟨k + 1, hk1⟩ : ℕ) := ι.strictMono (Nat.lt_succ_self k)
    omega

private lemma orderEmbedding_fin_self_eq_refl {n : ℕ} (ι : Fin n ↪o Fin n) :
    ι = (OrderIso.refl (Fin n)).toOrderEmbedding := by
  ext j
  exact le_antisymm (orderEmbedding_fin_self_val_le ι (n - 1 - j.1) j.1 j.2 rfl)
    (orderEmbedding_fin_le_val ι j.1 j.2)

/-- When `N = n`, `volumeFactorSum n lam` has a single term (the standard Vandermonde determinant)
and equals `∏_{i < j} (λ_j - λ_i)`. -/
theorem volumeFactorSum_self {n : ℕ} (lam : Fin n → ℝ) :
    volumeFactorSum n lam =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (lam j - lam i) := by
  rw [volumeFactorSum_def]
  have huniv : (Finset.univ : Finset (Fin n ↪o Fin n)) =
      {(OrderIso.refl (Fin n)).toOrderEmbedding} := by
    ext ι; simp [orderEmbedding_fin_self_eq_refl ι]
  rw [huniv, Finset.sum_singleton]; exact quasiVandermondeDet_vandermonde lam

/-- When `N < n`, there are no strictly increasing `n`-tuples in `Fin N`, so
`volumeFactorSum N lam = 0`. -/
theorem volumeFactorSum_lt_eq_zero {n N : ℕ} (hN : N < n) (lam : Fin n → ℝ) :
    volumeFactorSum N lam = 0 := by
  rw [volumeFactorSum_def]; refine Finset.sum_eq_zero fun ι _ ↦ ?_
  have := orderEmbedding_fin_le_val ι N hN; have := (ι ⟨N, hN⟩).2; omega

/-- For `n > 0`, `volumeFactorSum 0 lam = 0`. -/
theorem volumeFactorSum_zero_right {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    volumeFactorSum 0 lam = 0 := by
  exact volumeFactorSum_lt_eq_zero hn lam

/-- For `n = 0`, `volumeFactorSum N lam = 1`. -/
@[simp]
theorem volumeFactorSum_fin_zero (N : ℕ) (lam : Fin 0 → ℝ) : volumeFactorSum N lam = 1 := by
  rw [volumeFactorSum_def]
  let ι₀ : Fin 0 ↪o Fin N := ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun {i} ↦ i.elim0⟩
  have huniv : (Finset.univ : Finset (Fin 0 ↪o Fin N)) = {ι₀} := by
    ext ι; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact i.elim0
  rw [huniv, Finset.sum_singleton, quasiVandermondeDet_def]; simp

/-- One-dimensional geometric series formula: for `λ_0 ≠ 1`,
`V_N^{λ_0} = (1 - λ_0^N) / (1 - λ_0)`. -/
theorem volumeFactorSum_fin_one (N : ℕ) (lam₀ : ℝ) (h : lam₀ ≠ 1) :
    volumeFactorSum N ![lam₀] = (1 - lam₀ ^ N) / (1 - lam₀) := by
  rw [volumeFactorSum_def]
  let toEmb : Fin N → (Fin 1 ↪o Fin N) := fun k ↦
    OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ k) (fun i j hij ↦ by omega)
  have hbij : ∑ ι : Fin 1 ↪o Fin N, quasiVandermondeDet ![lam₀] (fun j ↦ (ι j : ℕ)) =
      ∑ k : Fin N, lam₀ ^ (k : ℕ) :=
    Finset.sum_bij (fun ι _ ↦ ι 0) (fun _ _ ↦ Finset.mem_univ _)
      (fun ι₁ _ ι₂ _ h0 ↦ by ext i; rw [Fin.eq_zero i]; exact congrArg Fin.val h0)
      (fun k _ ↦ ⟨toEmb k, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ by simp [quasiVandermondeDet_def, quasiVandermondeMatrix_apply])
  rw [hbij, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ lam₀ ^ k), geom_sum_eq h,
    div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr h.symm)]
  ring

/-- Shifting all exponents by `+ 1` multiplies `quasiVandermondeDet lam e` by
`upsilonProd lam Finset.univ = ∏ i, lam i`. -/
theorem quasiVandermondeDet_add_one {n : ℕ} (lam : Fin n → ℝ) (e : Fin n → ℕ) :
    quasiVandermondeDet lam (fun j ↦ e j + 1) =
      upsilonProd lam Finset.univ * quasiVandermondeDet lam e := by
  have hmat : quasiVandermondeMatrix lam (fun j ↦ e j + 1) =
      Matrix.diagonal lam * quasiVandermondeMatrix lam e := by
    ext i j; simp [quasiVandermondeMatrix_apply, Matrix.diagonal_mul, pow_succ']
  rw [quasiVandermondeDet_def, quasiVandermondeDet_def, hmat, Matrix.det_mul,
    Matrix.det_diagonal, upsilonProd_def]

private def castSuccOrderEmb {m N : ℕ} (ι₀ : Fin m ↪o Fin N) : Fin m ↪o Fin (N + 1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ (ι₀ j).castSucc)
    (fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (ι₀.strictMono hij))

@[simp]
private lemma castSuccOrderEmb_apply {m N : ℕ} (ι₀ : Fin m ↪o Fin N) (j : Fin m) :
    castSuccOrderEmb ι₀ j = (ι₀ j).castSucc := rfl

private def succOrderEmb {m k : ℕ} (ι₀ : Fin m ↪o Fin k) : Fin m ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ (ι₀ j).succ)
    (fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr (ι₀.strictMono hij))

@[simp]
private lemma succOrderEmb_apply {m k : ℕ} (ι₀ : Fin m ↪o Fin k) (j : Fin m) :
    succOrderEmb ι₀ j = (ι₀ j).succ := rfl

private def snocOrderEmb {m N : ℕ} (ι₀ : Fin m ↪o Fin N) : Fin (m + 1) ↪o Fin (N + 1) :=
  OrderEmbedding.ofStrictMono (Fin.lastCases (Fin.last N) (fun j : Fin m ↦ (ι₀ j).castSucc))
    (fun i j hij ↦ by
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
          exact Fin.castSucc_lt_last (ι₀ i)
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (ι₀.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)))

@[simp]
private lemma snocOrderEmb_last {m N : ℕ} (ι₀ : Fin m ↪o Fin N) :
    snocOrderEmb ι₀ (Fin.last m) = Fin.last N := by
  change Fin.lastCases (Fin.last N) (fun j : Fin m ↦ (ι₀ j).castSucc) (Fin.last m) = Fin.last N
  exact Fin.lastCases_last

@[simp]
private lemma snocOrderEmb_castSucc {m N : ℕ} (ι₀ : Fin m ↪o Fin N) (j : Fin m) :
    snocOrderEmb ι₀ j.castSucc = (ι₀ j).castSucc := by
  change Fin.lastCases (Fin.last N) (fun i : Fin m ↦ (ι₀ i).castSucc) j.castSucc =
    (ι₀ j).castSucc
  exact Fin.lastCases_castSucc j

private def consOrderEmb {m k : ℕ} (ι₀ : Fin m ↪o Fin k) : Fin (m + 1) ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 (fun j : Fin m ↦ (ι₀ j).succ))
    (fun i j hij ↦ by
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact False.elim (lt_irrefl 0 hij)
        | succ j => simp only [Fin.cases_zero, Fin.cases_succ]; exact Fin.succ_pos (ι₀ j)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
        | succ j =>
          simp only [Fin.cases_succ]
          exact Fin.succ_lt_succ_iff.mpr (ι₀.strictMono (Fin.succ_lt_succ_iff.mp hij)))

@[simp]
private lemma consOrderEmb_zero {m k : ℕ} (ι₀ : Fin m ↪o Fin k) : consOrderEmb ι₀ 0 = 0 := rfl

@[simp]
private lemma consOrderEmb_succ {m k : ℕ} (ι₀ : Fin m ↪o Fin k) (j : Fin m) :
    consOrderEmb ι₀ j.succ = (ι₀ j).succ := rfl

/-- Last-column recurrence for `volumeFactorSum`:
`V_{N+1}^{λ_1 ⋯ λ_{m+1}} = V_N^{λ_1 ⋯ λ_{m+1}} +
  ∑_{j=1}^{m+1} (-1)^{m+1+j} λ_j^N V_N^{λ \setminus λ_j}`. -/
theorem volumeFactorSum_rec {m N : ℕ} (lam : Fin (m + 1) → ℝ) :
    volumeFactorSum (N + 1) lam =
      volumeFactorSum N lam +
        ∑ j : Fin (m + 1),
          (-1 : ℝ) ^ ((m + 1) + ((j : ℕ) + 1)) * lam j ^ N *
            volumeFactorSum N (lam ∘ j.succAbove) := by
  rw [volumeFactorSum_def (N + 1) lam,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ι : Fin (m + 1) ↪o Fin (N + 1) ↦ ι (Fin.last m) ≠ Fin.last N)]
  congr 1
  · rw [volumeFactorSum_def N lam]
    refine (Finset.sum_bij (fun (ι₀ : Fin (m + 1) ↪o Fin N) _ ↦ castSuccOrderEmb ι₀)
      (fun ι₀ _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, castSuccOrderEmb_apply]
        exact ne_of_lt (Fin.castSucc_lt_last (ι₀ (Fin.last m))))
      (fun ι₁ _ ι₂ _ h ↦ by
        ext j
        exact congrArg Fin.val (Fin.castSucc_inj.mp (congrFun (congrArg DFunLike.coe h) j)))
      (fun ι hι ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
    have hlt : ∀ j : Fin (m + 1), (ι j : ℕ) < N := fun j ↦ by
      have h1 : ι j ≤ ι (Fin.last m) := ι.monotone (Fin.le_last j)
      have h2 : ι (Fin.last m) < Fin.last N := lt_of_le_of_ne (Fin.le_last _) hι
      exact lt_of_le_of_lt h1 h2
    exact ⟨OrderEmbedding.ofStrictMono (fun j ↦ ⟨(ι j : ℕ), hlt j⟩)
      (fun _ _ hij ↦ ι.strictMono hij), Finset.mem_univ _, by ext j; rfl⟩
  · simp only [Classical.not_not]
    have hbij : ∑ ι ∈ Finset.univ.filter
          (fun ι : Fin (m + 1) ↪o Fin (N + 1) ↦ ι (Fin.last m) = Fin.last N),
        quasiVandermondeDet lam (fun j ↦ (ι j : ℕ)) =
        ∑ ι₀ : Fin m ↪o Fin N, quasiVandermondeDet lam (fun j ↦ (snocOrderEmb ι₀ j : ℕ)) := by
      refine (Finset.sum_bij (fun (ι₀ : Fin m ↪o Fin N) _ ↦ snocOrderEmb ι₀) (fun _ _ ↦ by simp)
        (fun ι₁ _ ι₂ _ h ↦ by
          ext j; simpa using congrArg Fin.val (congrFun (congrArg DFunLike.coe h) j.castSucc))
        (fun ι hι ↦ ?_) (fun _ _ ↦ rfl)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
      have hlt : ∀ j : Fin m, (ι j.castSucc : ℕ) < N := fun j ↦ by
        have h1 : ι j.castSucc < ι (Fin.last m) := ι.strictMono (Fin.castSucc_lt_last j)
        rwa [hι] at h1
      refine ⟨OrderEmbedding.ofStrictMono (fun j ↦ ⟨(ι j.castSucc : ℕ), hlt j⟩)
        (fun _ _ hij ↦ ι.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)),
        Finset.mem_univ _, ?_⟩
      ext j
      exact Fin.lastCases (by simp [hι]) (fun j ↦ by rw [snocOrderEmb_castSucc]; rfl) j
    rw [hbij]
    have hexpand : ∀ ι₀ : Fin m ↪o Fin N,
        quasiVandermondeDet lam (fun c ↦ (snocOrderEmb ι₀ c : ℕ)) =
          ∑ j : Fin (m + 1), (-1 : ℝ) ^ ((m + 1) + ((j : ℕ) + 1)) * lam j ^ N *
            quasiVandermondeDet (lam ∘ j.succAbove) (fun c ↦ (ι₀ c : ℕ)) := fun ι₀ ↦ by
      rw [quasiVandermondeDet_def, Matrix.det_succ_column _ (Fin.last m)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsign : (-1 : ℝ) ^ ((j : ℕ) + (Fin.last m : ℕ)) =
          (-1 : ℝ) ^ ((m + 1) + ((j : ℕ) + 1)) := by
        rw [show (m + 1) + ((j : ℕ) + 1) = ((j : ℕ) + (Fin.last m : ℕ)) + 2 by
          simp only [Fin.val_last]; omega,
          pow_add (a := (-1 : ℝ)) ((j : ℕ) + (Fin.last m : ℕ)) 2]; ring
      have hentry : quasiVandermondeMatrix lam (fun c ↦ (snocOrderEmb ι₀ c : ℕ)) j (Fin.last m) =
          lam j ^ N := by simp [quasiVandermondeMatrix_apply]
      have hsub : (quasiVandermondeMatrix lam (fun c ↦ (snocOrderEmb ι₀ c : ℕ))).submatrix
          j.succAbove (Fin.last m).succAbove =
          quasiVandermondeMatrix (lam ∘ j.succAbove) (fun c ↦ (ι₀ c : ℕ)) := by
        ext r c; simp [quasiVandermondeMatrix_apply, Fin.succAbove_last]
      rw [hsign, hentry, hsub, quasiVandermondeDet_def]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum, volumeFactorSum_def]

/-- First-column recurrence for `volumeFactorSum`:
`V_{k+1}^{λ_1 ⋯ λ_{m+1}} = Υ_{m+1} V_k^{λ_1 ⋯ λ_{m+1}} +
  ∑_{q=1}^{m+1} (-1)^{1+q} Υ_{(m+1) \setminus q} V_k^{λ \setminus λ_q}`. -/
theorem volumeFactorSum_first_col_rec {m : ℕ} (k : ℕ) (lam : Fin (m + 1) → ℝ) :
    volumeFactorSum (k + 1) lam =
      upsilonProd lam Finset.univ * volumeFactorSum k lam +
        ∑ q : Fin (m + 1), (-1 : ℝ) ^ ((q : ℕ) + 2) * upsilonProd lam (Finset.univ.erase q) *
          volumeFactorSum k (lam ∘ q.succAbove) := by
  rw [volumeFactorSum_def (k + 1) lam,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ι : Fin (m + 1) ↪o Fin (k + 1) ↦ ι 0 ≠ 0)]
  congr 1
  · rw [volumeFactorSum_def k lam, Finset.mul_sum]
    refine (Finset.sum_bij (fun (ι₀ : Fin (m + 1) ↪o Fin k) _ ↦ succOrderEmb ι₀)
      (fun ι₀ _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, succOrderEmb_apply]
        exact Fin.succ_ne_zero (ι₀ 0))
      (fun ι₁ _ ι₂ _ h ↦ by
        ext j; exact congrArg Fin.val (Fin.succ_inj.mp (congrFun (congrArg DFunLike.coe h) j)))
      (fun ι hι ↦ ?_)
      (fun ι₀ _ ↦ (quasiVandermondeDet_add_one lam (fun j ↦ (ι₀ j : ℕ))).symm)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
    have hpos : ∀ j : Fin (m + 1), 0 < (ι j : ℕ) := fun j ↦
      lt_of_lt_of_le (Nat.pos_of_ne_zero (fun h ↦ hι (Fin.ext h))) (ι.monotone (Fin.zero_le j))
    refine ⟨OrderEmbedding.ofStrictMono
      (fun j ↦ ⟨(ι j : ℕ) - 1, by have := (ι j).2; have := hpos j; omega⟩)
      (fun i j hij ↦ by
        have : (ι i : ℕ) < (ι j : ℕ) := ι.strictMono hij; have := hpos i
        change (ι i : ℕ) - 1 < (ι j : ℕ) - 1; omega), Finset.mem_univ _, ?_⟩
    ext j; change (ι j : ℕ) - 1 + 1 = (ι j : ℕ); have := hpos j; omega
  · simp only [Classical.not_not]
    have hbij : ∑ ι ∈ Finset.univ.filter (fun ι : Fin (m + 1) ↪o Fin (k + 1) ↦ ι 0 = 0),
        quasiVandermondeDet lam (fun j ↦ (ι j : ℕ)) =
        ∑ ι₀ : Fin m ↪o Fin k, quasiVandermondeDet lam (fun j ↦ (consOrderEmb ι₀ j : ℕ)) := by
      refine (Finset.sum_bij (fun (ι₀ : Fin m ↪o Fin k) _ ↦ consOrderEmb ι₀) (fun _ _ ↦ by simp)
        (fun ι₁ _ ι₂ _ h ↦ by
          ext j; simpa using congrArg Fin.val (congrFun (congrArg DFunLike.coe h) j.succ))
        (fun ι hι ↦ ?_) (fun _ _ ↦ rfl)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
      have hpos : ∀ j : Fin m, 0 < (ι j.succ : ℕ) := fun j ↦ by
        have h1 : ι 0 < ι j.succ := ι.strictMono (Fin.succ_pos j); rwa [hι] at h1
      refine ⟨OrderEmbedding.ofStrictMono
        (fun j ↦ ⟨(ι j.succ : ℕ) - 1, by have := (ι j.succ).2; have := hpos j; omega⟩)
        (fun i j hij ↦ by
          have : (ι i.succ : ℕ) < (ι j.succ : ℕ) := ι.strictMono (Fin.succ_lt_succ_iff.mpr hij)
          have := hpos i; change (ι i.succ : ℕ) - 1 < (ι j.succ : ℕ) - 1; omega),
        Finset.mem_univ _, ?_⟩
      ext j; refine Fin.cases (by simp [hι]) (fun j ↦ ?_) j
      change (ι j.succ : ℕ) - 1 + 1 = (ι j.succ : ℕ); have := hpos j; omega
    rw [hbij]
    have hexpand : ∀ ι₀ : Fin m ↪o Fin k,
        quasiVandermondeDet lam (fun c ↦ (consOrderEmb ι₀ c : ℕ)) =
          ∑ q : Fin (m + 1), (-1 : ℝ) ^ ((q : ℕ) + 2) * upsilonProd lam (Finset.univ.erase q) *
            quasiVandermondeDet (lam ∘ q.succAbove) (fun c ↦ (ι₀ c : ℕ)) := fun ι₀ ↦ by
      rw [quasiVandermondeDet_def, Matrix.det_succ_column _ 0]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsign : (-1 : ℝ) ^ ((q : ℕ) + (0 : Fin (m + 1)).1) = (-1 : ℝ) ^ ((q : ℕ) + 2) := by
        rw [Fin.val_zero, add_zero, pow_add]; ring
      have hentry : quasiVandermondeMatrix lam (fun c ↦ (consOrderEmb ι₀ c : ℕ)) q 0 = 1 := by
        simp [quasiVandermondeMatrix_apply]
      have hsub : (quasiVandermondeMatrix lam (fun c ↦ (consOrderEmb ι₀ c : ℕ))).submatrix
          q.succAbove (0 : Fin (m + 1)).succAbove =
          quasiVandermondeMatrix (lam ∘ q.succAbove) (fun c ↦ (ι₀ c : ℕ) + 1) := by
        ext r c; simp [quasiVandermondeMatrix_apply]
      have hupsilon : upsilonProd (lam ∘ q.succAbove) Finset.univ =
          upsilonProd lam (Finset.univ.erase q) := by
        simp only [upsilonProd_def, Function.comp_apply]
        refine Finset.prod_bij (fun (i : Fin m) _ ↦ q.succAbove i)
          (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne q i, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
        exact ⟨i, Finset.mem_univ _, rfl⟩
      rw [hsign, hentry, mul_one, hsub, ← quasiVandermondeDet_def,
        quasiVandermondeDet_add_one, hupsilon, mul_assoc]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.mul_sum, volumeFactorSum_def]

/-- Each `n × n` column submatrix of
`singleInputControllabilityMatrix (Matrix.diagonal lam) beta N` has determinant
`(∏ i, beta i) * quasiVandermondeDet lam (fun j ↦ (ι j : ℕ))`. -/
theorem det_submatrix_singleInputControllabilityMatrix_diagonal {n N : ℕ}
    (lam beta : Fin n → ℝ) (ι : Fin n ↪o Fin N) :
    ((singleInputControllabilityMatrix (Matrix.diagonal lam) beta N).submatrix id ι).det =
      (∏ i : Fin n, beta i) * quasiVandermondeDet lam (fun j ↦ (ι j : ℕ)) := by
  have hsub :
      (singleInputControllabilityMatrix (Matrix.diagonal lam) beta N).submatrix id ι =
        Matrix.diagonal beta * quasiVandermondeMatrix lam (fun j ↦ (ι j : ℕ)) := by
    ext i j
    simp [singleInputControllabilityMatrix_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
      Matrix.diagonal_mul, quasiVandermondeMatrix_apply, mul_comm]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, quasiVandermondeDet_def]

/-- **Theorem 2 determinant sum formula for strictly increasing positive eigenvalues**: for a
diagonal system matrix `Matrix.diagonal lam`
with `0 < λ_1 < ⋯ < λ_n`, the submatrix determinant sum `zonotopeDetSum` of the single-input
controllability matrix equals `|∏ i, β_i| * volumeFactorSum N lam`. -/
theorem zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_strictMono
    {n : ℕ} {lam : Fin n → ℝ} (beta : Fin n → ℝ) (N : ℕ)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) :
    zonotopeDetSum (singleInputControllabilityMatrix (Matrix.diagonal lam) beta N) =
      |∏ i : Fin n, beta i| * volumeFactorSum N lam := by
  rw [zonotopeDetSum_def, volumeFactorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [det_submatrix_singleInputControllabilityMatrix_diagonal, abs_mul,
    abs_of_pos (quasiVandermondeDet_pos hlam_pos hlam_mono (fun _ _ h ↦ ι.strictMono h))]

/-- **Theorem 2 determinant sum formula for arbitrary distinct positive eigenvalues**: for any
injective positive eigenvalue tuple
`lam : Fin n → ℝ`, the submatrix determinant sum `zonotopeDetSum` of the diagonal single-input
controllability matrix equals `|∏ i, β_i| * |volumeFactorSum N lam|`. -/
theorem zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_pos
    {n : ℕ} {lam : Fin n → ℝ} (beta : Fin n → ℝ) (N : ℕ)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_inj : Function.Injective lam) :
    zonotopeDetSum (singleInputControllabilityMatrix (Matrix.diagonal lam) beta N) =
      |∏ i : Fin n, beta i| * |volumeFactorSum N lam| := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort lam
  have hσ_pos : ∀ i : Fin n, 0 < (lam ∘ σ) i := fun i ↦ hlam_pos (σ i)
  have hσ_mono : StrictMono (lam ∘ σ) :=
    (Tuple.monotone_sort lam).strictMono_of_injective (hlam_inj.comp σ.injective)
  have hdet_perm : ∀ ι : Fin n ↪o Fin N,
      quasiVandermondeDet (lam ∘ σ) (fun j ↦ (ι j : ℕ)) =
        (Equiv.Perm.sign σ : ℝ) * quasiVandermondeDet lam (fun j ↦ (ι j : ℕ)) := fun ι ↦ by
    have hmat : quasiVandermondeMatrix (lam ∘ σ) (fun j ↦ (ι j : ℕ)) =
        (quasiVandermondeMatrix lam (fun j ↦ (ι j : ℕ))).submatrix σ id := by
      ext i j; simp [quasiVandermondeMatrix_apply]
    rw [quasiVandermondeDet_def, quasiVandermondeDet_def, hmat, Matrix.det_permute]
  have hsum_perm :
      volumeFactorSum N (lam ∘ σ) = (Equiv.Perm.sign σ : ℝ) * volumeFactorSum N lam := by
    rw [volumeFactorSum_def, volumeFactorSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι _ ↦ hdet_perm ι
  have habs_sign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have habs_sum : |volumeFactorSum N lam| = volumeFactorSum N (lam ∘ σ) := by
    rw [← abs_of_nonneg (volumeFactorSum_nonneg_of_strictMono N hσ_pos hσ_mono),
      hsum_perm, abs_mul, habs_sign, one_mul]
  rw [habs_sum, zonotopeDetSum_def, volumeFactorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [det_submatrix_singleInputControllabilityMatrix_diagonal, abs_mul,
    ← abs_of_pos (quasiVandermondeDet_pos hσ_pos hσ_mono (fun _ _ h ↦ ι.strictMono h)),
    hdet_perm ι, abs_mul, habs_sign, one_mul]

/-- **Theorem 2 Lebesgue volume formula for diagonal positive eigenvalues**: for any injective
positive eigenvalue tuple
`lam : Fin n → ℝ`, the `n`-dimensional Lebesgue volume of
`singleInputReachableRegion (Matrix.diagonal lam) beta N` equals
`2 ^ n * |∏ i, beta i| * |volumeFactorSum N lam|`. -/
theorem volumeReal_singleInputReachableRegion_diagonal_of_pos
    {n : ℕ} {lam : Fin n → ℝ} (beta : Fin n → ℝ) (N : ℕ)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_inj : Function.Injective lam) :
    volume.real (singleInputReachableRegion (Matrix.diagonal lam) beta N) =
      2 ^ n * |∏ i : Fin n, beta i| * |volumeFactorSum N lam| := by
  rw [volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum,
    zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_pos beta N hlam_pos hlam_inj,
    mul_assoc]

/-- **Theorem 2 Lebesgue volume formula under diagonalization** (`\label{eq:e220211}`–
`\label{eq:e220214}`): when `W * A * W⁻¹ = Matrix.diagonal lam` with `IsUnit W.det` and distinct
positive eigenvalues `lam`, `volume.real (singleInputReachableRegion A b N)` equals
`2 ^ n * |(W⁻¹).det| * |∏ i, (W *ᵥ b) i| * |volumeFactorSum N lam|`. -/
theorem volumeReal_singleInputReachableRegion_of_conj_diagonal_pos
    {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ) (N : ℕ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_inj : Function.Injective lam) :
    volume.real (singleInputReachableRegion A b N) =
      2 ^ n * |(W⁻¹).det| * |∏ i : Fin n, (W *ᵥ b) i| * |volumeFactorSum N lam| := by
  rw [volumeReal_singleInputReachableRegion_of_conj W A b N hW, hdiag,
    volumeReal_singleInputReachableRegion_diagonal_of_pos (W *ᵥ b) N hlam_pos hlam_inj]
  ring

private lemma abs_quasiVandermondeDet_neg {n : ℕ} (lam : Fin n → ℝ) (k : Fin n → ℕ) :
    |quasiVandermondeDet (-lam) k| = |quasiVandermondeDet lam k| := by
  have hmat : quasiVandermondeMatrix (-lam) k =
      quasiVandermondeMatrix lam k * Matrix.diagonal (fun j ↦ (-1 : ℝ) ^ k j) := by
    ext i j
    rw [quasiVandermondeMatrix_apply, Matrix.mul_diagonal, quasiVandermondeMatrix_apply,
      Pi.neg_apply, neg_pow]
    ring
  have habs_diag : |(Matrix.diagonal (fun j ↦ (-1 : ℝ) ^ k j)).det| = 1 := by
    rw [Matrix.det_diagonal, Finset.abs_prod]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  rw [quasiVandermondeDet_def, quasiVandermondeDet_def, hmat, Matrix.det_mul, abs_mul,
    habs_diag, mul_one]

/-- **Repaired Theorem 2 determinant sum formula for distinct negative eigenvalues**: when
`lam : Fin n → ℝ` is injective and strictly negative (`∀ i, lam i < 0`), individual submatrix
determinants alternate in sign as `(-1)^{∑ j, k_j}` and do not share a uniform sign across
`Fin n ↪o Fin N`; replacing `lam` by `fun i ↦ |lam i|` restores positivity and yields
`zonotopeDetSum = |∏ i, beta i| * |volumeFactorSum N (fun i ↦ |lam i|)|`. -/
theorem zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_neg
    {n : ℕ} {lam : Fin n → ℝ} (beta : Fin n → ℝ) (N : ℕ)
    (hlam_neg : ∀ i, lam i < 0) (hlam_inj : Function.Injective lam) :
    zonotopeDetSum (singleInputControllabilityMatrix (Matrix.diagonal lam) beta N) =
      |∏ i : Fin n, beta i| * |volumeFactorSum N (fun i ↦ |lam i|)| := by
  have habs_eq : (fun i ↦ |lam i|) = -lam := by
    ext i; exact abs_of_neg (hlam_neg i)
  have hpos : ∀ i, 0 < (-lam) i := fun i ↦ neg_pos.mpr (hlam_neg i)
  have hinj : Function.Injective (-lam) := fun i j hij ↦ hlam_inj (neg_inj.mp hij)
  rw [habs_eq,
    ← zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_pos beta N hpos hinj,
    zonotopeDetSum_def, zonotopeDetSum_def]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [det_submatrix_singleInputControllabilityMatrix_diagonal,
    det_submatrix_singleInputControllabilityMatrix_diagonal, abs_mul, abs_mul,
    abs_quasiVandermondeDet_neg]

/-- **Repaired Theorem 2 Lebesgue volume formula for distinct negative eigenvalues**: for any
injective negative eigenvalue tuple `lam : Fin n → ℝ`,
`volume.real (singleInputReachableRegion (Matrix.diagonal lam) beta N) =
  2 ^ n * |∏ i, beta i| * |volumeFactorSum N (fun i ↦ |lam i|)|`. -/
theorem volumeReal_singleInputReachableRegion_diagonal_of_neg
    {n : ℕ} {lam : Fin n → ℝ} (beta : Fin n → ℝ) (N : ℕ)
    (hlam_neg : ∀ i, lam i < 0) (hlam_inj : Function.Injective lam) :
    volume.real (singleInputReachableRegion (Matrix.diagonal lam) beta N) =
      2 ^ n * |∏ i : Fin n, beta i| * |volumeFactorSum N (fun i ↦ |lam i|)| := by
  rw [volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum,
    zonotopeDetSum_singleInputControllabilityMatrix_diagonal_of_neg beta N hlam_neg hlam_inj,
    mul_assoc]

/-- **Counterexample to Theorem 2 for negative eigenvalues when `N > n`**:
for `λ = (-2, -1)`, `β = (1, 1)`, and `N = 3 > n = 2`, the submatrix determinant sum is
`|1| + |-3| + |2| = 6`, whereas `|V_3^{-2, -1}| = |1 + (-3) + 2| = 0`. -/
theorem errata_thm2_neg_eigenvalues_counterexample :
    zonotopeDetSum
        (singleInputControllabilityMatrix (Matrix.diagonal ![-2, -1]) ![1, 1] 3) = 6 ∧
      |volumeFactorSum 3 (![-2, -1] : Fin 2 → ℝ)| = 0 := by
  classical
  have hv2 : volumeFactorSum 2 (![-2, -1] : Fin 2 → ℝ) = 1 := by
    rw [volumeFactorSum_self, Fin.prod_univ_two]
    have h0 : (Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j)) = {1} := by decide
    have h1 : (Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j)) = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty]; norm_num
  have hv3 : volumeFactorSum 3 (![-2, -1] : Fin 2 → ℝ) = 0 := by
    rw [volumeFactorSum_rec (![-2, -1] : Fin 2 → ℝ), hv2, Fin.sum_univ_two]
    have hsub0 : (![-2, -1] : Fin 2 → ℝ) ∘ (0 : Fin 2).succAbove = ![-1] := by
      ext i; fin_cases i; rfl
    have hsub1 : (![-2, -1] : Fin 2 → ℝ) ∘ (1 : Fin 2).succAbove = ![-2] := by
      ext i; fin_cases i; rfl
    rw [hsub0, hsub1, volumeFactorSum_fin_one 2 (-1) (by norm_num),
      volumeFactorSum_fin_one 2 (-2) (by norm_num)]; norm_num
  refine ⟨?_, by rw [hv3, abs_zero]⟩
  rw [zonotopeDetSum_def]
  let ι₀₁ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide)
  let ι₀₂ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide)
  let ι₁₂ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![1, 2]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide)
  have huniv : (Finset.univ : Finset (Fin 2 ↪o Fin 3)) = {ι₀₁, ι₀₂, ι₁₂} := by
    ext ι; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : (ι 0 : ℕ) < (ι 1 : ℕ) := ι.strictMono (by decide)
    have hv0 : (ι 0 : ℕ) < 3 := (ι 0).2; have hv1 : (ι 1 : ℕ) < 3 := (ι 1).2
    have hcases : ((ι 0 : ℕ) = 0 ∧ (ι 1 : ℕ) = 1) ∨ ((ι 0 : ℕ) = 0 ∧ (ι 1 : ℕ) = 2) ∨
        ((ι 0 : ℕ) = 1 ∧ (ι 1 : ℕ) = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> [exact h0; exact h1]
    · right; left; ext i; fin_cases i <;> [exact h0; exact h1]
    · right; right; ext i; fin_cases i <;> [exact h0; exact h1]
  have hne01_02 : ι₀₁ ≠ ι₀₂ := fun h ↦ by
    have h1 := congrArg Fin.val (congrFun (congrArg DFunLike.coe h) (1 : Fin 2))
    revert h1; decide
  have hne01_12 : ι₀₁ ≠ ι₁₂ := fun h ↦ by
    have h0 := congrArg Fin.val (congrFun (congrArg DFunLike.coe h) (0 : Fin 2))
    revert h0; decide
  have hne02_12 : ι₀₂ ≠ ι₁₂ := fun h ↦ by
    have h0 := congrArg Fin.val (congrFun (congrArg DFunLike.coe h) (0 : Fin 2))
    revert h0; decide
  rw [huniv, Finset.sum_insert (by simp [hne01_02, hne01_12]),
    Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
  simp only [det_submatrix_singleInputControllabilityMatrix_diagonal, Fin.prod_univ_two,
    quasiVandermondeDet_def, Matrix.det_fin_two, quasiVandermondeMatrix_apply]
  change (|(1 : ℝ) * 1 * ((-2) ^ (0 : ℕ) * (-1) ^ (1 : ℕ) - (-2) ^ (1 : ℕ) * (-1) ^ (0 : ℕ))| +
    (|(1 : ℝ) * 1 * ((-2) ^ (0 : ℕ) * (-1) ^ (2 : ℕ) - (-2) ^ (2 : ℕ) * (-1) ^ (0 : ℕ))| +
     |(1 : ℝ) * 1 * ((-2) ^ (1 : ℕ) * (-1) ^ (2 : ℕ) - (-2) ^ (2 : ℕ) * (-1) ^ (1 : ℕ))|)) = 6
  norm_num

/-- **Lebesgue volume counterexample to Theorem 2 for negative eigenvalues**:
for `Λ = diag(-2, -1)`, `β = (1, 1)`, and `N = 3`, `volume.real (R_3^d(Λ, β)) = 24`, whereas the
unrepaired RHS `2^2 * |∏ β_i| * |V_3^{-2, -1}|` of `\label{eq:e220214}` evaluates to `0`. -/
theorem errata_thm2_volumeReal_neg_eigenvalues_counterexample :
    volume.real (singleInputReachableRegion (Matrix.diagonal ![-2, -1]) ![1, 1] 3) = 24 ∧
      (2 : ℝ) ^ 2 * |∏ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i| *
        |volumeFactorSum 3 (![-2, -1] : Fin 2 → ℝ)| = 0 ∧
      volume.real (singleInputReachableRegion (Matrix.diagonal ![-2, -1]) ![1, 1] 3) ≠
        (2 : ℝ) ^ 2 * |∏ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i| *
          |volumeFactorSum 3 (![-2, -1] : Fin 2 → ℝ)| := by
  obtain ⟨hdet, hv3⟩ := errata_thm2_neg_eigenvalues_counterexample
  have hvol :
      volume.real (singleInputReachableRegion (Matrix.diagonal ![-2, -1]) ![1, 1] 3) = 24 := by
    rw [volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum, hdet]
    norm_num
  have hrhs : (2 : ℝ) ^ 2 * |∏ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i| *
      |volumeFactorSum 3 (![-2, -1] : Fin 2 → ℝ)| = 0 := by
    rw [hv3, mul_zero]
  exact ⟨hvol, hrhs, by rw [hvol, hrhs]; norm_num⟩

end Papers.arxiv_2210_08480
