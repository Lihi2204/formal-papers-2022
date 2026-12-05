module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.BackwardError
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# Maclaurin Series of the Quasi-Backward Error Function

This module formalizes the Maclaurin power series expansion `\label{2.10}` of the quasi-backward
error operator function $h_{m+l}(\mathcal{L}) = \sum_{k=m+l+1}^\infty c_k \mathcal{L}^k$ from
Section 2.2 of `arXiv:2212.02408`.

## Main declarations

- `backwardErrorCoeff`, `backwardErrorCoeff_def`: the Maclaurin coefficients $c_k$ of
  $h_{m+l}$ (`\label{2.10}`).
- `backwardErrorCoeff_eq_zero_of_le`: vanishing of $c_k$ for $k \le m + l$.
- `backwardErrorCoeff_succ_sum_deg`: exact leading coefficient
  $c_{m+l+1} = -1 / (m + l + 1)!$.
- `hasSum_backwardErrorH_of_norm_lt`: convergence of the power series for $\|L\| < R$ in any
  complete real Banach algebra.
- `hasSum_backwardErrorH_of_ray`: convergence of the power series along any ray segment $[0, L]$
  inside the unit-ball logarithm domain (`\label{2.10}`).

## Source correspondence

- `arXiv:2212.02408v2`, Section 2.2: Equation `\label{2.10}`. In
  `hasSum_backwardErrorH_of_ray`, the ray condition that the segment $[0, L]$ remains inside
  $\{M : \|e^{-M} T_{0,m}^{(l)}(M) - 1\| < 1\}$ is stated explicitly so principal-logarithm
  branch-cut ambiguities are excluded.
-/

public section

namespace Papers.arxiv_2212_02408

open scoped ENNReal

section PowerSeries

/-- Maclaurin coefficients $c_k$ of $h_{m+l}(z) = \sum_{k=m+l+1}^\infty c_k z^k$
from Equation `\label{2.10}`. -/
noncomputable def backwardErrorCoeff (l m k : ℕ) : ℝ :=
  iteratedDeriv k (fun z : ℝ ↦ backwardErrorH l m z) 0 / (k.factorial : ℝ)

theorem backwardErrorCoeff_def (l m k : ℕ) :
    backwardErrorCoeff l m k =
      iteratedDeriv k (fun z : ℝ ↦ backwardErrorH l m z) 0 / (k.factorial : ℝ) := by
  rw [backwardErrorCoeff.eq_def]

private lemma taylorExp_eq {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (l m : ℕ) (L : 𝔸) :
    taylorExp l m L = ∑ k ∈ Finset.range (m + l + 1), ((k.factorial : ℝ)⁻¹) • (L ^ k) := rfl

private lemma choose_cast_eq_div_series (n k : ℕ) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  refine eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))) ?_
  rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma analyticAt_backwardErrorH_scalar (l m : ℕ) :
    AnalyticAt ℝ (fun z : ℝ ↦ backwardErrorH l m z) 0 := by
  let _ : NormedAlgebra ℚ ℝ := NormedAlgebra.restrictScalars ℚ ℝ ℝ
  have hexp : AnalyticAt ℝ (fun z : ℝ ↦ NormedSpace.exp (-z)) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (-0)).comp analyticAt_id.neg
  have htaylor : AnalyticAt ℝ (fun z : ℝ ↦ taylorExp l m z) 0 := by
    simp_rw [show ∀ z : ℝ, taylorExp l m z =
      ∑ k ∈ Finset.range (m + l + 1), ((k.factorial : ℝ)⁻¹) * z ^ k by
      intro z; rw [taylorExp_eq]; rfl]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)
  have hlog : AnalyticAt ℝ (NormedSpace.log : ℝ → ℝ) 1 :=
    (NormedSpace.log_hasFPowerSeriesOnBall ℝ ℝ).analyticAt_of_mem
      (Metric.mem_eball_self zero_lt_one)
  have hcomp : AnalyticAt ℝ
      (fun z : ℝ ↦ NormedSpace.log (NormedSpace.exp (-z) * taylorExp l m z)) 0 :=
    hlog.comp_of_eq (hexp.mul htaylor) (by simp [taylorExp_eq, Finset.sum_range_succ'])
  simpa only [backwardErrorH_def] using hcomp

private noncomputable def remainderCoeff (l m j : ℕ) : ℝ :=
  if m + l + 1 ≤ j then
    ∑ p ∈ Finset.range (j - (m + l + 1) + 1),
      ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * (((j - p).factorial : ℝ)⁻¹)
  else 0

private lemma remainderCoeff_eq_zero_of_lt (l m j : ℕ) (hj : j < m + l + 1) :
    remainderCoeff l m j = 0 := by
  simp [remainderCoeff, Nat.not_le.mpr hj]

private lemma abs_remainderCoeff_mul_pow_le (l m j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |remainderCoeff l m j| * x ^ j ≤ (2 * x) ^ j / (j.factorial : ℝ) := by
  by_cases hj : m + l + 1 ≤ j
  · simp only [remainderCoeff, hj, ↓reduceIte]
    have hsub : j - (m + l + 1) + 1 ≤ j + 1 := by omega
    calc
      |∑ p ∈ Finset.range (j - (m + l + 1) + 1),
          ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * (((j - p).factorial : ℝ)⁻¹)| * x ^ j
        ≤ (∑ p ∈ Finset.range (j - (m + l + 1) + 1),
            |((-1 : ℝ) ^ p / (p.factorial : ℝ)) * (((j - p).factorial : ℝ)⁻¹)|) * x ^ j :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hx j)
      _ = ∑ p ∈ Finset.range (j - (m + l + 1) + 1),
            (x ^ p * x ^ (j - p) * ((j.choose p : ℕ) : ℝ)) / (j.factorial : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpj : p ≤ j := Nat.lt_succ_iff.mp (by have := Finset.mem_range.mp hp; omega)
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, abs_inv,
            Nat.abs_cast, choose_cast_eq_div_series j p hpj, ← pow_add, Nat.add_sub_of_le hpj]
          have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
          have hjp_ne : ((j - p).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - p))
          field_simp [hj_ne, hp_ne, hjp_ne]
      _ ≤ ∑ p ∈ Finset.range (j + 1),
            (x ^ p * x ^ (j - p) * ((j.choose p : ℕ) : ℝ)) / (j.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub) fun _ _ _ ↦ by positivity
      _ = (2 * x) ^ j / (j.factorial : ℝ) := by rw [← Finset.sum_div, ← add_pow, ← two_mul]
  · rw [remainderCoeff_eq_zero_of_lt l m j (Nat.not_le.mp hj), abs_zero, zero_mul]
    positivity

private lemma summable_abs_remainderCoeff_mul_pow (l m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun j : ℕ ↦ |remainderCoeff l m j| * x ^ j :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ abs_remainderCoeff_mul_pow_le l m j hx)
    (Real.summable_pow_div_factorial (2 * x))

private lemma norm_pow_le_max_one' {𝔸 : Type*} [NormedRing 𝔸] (x : 𝔸) (k : ℕ) :
    ‖x ^ k‖ ≤ max 1 ‖(1 : 𝔸)‖ * ‖x‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private lemma summable_norm_smul_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (c : ℕ → ℝ) (L : 𝔸) (hc : Summable fun k : ℕ ↦ |c k| * ‖L‖ ^ k) :
    Summable fun k : ℕ ↦ ‖c k • (L ^ k)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hc.mul_left (max 1 ‖(1 : 𝔸)‖))
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_max_one' L k) (abs_nonneg _)

private lemma hasSum_one_sub_exp_neg_mul_taylorExp {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (l m : ℕ) (L : 𝔸) :
    HasSum (fun j : ℕ ↦ remainderCoeff l m j • (L ^ j))
      (1 - NormedSpace.exp (-L) * taylorExp l m L) := by
  have heq : 1 - NormedSpace.exp (-L) * taylorExp l m L =
      NormedSpace.exp (-L) *
        ∑' q : ℕ, (((q + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (q + m + l + 1)) := by
    rw [← neg_sub (NormedSpace.exp (-L) * taylorExp l m L) 1,
      exp_neg_mul_taylorExp_sub_one_eq_neg_mul_tsum, neg_neg]
  let f : ℕ → 𝔸 := fun p ↦ ((-1 : ℝ) ^ p / (p.factorial : ℝ)) • (L ^ p)
  let g : ℕ → 𝔸 := fun q ↦ (((q + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (q + m + l + 1))
  have hf_norm : Summable fun p : ℕ ↦ ‖f p‖ :=
    summable_norm_smul_pow (fun p ↦ (-1 : ℝ) ^ p / (p.factorial : ℝ)) L
      ((Real.summable_pow_div_factorial ‖L‖).congr fun p ↦ by
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div, div_eq_mul_inv,
          mul_comm])
  have hg_norm : Summable fun q : ℕ ↦ ‖g q‖ := by
    have hbase : Summable fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹) • (L ^ k)‖ :=
      summable_norm_smul_pow (fun k ↦ (k.factorial : ℝ)⁻¹) L
        ((Real.summable_pow_div_factorial ‖L‖).congr fun k ↦ by
          rw [abs_inv, Nat.abs_cast, div_eq_mul_inv, mul_comm])
    exact ((summable_nat_add_iff (m + l + 1)).mpr hbase).congr fun q ↦ by
      simp only [g, Nat.add_assoc]
  have htsum_f : (∑' p : ℕ, f p) = NormedSpace.exp (-L) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact tsum_congr fun p ↦ by
      dsimp [f]; rw [← neg_one_smul ℝ L, smul_pow, smul_smul, div_eq_mul_inv, mul_comm]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [htsum_f, ← heq] at hprod
  have hshifted :
      HasSum (fun n : ℕ ↦ remainderCoeff l m (n + (m + l + 1)) • (L ^ (n + (m + l + 1))))
        (1 - NormedSpace.exp (-L) * taylorExp l m L) := by
    refine hprod.congr_fun fun n ↦ ?_
    have hle : m + l + 1 ≤ n + (m + l + 1) := by omega
    simp only [remainderCoeff, hle, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    dsimp [f, g]
    rw [smul_mul_smul_comm, ← pow_add,
      show p + (n - p + m + l + 1) = n + (m + l + 1) by omega,
      show n + (m + l + 1) - p = n - p + m + l + 1 by omega]
  have hprefix : ∑ j ∈ Finset.range (m + l + 1), remainderCoeff l m j • (L ^ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [remainderCoeff_eq_zero_of_lt l m j (Finset.mem_range.mp hj), zero_smul]
  have hfull := (hasSum_nat_add_iff (f := fun j : ℕ ↦ remainderCoeff l m j • (L ^ j))
    (m + l + 1)).mp hshifted
  rwa [hprefix, add_zero] at hfull

private noncomputable def iterRemainderCoeff (l m : ℕ) : ℕ → ℕ → ℝ
  | 0, k => remainderCoeff l m k
  | r + 1, k => ∑ j ∈ Finset.range (k + 1),
      iterRemainderCoeff l m r j * remainderCoeff l m (k - j)

private lemma iterRemainderCoeff_eq_zero_of_lt (l m r k : ℕ)
    (hk : k < (r + 1) * (m + l + 1)) : iterRemainderCoeff l m r k = 0 := by
  induction r generalizing k with
  | zero => simp only [Nat.zero_add, one_mul] at hk; exact remainderCoeff_eq_zero_of_lt l m k hk
  | succ r ih =>
    simp only [iterRemainderCoeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjr : j < (r + 1) * (m + l + 1)
    · rw [ih j hjr, zero_mul]
    · have hkj : k - j < m + l + 1 := by
        have : (r + 1 + 1) * (m + l + 1) = (r + 1) * (m + l + 1) + (m + l + 1) := by ring
        omega
      rw [remainderCoeff_eq_zero_of_lt l m (k - j) hkj, mul_zero]

private lemma summable_and_tsum_abs_iterRemainderCoeff_le (l m r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ |iterRemainderCoeff l m r k| * x ^ k) ∧
      (∑' k : ℕ, |iterRemainderCoeff l m r k| * x ^ k) ≤
        (∑' j : ℕ, |remainderCoeff l m j| * x ^ j) ^ (r + 1) := by
  induction r with
  | zero => exact ⟨summable_abs_remainderCoeff_mul_pow l m hx, by simp [iterRemainderCoeff]⟩
  | succ r ih =>
    let a : ℕ → ℝ := fun j ↦ |iterRemainderCoeff l m r j| * x ^ j
    let b : ℕ → ℝ := fun i ↦ |remainderCoeff l m i| * x ^ i
    have ha : Summable fun j : ℕ ↦ ‖a j‖ :=
      ih.1.congr fun j ↦ by simp [a, Real.norm_of_nonneg (by positivity)]
    have hb : Summable fun i : ℕ ↦ ‖b i‖ :=
      (summable_abs_remainderCoeff_mul_pow l m hx).congr fun i ↦ by
        simp [b, Real.norm_of_nonneg (by positivity)]
    have hprod := hasSum_sum_range_mul_of_summable_norm ha hb
    have hterm_le (k : ℕ) : |iterRemainderCoeff l m (r + 1) k| * x ^ k ≤
        ∑ j ∈ Finset.range (k + 1), a j * b (k - j) := by
      simp only [iterRemainderCoeff]
      calc
        |∑ j ∈ Finset.range (k + 1), iterRemainderCoeff l m r j * remainderCoeff l m (k - j)| *
            x ^ k
          ≤ (∑ j ∈ Finset.range (k + 1),
              |iterRemainderCoeff l m r j * remainderCoeff l m (k - j)|) * x ^ k :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hx k)
        _ = ∑ j ∈ Finset.range (k + 1), a j * b (k - j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            dsimp [a, b]
            rw [abs_mul, show x ^ k = x ^ j * x ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]
            ring
    have hsum_succ : Summable (fun k : ℕ ↦ |iterRemainderCoeff l m (r + 1) k| * x ^ k) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hprod.summable
    refine ⟨hsum_succ, ?_⟩
    calc
      ∑' k : ℕ, |iterRemainderCoeff l m (r + 1) k| * x ^ k
        ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), a j * b (k - j) :=
          hsum_succ.tsum_le_tsum hterm_le hprod.summable
      _ = (∑' j : ℕ, a j) * (∑' i : ℕ, b i) := hprod.tsum_eq
      _ ≤ ((∑' j : ℕ, |remainderCoeff l m j| * x ^ j) ^ (r + 1)) *
            (∑' i : ℕ, |remainderCoeff l m i| * x ^ i) :=
          mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ ↦ by positivity)
      _ = (∑' j : ℕ, |remainderCoeff l m j| * x ^ j) ^ (r + 1 + 1) := by rw [← pow_succ]

private lemma hasSum_iterRemainderCoeff_pow {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (l m r : ℕ) (L : 𝔸) :
    HasSum (fun k : ℕ ↦ iterRemainderCoeff l m r k • (L ^ k))
      ((1 - NormedSpace.exp (-L) * taylorExp l m L) ^ (r + 1)) := by
  induction r with
  | zero => simpa [iterRemainderCoeff, pow_one] using hasSum_one_sub_exp_neg_mul_taylorExp l m L
  | succ r ih =>
    have hf : Summable fun j : ℕ ↦ ‖iterRemainderCoeff l m r j • (L ^ j)‖ :=
      summable_norm_smul_pow (iterRemainderCoeff l m r) L
        (summable_and_tsum_abs_iterRemainderCoeff_le l m r (norm_nonneg L)).1
    have hg : Summable fun i : ℕ ↦ ‖remainderCoeff l m i • (L ^ i)‖ :=
      summable_norm_smul_pow (remainderCoeff l m) L
        (summable_abs_remainderCoeff_mul_pow l m (norm_nonneg L))
    have hprod := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [ih.tsum_eq, (hasSum_one_sub_exp_neg_mul_taylorExp l m L).tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun k ↦ ?_
    simp only [iterRemainderCoeff, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hjk]

private noncomputable def seriesCoeff (l m k : ℕ) : ℝ :=
  -∑ r ∈ Finset.range k, ((r + 1 : ℝ)⁻¹) * iterRemainderCoeff l m r k

private lemma seriesCoeff_eq_zero_of_le (l m : ℕ) {k : ℕ} (hk : k ≤ m + l) :
    seriesCoeff l m k = 0 := by
  simp only [seriesCoeff, neg_eq_zero]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [iterRemainderCoeff_eq_zero_of_lt l m r k (by
    have : (r + 1) * (m + l + 1) ≥ 1 * (m + l + 1) := Nat.mul_le_mul_right _ (by omega)
    omega), mul_zero]

private lemma hasSum_seriesCoeff_of_lt_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (l m : ℕ) {L : 𝔸}
    (hL : (∑' j : ℕ, |remainderCoeff l m j| * ‖L‖ ^ j) * max 1 ‖(1 : 𝔸)‖ < 1) :
    HasSum (fun k : ℕ ↦ seriesCoeff l m k • (L ^ k)) (backwardErrorH l m L) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set ρ := ∑' j : ℕ, |remainderCoeff l m j| * ‖L‖ ^ j
  set C := max 1 ‖(1 : 𝔸)‖
  have hρ_nonneg : 0 ≤ ρ := tsum_nonneg fun _ ↦ by positivity
  have hρ_lt_one : ρ < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_right hρ_nonneg (le_max_left _ _)) hL
  have hu_norm : ‖1 - NormedSpace.exp (-L) * taylorExp l m L‖ < 1 := by
    have hsum_norm : Summable fun j : ℕ ↦ ‖remainderCoeff l m j • (L ^ j)‖ :=
      summable_norm_smul_pow (remainderCoeff l m) L
        (summable_abs_remainderCoeff_mul_pow l m (norm_nonneg L))
    calc
      ‖1 - NormedSpace.exp (-L) * taylorExp l m L‖
        = ‖∑' j : ℕ, remainderCoeff l m j • (L ^ j)‖ := by
          rw [(hasSum_one_sub_exp_neg_mul_taylorExp l m L).tsum_eq]
      _ ≤ ∑' j : ℕ, ‖remainderCoeff l m j • (L ^ j)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' j : ℕ, C * (|remainderCoeff l m j| * ‖L‖ ^ j) :=
          hsum_norm.tsum_le_tsum (fun j ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
            exact mul_le_mul_of_nonneg_left (norm_pow_le_max_one' L j) (abs_nonneg _))
            ((summable_abs_remainderCoeff_mul_pow l m (norm_nonneg L)).mul_left C)
      _ = ρ * C := by rw [tsum_mul_left, mul_comm]
      _ < 1 := hL
  let term : ℕ × ℕ → 𝔸 :=
    fun p ↦ (-(((p.1 + 1 : ℝ)⁻¹) * iterRemainderCoeff l m p.1 p.2)) • (L ^ p.2)
  have hterm_norm_le (r k : ℕ) :
      ‖term (r, k)‖ ≤ C * (|iterRemainderCoeff l m r k| * ‖L‖ ^ k) := by
    dsimp [term]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_inv,
      abs_of_pos (Nat.cast_add_one_pos r)]
    have hinv : ((r : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
    calc
      ((r : ℝ) + 1)⁻¹ * |iterRemainderCoeff l m r k| * ‖L ^ k‖
        ≤ 1 * |iterRemainderCoeff l m r k| * (C * ‖L‖ ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv (abs_nonneg _))
            (norm_pow_le_max_one' L k) (norm_nonneg _) (by positivity)
      _ = C * (|iterRemainderCoeff l m r k| * ‖L‖ ^ k) := by ring
  have hnorm : Summable fun p : ℕ × ℕ ↦ ‖term p‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_norm_le r)
      ((summable_and_tsum_abs_iterRemainderCoeff_le l m r (norm_nonneg L)).1.mul_left C), ?_⟩
    have hgeom : Summable fun r : ℕ ↦ C * ρ ^ (r + 1) :=
      ((summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).comp_injective
        Nat.succ_injective).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hgeom
    have hinner := summable_and_tsum_abs_iterRemainderCoeff_le l m r (norm_nonneg L)
    have hterm_r : Summable fun k : ℕ ↦ ‖term (r, k)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_norm_le r) (hinner.1.mul_left C)
    calc
      ∑' k : ℕ, ‖term (r, k)‖ ≤ ∑' k : ℕ, C * (|iterRemainderCoeff l m r k| * ‖L‖ ^ k) :=
          hterm_r.tsum_le_tsum (hterm_norm_le r) (hinner.1.mul_left C)
      _ = C * ∑' k : ℕ, |iterRemainderCoeff l m r k| * ‖L‖ ^ k := tsum_mul_left
      _ ≤ C * ρ ^ (r + 1) := mul_le_mul_of_nonneg_left hinner.2 (by positivity)
  have hprod : Summable term := hnorm.of_norm
  have hlog : backwardErrorH l m L = ∑' r : ℕ, ∑' k : ℕ, term (r, k) := by
    rw [backwardErrorH_def, NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, ← tsum_neg]
    refine tsum_congr fun r ↦ ?_
    have hrow : HasSum (fun k : ℕ ↦ term (r, k))
        (-(((r + 1 : ℝ)⁻¹) • ((1 - NormedSpace.exp (-L) * taylorExp l m L) ^ (r + 1)))) :=
      (((hasSum_iterRemainderCoeff_pow l m r L).const_smul ((r + 1 : ℝ)⁻¹)).neg).congr_fun
        fun k ↦ by dsimp [term]; rw [neg_smul, ← smul_smul]
    rw [hrow.tsum_eq, ← algebraMap_smul ℝ ((r + 1 : ℚ)⁻¹)]
    simp
  have hcol : ∀ k : ℕ, (∑' r : ℕ, term (r, k)) = seriesCoeff l m k • (L ^ k) := by
    intro k
    rw [tsum_eq_sum (s := Finset.range k)]
    · dsimp [term, seriesCoeff]; simp_rw [neg_smul]; rw [Finset.sum_neg_distrib, ← Finset.sum_smul]
    · intro r hr
      rw [Finset.mem_range, not_lt] at hr; dsimp [term]
      rw [iterRemainderCoeff_eq_zero_of_lt l m r k (by
        have : (r + 1) * (m + l + 1) ≥ (k + 1) * 1 := Nat.mul_le_mul (by omega) (by omega)
        omega), mul_zero, neg_zero, zero_smul]
  let e : (Σ _ : ℕ, ℕ) ≃ ℕ × ℕ := (Equiv.sigmaEquivProd ℕ ℕ).trans (Equiv.prodComm ℕ ℕ)
  have hsnd : HasSum (fun k : ℕ ↦ ∑' r : ℕ, term (r, k)) (∑' p : ℕ × ℕ, term p) :=
    HasSum.sigma ((Equiv.hasSum_iff e).mpr hprod.hasSum) fun k ↦
      (hprod.comp_injective fun r₁ r₂ h ↦ (Prod.ext_iff.mp h).1).hasSum
  have htsum_eq : (∑' p : ℕ × ℕ, term p) = backwardErrorH l m L := by
    rw [hprod.tsum_prod' fun r ↦ hprod.comp_injective fun k₁ k₂ h ↦ (Prod.ext_iff.mp h).2, ← hlog]
  rw [htsum_eq] at hsnd
  exact hsnd.congr_fun fun k ↦ (hcol k).symm

private lemma exists_radius_remainder_mul_lt_one (l m : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 ≤ x → x < R →
      (∑' j : ℕ, |remainderCoeff l m j| * x ^ j) * C < 1 := by
  let S := ∑' j : ℕ, |remainderCoeff l m j| * (1 : ℝ) ^ j
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨min 1 ((1 + S * C)⁻¹), lt_min zero_lt_one (by positivity), fun x hx0 hxR ↦ ?_⟩
  have hx_lt_one : x < 1 := lt_of_lt_of_le hxR (min_le_left _ _)
  have hx_lt_inv : x < (1 + S * C)⁻¹ := lt_of_lt_of_le hxR (min_le_right _ _)
  have hsum1 := summable_abs_remainderCoeff_mul_pow l m zero_le_one
  have hsumx := summable_abs_remainderCoeff_mul_pow l m hx0
  have hterm_le (j : ℕ) :
      |remainderCoeff l m j| * x ^ j ≤ x * (|remainderCoeff l m j| * (1 : ℝ) ^ j) := by
    by_cases hj : j < m + l + 1
    · rw [remainderCoeff_eq_zero_of_lt l m j hj, abs_zero, zero_mul, zero_mul, mul_zero]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [one_pow, mul_one, mul_comm x, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hx0 (pow_le_one₀ hx0 hx_lt_one.le)) (abs_nonneg _)
  have h1 : (∑' j : ℕ, |remainderCoeff l m j| * x ^ j) ≤ x * S :=
    (hsumx.tsum_le_tsum hterm_le (hsum1.mul_left x)).trans_eq tsum_mul_left
  calc
    (∑' j : ℕ, |remainderCoeff l m j| * x ^ j) * C ≤ (x * S) * C :=
        mul_le_mul_of_nonneg_right h1 hC.le
    _ = x * (S * C) := by ring
    _ < (1 + S * C)⁻¹ * (1 + S * C) := by
        by_cases hSC : S * C = 0
        · rw [hSC, mul_zero]; positivity
        · exact mul_lt_mul'' hx_lt_inv (by linarith) hx0 (mul_nonneg hS_nonneg hC.le)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma seriesCoeff_eq_backwardErrorCoeff (l m k : ℕ) :
    seriesCoeff l m k = backwardErrorCoeff l m k := by
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_remainder_mul_lt_one l m (C := max 1 ‖(1 : ℝ)‖)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let x : ℝ := R / 2
  have hx_pos : 0 < x := half_pos hR_pos
  have hsum_x : Summable fun n : ℕ ↦ seriesCoeff l m n * x ^ n := by
    have hx_cond : (∑' j : ℕ, |remainderCoeff l m j| * ‖x‖ ^ j) * max 1 ‖(1 : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg hx_pos.le]; exact hR x hx_pos.le (half_lt_self hR_pos)
    exact (hasSum_seriesCoeff_of_lt_one l m hx_cond).summable.congr fun n ↦ by
      simp [smul_eq_mul, mul_comm]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ |seriesCoeff l m n * x ^ n|) Filter.atTop (nhds 0) := by
    simpa using hsum_x.tendsto_atTop_zero.abs
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  let r : NNReal := ⟨R / 4, by positivity⟩
  have hr_pos : (0 : ℝ≥0∞) < r :=
    ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (by change 0 < R / 4; positivity))
  let p₂ : FormalMultilinearSeries ℝ ℝ ℝ :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (seriesCoeff l m n)
  have hp₂_rad : (r : ℝ≥0∞) ≤ p₂.radius := by
    refine p₂.le_radius_of_summable_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left C)
    have hr_eq : (r : ℝ) = x / 2 := by change R / 4 = (R / 2) / 2; ring
    have hCn : |seriesCoeff l m n * x ^ n| ≤ C := hC ⟨n, rfl⟩
    rw [abs_mul, abs_of_pos (pow_pos hx_pos n)] at hCn
    rw [ContinuousMultilinearMap.norm_mkPiRing, Real.norm_eq_abs, hr_eq]
    calc
      |seriesCoeff l m n| * (x / 2) ^ n = (|seriesCoeff l m n| * x ^ n) * (1 / 2 : ℝ) ^ n := by
        ring
      _ ≤ C * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hCn (by positivity)
  have hp₂_ball : HasFPowerSeriesOnBall (fun z : ℝ ↦ backwardErrorH l m z) p₂ 0 r := by
    refine HasFPowerSeriesOnBall.mk hp₂_rad hr_pos fun {y} hy ↦ ?_
    rw [Metric.eball_coe, Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hyR : (∑' j : ℕ, |remainderCoeff l m j| * ‖y‖ ^ j) * max 1 ‖(1 : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact hR |y| (abs_nonneg y) (lt_of_lt_of_le hy (by change R / 4 ≤ R; linarith))
    rw [zero_add]
    refine (hasSum_seriesCoeff_of_lt_one l m hyR).congr_fun fun n ↦ ?_
    change (∏ _ : Fin n, y) • seriesCoeff l m n = seriesCoeff l m n • y ^ n
    rw [Finset.prod_const, Finset.card_fin, smul_eq_mul, smul_eq_mul, mul_comm]
  have hpeq := ((analyticAt_backwardErrorH_scalar l m).hasFPowerSeriesAt).eq_formalMultilinearSeries
    hp₂_ball.hasFPowerSeriesAt
  have hcoeff := congr_arg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff k) hpeq
  have hp₂_coeff : p₂.coeff k = seriesCoeff l m k := by
    dsimp [FormalMultilinearSeries.coeff, p₂]; simp
  rw [FormalMultilinearSeries.coeff_ofScalars, hp₂_coeff, ← backwardErrorCoeff_def] at hcoeff
  exact hcoeff.symm

/-- Vanishing of the low-order Maclaurin coefficients of $h_{m+l}$ (`\label{2.10}`):
$c_k = 0$ for all $k \le m + l$. -/
theorem backwardErrorCoeff_eq_zero_of_le (l m : ℕ) {k : ℕ} (hk : k ≤ m + l) :
    backwardErrorCoeff l m k = 0 := by
  rw [← seriesCoeff_eq_backwardErrorCoeff, seriesCoeff_eq_zero_of_le l m hk]

/-- Leading nonzero Maclaurin coefficient of $h_{m+l}$ (`\label{2.10}`):
$c_{m+l+1} = -\frac{1}{(m+l+1)!}$. -/
theorem backwardErrorCoeff_succ_sum_deg (l m : ℕ) :
    backwardErrorCoeff l m (m + l + 1) = -(((m + l + 1).factorial : ℝ)⁻¹) := by
  rw [← seriesCoeff_eq_backwardErrorCoeff, seriesCoeff, Finset.sum_eq_single 0]
  · simp [iterRemainderCoeff, remainderCoeff]
  · intro r _ hr0
    rw [iterRemainderCoeff_eq_zero_of_lt l m r (m + l + 1)
      (by have : 1 ≤ r := Nat.pos_of_ne_zero hr0; nlinarith), mul_zero]
  · intro h0; simp at h0

/-- Existence of a positive convergence radius $R > 0$ in any complete real Banach algebra
$\mathbb{A}$ such that $h_{m+l}(L) = \sum_{k=0}^\infty c_{k+m+l+1} L^{k+m+l+1}$ (`\label{2.10}`)
holds for all $\|L\| < R$. -/
theorem hasSum_backwardErrorH_of_norm_lt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (l m : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ L : 𝔸, ‖L‖ < R →
      HasSum (fun k : ℕ ↦ backwardErrorCoeff l m (k + m + l + 1) • (L ^ (k + m + l + 1)))
        (backwardErrorH l m L) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_remainder_mul_lt_one l m (C := max 1 ‖(1 : 𝔸)‖)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨R, hR_pos, fun L hL ↦ ?_⟩
  have hser' : HasSum (fun n : ℕ ↦ backwardErrorCoeff l m n • (L ^ n)) (backwardErrorH l m L) :=
    (hasSum_seriesCoeff_of_lt_one l m (hR ‖L‖ (norm_nonneg L) hL)).congr_fun fun n ↦ by
      rw [seriesCoeff_eq_backwardErrorCoeff]
  have hprefix : ∑ n ∈ Finset.range (m + l + 1), backwardErrorCoeff l m n • (L ^ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [backwardErrorCoeff_eq_zero_of_le l m (by have := Finset.mem_range.mp hn; omega),
        zero_smul]
  rw [← add_zero (backwardErrorH l m L), ← hprefix] at hser'
  exact ((hasSum_nat_add_iff (m + l + 1)).mpr hser').congr_fun fun k ↦ by simp only [Nat.add_assoc]

/-- Star-shaped power series expansion (`\label{2.10}`): if the segment $[0, L]$ stays inside
$\{M : \|e^{-M} T_{0,m}^{(l)}(M) - 1\| < 1\}$ and the series
$\sum_{k=0}^\infty \|c_{k+m+l+1} L^{k+m+l+1}\|$ converges, then
$h_{m+l}(L) = \sum_{k=0}^\infty c_{k+m+l+1} L^{k+m+l+1}$. -/
theorem hasSum_backwardErrorH_of_ray {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (l m : ℕ) {L : 𝔸}
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖NormedSpace.exp (-(t • L)) * taylorExp l m (t • L) - 1‖ < 1)
    (hsum : Summable fun k : ℕ ↦
      ‖backwardErrorCoeff l m (k + m + l + 1) • (L ^ (k + m + l + 1))‖) :
    HasSum (fun k : ℕ ↦ backwardErrorCoeff l m (k + m + l + 1) • (L ^ (k + m + l + 1)))
      (backwardErrorH l m L) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  let u : ℝ → 𝔸 := fun t ↦ NormedSpace.exp (-(t • L)) * taylorExp l m (t • L)
  let f : ℝ → 𝔸 := fun t ↦ backwardErrorH l m (t • L)
  let g : ℝ → 𝔸 := fun t ↦
    ∑' k : ℕ, (t ^ (k + m + l + 1) * backwardErrorCoeff l m (k + m + l + 1)) • (L ^ (k + m + l + 1))
  have hte (t : ℝ) : taylorExp l m (t • L) =
      ∑ k ∈ Finset.range (m + l + 1), ((k.factorial : ℝ)⁻¹) • ((t • L) ^ k) := by rw [taylorExp_eq]
  have hu_cont : Continuous u := by
    dsimp [u]; simp_rw [hte]
    exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg).mul
      (continuous_finsetSum _ fun k _ ↦
        continuous_const.smul ((continuous_id.smul continuous_const).pow k))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hlog_cont : ContinuousOn (NormedSpace.log : 𝔸 → 𝔸) (Metric.eball (1 : 𝔸) 1) :=
      (NormedSpace.log_hasFPowerSeriesOnBall ℝ 𝔸).continuousOn
    simpa only [Function.comp_def, f, u, backwardErrorH_def] using
      hlog_cont.comp hu_cont.continuousOn fun t ht ↦ by
        simpa [u, Metric.mem_eball, Metric.mem_ball, dist_eq_norm, edist_dist] using
          ENNReal.ofReal_lt_one.mpr (hray t ht)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun k ↦
      ((continuous_id.pow _).mul continuous_const).continuousOn.smul continuousOn_const) hsum
      fun k t ht ↦ ?_
    rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_pow]
    have ht_le : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht_le)
      (norm_nonneg (backwardErrorCoeff l m (k + m + l + 1) • (L ^ (k + m + l + 1))))
  have hu0 : ‖u 0 - 1‖ < 1 := by simpa [u] using hray 0 ⟨le_refl 0, zero_le_one⟩
  have hcont0 : ContinuousAt (fun t : ℝ ↦ ‖u t - 1‖) 0 :=
    (hu_cont.sub continuous_const).norm.continuousAt
  have hev0 := (Metric.tendsto_nhds.mp hcont0) (1 - ‖u 0 - 1‖) (sub_pos.mpr hu0)
  rw [Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev0
  set δ := min (1 / 2 : ℝ) δ₀
  have hδ_pos : 0 < δ := lt_min (by norm_num) hδ₀_pos
  have hV_mem : ∀ t ∈ Set.Ioo (-δ) 1, ‖u t - 1‖ < 1 := by
    intro t ht
    by_cases ht0 : 0 ≤ t
    · exact hray t ⟨ht0, ht.2.le⟩
    · push Not at ht0
      have h1 := hδ₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht0]
        exact lt_of_lt_of_le (neg_lt.mp ht.1) (min_le_right _ _))
      rw [Real.dist_eq] at h1
      linarith [le_abs_self (‖u t - 1‖ - ‖u 0 - 1‖)]
  have hf_an : AnalyticOnNhd ℝ f (Set.Ioo (-δ) 1) := by
    intro t ht
    have hu_an : AnalyticAt ℝ u t := by
      dsimp [u]; simp_rw [hte]
      have hsmul : AnalyticAt ℝ (fun y : ℝ ↦ y • L) t :=
        analyticAt_id.smul (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ L) t)
      have hexp_t : AnalyticAt ℝ (fun y : ℝ ↦ NormedSpace.exp (-(y • L))) t :=
        (NormedSpace.exp_analytic (𝕂 := ℝ) (-(t • L))).comp (g := NormedSpace.exp)
          (f := fun y : ℝ ↦ -(y • L)) hsmul.neg
      exact hexp_t.mul (Finset.analyticAt_fun_sum _ fun k _ ↦
        (analyticAt_const (𝕜 := ℝ) (v := ((k.factorial : ℝ)⁻¹)) (x := t)).smul (hsmul.pow k))
    have hlog_an : AnalyticAt ℝ (NormedSpace.log : 𝔸 → 𝔸) (u t) :=
      (NormedSpace.log_hasFPowerSeriesOnBall ℝ 𝔸).analyticAt_of_mem
        (by simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using
          ENNReal.ofReal_lt_one.mpr (hV_mem t ht))
    simpa only [Function.comp_def, f, u, backwardErrorH_def] using hlog_an.comp hu_an
  let p : FormalMultilinearSeries ℝ ℝ 𝔸 :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (backwardErrorCoeff l m n • (L ^ n))
  have hp_eval (n : ℕ) (t : ℝ) :
      (p n fun _ ↦ t) = (t ^ n * backwardErrorCoeff l m n) • (L ^ n) := by
    dsimp [p]; rw [Finset.prod_const, Finset.card_fin, smul_smul]
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable_norm (r := 1) ?_
    refine (summable_nat_add_iff (m + l + 1)).mp (hsum.congr fun k ↦ ?_)
    dsimp [p]
    rw [ContinuousMultilinearMap.norm_mkPiRing, one_pow, mul_one,
      show k + (m + l + 1) = k + m + l + 1 by omega]
  have hg_eq_psum : ∀ t : ℝ, |t| ≤ 1 → g t = p.sum t := by
    intro t ht1
    have hsum_k : Summable fun k : ℕ ↦
        (t ^ (k + m + l + 1) * backwardErrorCoeff l m (k + m + l + 1)) • (L ^ (k + m + l + 1)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum)
      rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_pow]
      simpa using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg t) ht1 (n := k + m + l + 1))
        (norm_nonneg (backwardErrorCoeff l m (k + m + l + 1) • (L ^ (k + m + l + 1))))
    have hsum_p : Summable fun n : ℕ ↦ p n fun _ ↦ t :=
      (summable_nat_add_iff (m + l + 1)).mp (hsum_k.congr fun k ↦ by
        rw [hp_eval, show k + (m + l + 1) = k + m + l + 1 by omega])
    rw [FormalMultilinearSeries.sum, ← hsum_p.sum_add_tsum_nat_add (m + l + 1),
      Finset.sum_eq_zero fun n hn ↦ by
        rw [hp_eval, backwardErrorCoeff_eq_zero_of_le l m
          (by have := Finset.mem_range.mp hn; omega), mul_zero, zero_smul], zero_add]
    exact tsum_congr fun k ↦ by rw [hp_eval, show k + (m + l + 1) = k + m + l + 1 by omega]
  have hg_an : AnalyticOnNhd ℝ g (Set.Ioo (-δ) 1) := by
    have hpsum_an : AnalyticOnNhd ℝ p.sum (Metric.eball (0 : ℝ) 1) :=
      ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hp_rad)).mono
        (zero_lt_one : (0 : ℝ≥0∞) < 1) hp_rad).analyticOnNhd
    intro t ht
    have ht_ball : t ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one, abs_lt]
      constructor <;> linarith [hδ_pos, min_le_left (1 / 2 : ℝ) δ₀, ht.1, ht.2]
    refine (hpsum_an t ht_ball).congr ?_
    filter_upwards [Metric.isOpen_eball.mem_nhds ht_ball] with y hy
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one] at hy
    exact (hg_eq_psum y hy.le).symm
  obtain ⟨R, hR_pos, hR⟩ := hasSum_backwardErrorH_of_norm_lt (𝔸 := 𝔸) l m
  have hev_eq : f =ᶠ[nhds (0 : ℝ)] g := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨R / (‖L‖ + 1), div_pos hR_pos (by positivity), fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    have htL : ‖t • L‖ < R := by
      rw [norm_smul, Real.norm_eq_abs, ← div_mul_cancel₀ R (show ‖L‖ + 1 ≠ 0 by positivity)]
      exact mul_lt_mul'' ht (by linarith) (abs_nonneg t) (norm_nonneg L)
    dsimp [f, g]; rw [← (hR (t • L) htL).tsum_eq]
    exact tsum_congr fun k ↦ by rw [smul_pow, mul_smul, smul_comm]
  have heqOn_Ioo : Set.EqOn f g (Set.Ioo (0 : ℝ) 1) :=
    (hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_Ioo
      ⟨neg_lt_zero.mpr hδ_pos, zero_lt_one⟩ hev_eq).mono
      (Set.Ioo_subset_Ioo (neg_nonpos.mpr hδ_pos.le) le_rfl)
  have _ : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact Set.right_mem_Icc.mpr zero_le_one)
  have hf1_eq_g1 : f 1 = g 1 := tendsto_nhds_unique
    (((hf_cont.continuousWithinAt (Set.right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)).congr'
      (eventuallyEq_nhdsWithin_of_eqOn heqOn_Ioo))
    ((hg_cont.continuousWithinAt (Set.right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self))
  rw [show backwardErrorH l m L = ∑' k : ℕ, backwardErrorCoeff l m (k + m + l + 1) •
      (L ^ (k + m + l + 1)) by simpa [f, g] using hf1_eq_g1]
  exact hsum.of_norm.hasSum
end PowerSeries
end Papers.arxiv_2212_02408
