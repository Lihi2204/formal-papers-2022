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

public import Papers.arxiv_2212_02408.ScalingRecurrence
public import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Quasi-Backward Error Analysis for Algorithm 1: Domain and Theorem 1

This module formalizes the Lyapunov operator domain $\Omega_m$, the operator logarithm
$h_{m+l}(L) = \log(e^{-L} T_{0,m}^{(l)}(L))$, and Theorem 1 (`\label{th1}`) of
`arXiv:2212.02408` (Section 2.2, first part: Equations `\label{2.8}`, `\label{2.8a}`,
`\label{2.9}`, `\label{2.11}`–`\label{2.15}`). The Maclaurin series `\label{2.10}` and relative
quasi-backward error bounds `\label{2.16}`–`\label{2.19}` are developed in
`BackwardErrorSeries` and `BackwardErrorBounds`.

## Main declarations

- `backwardErrorH` and `omegaSet`: the operator logarithm function
  $h_{m+l}(L) = \log(e^{-L} T_{0,m}^{(l)}(L))$ (`\label{2.9}`) and the Lyapunov domain
  $\Omega_m$ (`\label{2.8}`).
- `exp_neg_mul_taylorExp_sub_one`, `taylorExp_sub_exp`, and
  `exp_neg_mul_taylorExp_sub_one_eq_neg_mul_tsum`: the remainder expansion `\label{2.8a}`.
- `taylorExp_eq_exp_add_backwardErrorH`, `pow_mul_taylorPhiRec_eq_exp_sub`, and
  `taylorPhiRec_eq_inv_pow_mul`: exponential representations `\label{2.12}` and `\label{2.13}`.
- `alg1Phi_pow_mul_equiv`, `thm1_cleared`, and `thm1_quasiBackwardError`: Theorem 1
  (`\label{th1}`, Equations `\label{2.11}`, `\label{2.14}`, `\label{2.15}`).

## Source correspondence

- `arXiv:2212.02408v2`, Section 2.2: Equations `\label{2.8}`, `\label{2.8a}`, `\label{2.9}`,
  and Theorem 1 (`\label{th1}`, Equations `\label{2.11}`–`\label{2.15}`). We prove the
  cleared-denominator identities unconditionally and the inverse forms under `IsUnit`.
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix
open NumericalAnalysis

section DomainAndLogarithm

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Quasi-backward error operator function $h_{m+l}(L) = \log(e^{-L} T_{0,m}^{(l)}(L))$
from Equation `\label{2.9}`. -/
@[expose]
noncomputable def backwardErrorH (l m : ℕ) (L : 𝔸) : 𝔸 :=
  NormedSpace.log (NormedSpace.exp (-L) * taylorExp l m L)

theorem backwardErrorH_def (l m : ℕ) (L : 𝔸) :
    backwardErrorH l m L = NormedSpace.log (NormedSpace.exp (-L) * taylorExp l m L) := rfl

/-- Domain $\Omega_m$ of Lyapunov operators satisfying
$\|e^{-\mathcal{L}} T_{0,m}^{(l)}(\mathcal{L}) - I\| < 1$ from Equation `\label{2.8}`. -/
@[expose]
def omegaSet {n : Type*} [Fintype n] (l m : ℕ) :
    Set (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :=
  {L | ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1 ∧ IsLyapunovOperator L}

theorem omegaSet_def {n : Type*} [Fintype n] (l m : ℕ) :
    omegaSet (n := n) l m =
      {L | ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1 ∧ IsLyapunovOperator L} := rfl

@[simp]
theorem mem_omegaSet_iff {n : Type*} [Fintype n] (l m : ℕ)
    (L : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :
    L ∈ omegaSet l m ↔
      ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1 ∧ IsLyapunovOperator L :=
  Iff.rfl

private lemma taylorExp_eq {ℝ𝔸 : Type*} [Ring ℝ𝔸] [Algebra ℝ ℝ𝔸] (l m : ℕ) (L : ℝ𝔸) :
    taylorExp l m L = ∑ k ∈ Finset.range (m + l + 1), ((k.factorial : ℝ)⁻¹) • (L ^ k) := rfl

/-- `L` commutes with `backwardErrorH l m L`. -/
theorem commute_backwardErrorH (l m : ℕ) (L : 𝔸) :
    Commute L (backwardErrorH l m L) := by
  have h1 : Commute L (NormedSpace.exp (-L)) :=
    (Commute.neg_right (Commute.refl L)).exp_right
  have h2 : Commute L (taylorExp l m L) := by
    rw [taylorExp_eq]
    refine Commute.sum_right _ _ _ fun k _ ↦ ?_
    exact (Commute.self_pow L k).smul_right _
  exact (h1.mul_right h2).log_right

variable [CompleteSpace 𝔸]

/-- First identity of Equation `\label{2.8a}`:
$e^{-L} T_{0,m}^{(l)}(L) - 1 = e^{-L} (T_{0,m}^{(l)}(L) - e^L)$. -/
theorem exp_neg_mul_taylorExp_sub_one (l m : ℕ) (L : 𝔸) :
    NormedSpace.exp (-L) * taylorExp l m L - 1 =
      NormedSpace.exp (-L) * (taylorExp l m L - NormedSpace.exp L) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hexp : NormedSpace.exp (-L) * NormedSpace.exp L = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl L)),
      neg_add_cancel, NormedSpace.exp_zero]
  rw [mul_sub, hexp]

/-- Second identity of Equation `\label{2.8a}`:
$T_{0,m}^{(l)}(L) - e^L = -\sum_{k=m+l+1}^\infty \frac{1}{k!} L^k$. -/
theorem taylorExp_sub_exp (l m : ℕ) (L : 𝔸) :
    taylorExp l m L - NormedSpace.exp L =
      -∑' k : ℕ, (((k + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (k + m + l + 1)) := by
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (L ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) L).summable
  have hexp : NormedSpace.exp L = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (L ^ k) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hsplit := hsum.sum_add_tsum_nat_add (m + l + 1)
  rw [← hexp] at hsplit
  have htail :
      (∑' k : ℕ, (((k + (m + l + 1)).factorial : ℝ)⁻¹) • (L ^ (k + (m + l + 1)))) =
        ∑' k : ℕ, (((k + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (k + m + l + 1)) :=
    tsum_congr fun k ↦ by simp only [Nat.add_assoc]
  rw [htail] at hsplit
  change taylorExp l m L +
      ∑' k : ℕ, (((k + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (k + m + l + 1)) =
    NormedSpace.exp L at hsplit
  calc
    taylorExp l m L - NormedSpace.exp L
      = taylorExp l m L -
          (taylorExp l m L +
            ∑' k : ℕ, (((k + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (k + m + l + 1))) := by
        rw [hsplit]
    _ = -∑' k : ℕ, (((k + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (k + m + l + 1)) :=
        sub_add_cancel_left _ _

/-- Combined remainder expansion from Equation `\label{2.8a}`:
$e^{-L} T_{0,m}^{(l)}(L) - 1 = -e^{-L} \sum_{k=m+l+1}^\infty \frac{1}{k!} L^k$. -/
theorem exp_neg_mul_taylorExp_sub_one_eq_neg_mul_tsum (l m : ℕ) (L : 𝔸) :
    NormedSpace.exp (-L) * taylorExp l m L - 1 =
      -(NormedSpace.exp (-L) *
        ∑' k : ℕ, (((k + m + l + 1).factorial : ℝ)⁻¹) • (L ^ (k + m + l + 1))) := by
  rw [exp_neg_mul_taylorExp_sub_one, taylorExp_sub_exp, mul_neg]

/-- Exponential identity `\label{2.12}`: when $\|e^{-L} T_{0,m}^{(l)}(L) - 1\| < 1$,
$T_{0,m}^{(l)}(L) = e^{L + h_{m+l}(L)}$. -/
theorem taylorExp_eq_exp_add_backwardErrorH (l m : ℕ) {L : 𝔸}
    (hL : ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1) :
    taylorExp l m L = NormedSpace.exp (L + backwardErrorH l m L) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hball : NormedSpace.exp (-L) * taylorExp l m L ∈ Metric.ball (1 : 𝔸) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hL
  have hexp_log : NormedSpace.exp (backwardErrorH l m L) =
      NormedSpace.exp (-L) * taylorExp l m L :=
    NormedSpace.exp_log_of_mem_ball hball
  rw [NormedSpace.exp_add_of_commute (commute_backwardErrorH l m L), hexp_log, ← mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl L)),
    add_neg_cancel, NormedSpace.exp_zero, one_mul]

/-- Cleared-denominator identity `\label{2.13}`: for $i \le l$ and
$\|e^{-L} T_{0,m}^{(l)}(L) - 1\| < 1$,
$L^i T_{i,m}^{(l)}(L) = e^{L + h_{m+l}(L)} - \sum_{j=0}^{i-1} \frac{1}{j!} L^j$. -/
theorem pow_mul_taylorPhiRec_eq_exp_sub (l m : ℕ) {i : ℕ} (hi : i ≤ l) {L : 𝔸}
    (hL : ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1) :
    L ^ i * taylorPhiRec l m i L =
      NormedSpace.exp (L + backwardErrorH l m L) -
        ∑ j ∈ Finset.range i, ((j.factorial : ℝ)⁻¹) • (L ^ j) := by
  have h := taylorExp_eq_pow_mul_taylorPhiRec l m hi L
  rw [taylorExp_eq_exp_add_backwardErrorH l m hL] at h
  exact eq_sub_of_add_eq h.symm

private lemma isUnit_inv_pow_mul_pow {R : Type*} [Ring R] {x : R} (hx : IsUnit x) (k : ℕ) :
    ((hx.unit⁻¹ : Rˣ) : R) ^ k * x ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (_ ^ k),
      show ((hx.unit⁻¹ : Rˣ) : R) * x = 1 by
        conv_lhs => rhs; rw [← hx.unit_spec]
        exact Units.inv_mul _,
      mul_one, ih]

/-- Invertible form of Equation `\label{2.13}`: when `IsUnit L`,
$T_{i,m}^{(l)}(L) = L^{-i} \left(e^{L + h_{m+l}(L)} - \sum_{j=0}^{i-1} \frac{1}{j!} L^j\right)$. -/
theorem taylorPhiRec_eq_inv_pow_mul (l m : ℕ) {i : ℕ} (hi : i ≤ l) {L : 𝔸}
    (hL : ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1) (hu : IsUnit L) :
    taylorPhiRec l m i L =
      ((hu.unit⁻¹ : 𝔸ˣ) : 𝔸) ^ i *
        (NormedSpace.exp (L + backwardErrorH l m L) -
          ∑ j ∈ Finset.range i, ((j.factorial : ℝ)⁻¹) • (L ^ j)) := by
  rw [← pow_mul_taylorPhiRec_eq_exp_sub l m hi hL, ← mul_assoc,
    isUnit_inv_pow_mul_pow hu i, one_mul]

end DomainAndLogarithm

section Theorem1

private lemma choose_cast_eq_div' (n k : ℕ) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h1 : ((n.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h2 : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  exact eq_div_of_mul_eq h2 h1

private lemma binomial_double_sum_eq {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    (l : ℕ) {k : ℕ} (hk : 1 ≤ k) (L : 𝔸) :
    (∑ j ∈ Finset.Icc 1 l, ∑ i ∈ Finset.range j,
      (((k - 1 : ℕ) : ℝ) ^ (l - j) / (((l - j).factorial : ℝ) * (i.factorial : ℝ))) •
        (L ^ (l + i - j))) =
      ∑ r ∈ Finset.range l, (((k : ℝ) ^ r) / (r.factorial : ℝ)) • (L ^ r) := by
  let S₁ := (Finset.Icc 1 l).sigma (fun j ↦ Finset.range j)
  let S₂ := (Finset.range l).sigma (fun r ↦ Finset.range (r + 1))
  have hsigma1 :
      (∑ j ∈ Finset.Icc 1 l, ∑ i ∈ Finset.range j,
        (((k - 1 : ℕ) : ℝ) ^ (l - j) / (((l - j).factorial : ℝ) * (i.factorial : ℝ))) •
          (L ^ (l + i - j))) =
      ∑ x ∈ S₁,
        (((k - 1 : ℕ) : ℝ) ^ (l - x.1) / (((l - x.1).factorial : ℝ) * (x.2.factorial : ℝ))) •
          (L ^ (l + x.2 - x.1)) :=
    Finset.sum_sigma' (Finset.Icc 1 l) (fun j ↦ Finset.range j) _
  have hbij :
      (∑ x ∈ S₁,
        (((k - 1 : ℕ) : ℝ) ^ (l - x.1) / (((l - x.1).factorial : ℝ) * (x.2.factorial : ℝ))) •
          (L ^ (l + x.2 - x.1))) =
      ∑ y ∈ S₂,
        (((k - 1 : ℕ) : ℝ) ^ (y.1 - y.2) / (((y.1 - y.2).factorial : ℝ) * (y.2.factorial : ℝ))) •
          (L ^ y.1) := by
    refine Finset.sum_bij (fun x _ ↦ (⟨l + x.2 - x.1, x.2⟩ : Σ r : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx₁ hx₂
      have h1 := congr_arg Sigma.fst heq
      have h2 := congr_arg Sigma.snd heq
      dsimp at h1 h2
      refine Sigma.ext ?_ (heq_of_eq ?_) <;> omega
    · intro y hy
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
      refine ⟨⟨l + y.2 - y.1, y.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        dsimp
        omega
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · dsimp; omega
        · dsimp
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      dsimp
      have hsub : l - x.1 = l + x.2 - x.1 - x.2 := by omega
      rw [hsub]
  rw [hsigma1, hbij,
    ← Finset.sum_sigma' (Finset.range l) (fun r ↦ Finset.range (r + 1))
      (fun r p ↦ (((k - 1 : ℕ) : ℝ) ^ (r - p) / (((r - p).factorial : ℝ) * (p.factorial : ℝ))) •
        (L ^ r))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
  have hbin : (((k - 1 : ℕ) : ℝ) + 1) ^ r =
      ∑ p ∈ Finset.range (r + 1),
        ((1 : ℝ) ^ p * ((k - 1 : ℕ) : ℝ) ^ (r - p) * ((r.choose p : ℕ) : ℝ)) := by
    rw [add_comm ((k - 1 : ℕ) : ℝ) 1, add_pow]
  rw [← hk_eq, hbin, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [one_pow, one_mul, choose_cast_eq_div' r p hpr]
  have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hrp_ne : ((r - p).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - p))
  field_simp [hr_ne, hp_ne, hrp_ne]

variable {n : Type*} [Fintype n]

private lemma alg1B_eq (l m s : ℕ) (A Q : Matrix n n ℝ) (j : ℕ) :
    alg1B l m s A Q j =
      (matrixEuclideanEquiv n).symm
        (taylorPhiRec l m j (lyapunovCLM ((s : ℝ)⁻¹ • A)) (matrixEuclideanEquiv n Q)) := rfl

private lemma alg1C_eq (l m s : ℕ) (A Q : Matrix n n ℝ) (k : ℕ) :
    alg1C l m s A Q k = ∑ j ∈ Finset.Icc 1 l, muCoeff l k j • alg1B l m s A Q j := rfl

/-- Inductive quasi-backward error representation (`\label{2.14}`–`\label{2.15}`) for the
iterates $\Phi_k^{(l)}$ of Algorithm 1 (`\label{alg2.1}`) for all $k \ge 1$. -/
theorem alg1Phi_pow_mul_equiv (l m s : ℕ) (A Q : Matrix n n ℝ)
    (hOmega : ((s : ℝ)⁻¹ • lyapunovCLM A) ∈ omegaSet l m) {k : ℕ} (hk : 1 ≤ k) :
    let L := (s : ℝ)⁻¹ • lyapunovCLM A
    let H := backwardErrorH l m L
    (((k : ℝ) • L) ^ l) (matrixEuclideanEquiv n (alg1Phi l m s A Q k)) =
      (NormedSpace.exp ((k : ℝ) • (L + H)) -
        ∑ j ∈ Finset.range l, ((j.factorial : ℝ)⁻¹) • (((k : ℝ) • L) ^ j))
          (matrixEuclideanEquiv n Q) := by
  intro L H
  let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hball : ‖NormedSpace.exp (-L) * taylorExp l m L - 1‖ < 1 :=
    (mem_omegaSet_iff l m L).mp hOmega |>.1
  have hcommLH : Commute L H := commute_backwardErrorH l m L
  have hcommLexp : Commute L (NormedSpace.exp (L + H)) :=
    (Commute.add_right (Commute.refl L) hcommLH).exp_right
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1L : ((1 : ℕ) : ℝ) • L = L := by norm_num
      have h1LH : ((1 : ℕ) : ℝ) • (L + H) = L + H := by norm_num
      rw [h1L, h1LH, alg1Phi_one, alg1B_eq, LinearEquiv.apply_symm_apply, lyapunovCLM_smul,
        ← mul_apply_eq_comp]
      change (L ^ l * taylorPhiRec l m l L) (matrixEuclideanEquiv n Q) =
        (NormedSpace.exp (L + H) -
          ∑ j ∈ Finset.range l, ((j.factorial : ℝ)⁻¹) • (L ^ j)) (matrixEuclideanEquiv n Q)
      rw [pow_mul_taylorPhiRec_eq_exp_sub l m (le_refl l) hball]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hk2 : k + 1 + 1 = k + 2 := rfl
      have ih' := ih hk1
      have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_rel : ((k + 2 : ℕ) : ℝ) * (1 - ((k + 2 : ℕ) : ℝ)⁻¹) = ((k + 1 : ℕ) : ℝ) := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ hk2_ne]
        push_cast
        ring
      have hL_eq : lyapunovCLM ((s : ℝ)⁻¹ • A) = L := lyapunovCLM_smul _ _
      have hpow_k : (((k + 2 : ℕ) : ℝ) • L) ^ l = (((k + 2 : ℕ) : ℝ) ^ l) • (L ^ l) :=
        smul_pow _ _ _
      have hpow_k1 : (((k + 1 : ℕ) : ℝ) • L) ^ l = (((k + 1 : ℕ) : ℝ) ^ l) • (L ^ l) :=
        smul_pow _ _ _
      rw [hk2, alg1Phi_succ_succ, map_add, map_smul, LinearEquiv.apply_symm_apply, hL_eq]
      rw [map_add, map_smul]
      have hterm1 :
          ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
            ((((k + 2 : ℕ) : ℝ) • L) ^ l)
              (taylorExp l m L (matrixEuclideanEquiv n (alg1Phi l m s A Q (k + 1)))) =
          (NormedSpace.exp (((k + 2 : ℕ) : ℝ) • (L + H)) -
            NormedSpace.exp (L + H) *
              ∑ j ∈ Finset.range l,
                (((k + 1 : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) • (L ^ j))
              (matrixEuclideanEquiv n Q) := by
        rw [hpow_k, smul_apply, smul_smul,
          mul_comm (((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l)), ← mul_pow, hk_rel,
          ← smul_apply, ← hpow_k1,
          taylorExp_eq_exp_add_backwardErrorH l m hball, ← mul_apply_eq_comp,
          ((hcommLexp.smul_left ((k + 1 : ℕ) : ℝ)).pow_left l).eq, mul_apply_eq_comp, ih',
          ← mul_apply_eq_comp, mul_sub]
        have hexp_sum :
            NormedSpace.exp (L + H) * NormedSpace.exp (((k + 1 : ℕ) : ℝ) • (L + H)) =
              NormedSpace.exp (((k + 2 : ℕ) : ℝ) • (L + H)) := by
          have hsc : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
            push_cast
            ring
          rw [← NormedSpace.exp_add_of_commute (Commute.smul_right (Commute.refl _) _)]
          congr 1
          rw [← hsc, add_smul, one_smul]
        rw [hexp_sum]
        congr 2
        refine congr_arg (NormedSpace.exp (L + H) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        have hpow_j : (((k + 1 : ℕ) : ℝ) • L) ^ j = (((k + 1 : ℕ) : ℝ) ^ j) • (L ^ j) :=
          smul_pow _ _ _
        rw [hpow_j, smul_smul, div_eq_mul_inv, mul_comm]
      have hterm2 :
          ((((k + 2 : ℕ) : ℝ) • L) ^ l) (matrixEuclideanEquiv n (alg1C l m s A Q (k + 2))) =
          (NormedSpace.exp (L + H) *
              ∑ j ∈ Finset.range l,
                (((k + 1 : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) • (L ^ j) -
            ∑ j ∈ Finset.range l,
              ((j.factorial : ℝ)⁻¹) • ((((k + 2 : ℕ) : ℝ) • L) ^ j))
              (matrixEuclideanEquiv n Q) := by
        rw [alg1C_eq, map_sum, map_sum]
        have hsum_j :
            (∑ j ∈ Finset.Icc 1 l,
              ((((k + 2 : ℕ) : ℝ) • L) ^ l)
                (matrixEuclideanEquiv n (muCoeff l (k + 2) j • alg1B l m s A Q j))) =
            ∑ j ∈ Finset.Icc 1 l,
              ((((k + 1 : ℕ) : ℝ) ^ (l - j) / ((l - j).factorial : ℝ)) • (L ^ (l - j)) *
                (NormedSpace.exp (L + H) -
                  ∑ i ∈ Finset.range j, ((i.factorial : ℝ)⁻¹) • (L ^ i)))
                (matrixEuclideanEquiv n Q) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
          have hcoeff :
              (((k + 2 : ℕ) : ℝ) ^ l) * muCoeff l (k + 2) j =
                ((k + 1 : ℕ) : ℝ) ^ (l - j) / ((l - j).factorial : ℝ) := by
            rw [muCoeff_def]
            have hpow : ((k + 2 : ℕ) : ℝ) ^ l =
                ((k + 2 : ℕ) : ℝ) ^ (l - j) * ((k + 2 : ℕ) : ℝ) ^ j := by
              rw [← pow_add, Nat.sub_add_cancel hjl]
            rw [hpow, div_eq_mul_inv]
            calc
              (((k + 2 : ℕ) : ℝ) ^ (l - j) * ((k + 2 : ℕ) : ℝ) ^ j) *
                  ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ (l - j) * (((k + 2 : ℕ) : ℝ)⁻¹) ^ j *
                    (((l - j).factorial : ℝ)⁻¹))
                = (((k + 2 : ℕ) : ℝ) * (1 - ((k + 2 : ℕ) : ℝ)⁻¹)) ^ (l - j) *
                    (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)⁻¹) ^ j *
                    (((l - j).factorial : ℝ)⁻¹) := by
                    rw [mul_pow, mul_pow]
                    ring
              _ = ((k + 1 : ℕ) : ℝ) ^ (l - j) * (((l - j).factorial : ℝ)⁻¹) := by
                    rw [hk_rel, mul_inv_cancel₀ hk2_ne, one_pow, mul_one]
          have hLpow : L ^ l = L ^ (l - j) * L ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjl]
          rw [map_smul, map_smul, alg1B_eq, LinearEquiv.apply_symm_apply, hL_eq,
            ← mul_apply_eq_comp, hpow_k, smul_mul_assoc, smul_apply, smul_smul,
            mul_comm (muCoeff l (k + 2) j), hcoeff, hLpow, mul_assoc,
            pow_mul_taylorPhiRec_eq_exp_sub l m hjl hball, ← smul_apply, ← smul_mul_assoc]
        rw [hsum_j, ← sum_apply]
        congr 1
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        · have hrev :
              (∑ j ∈ Finset.Icc 1 l,
                (((k + 1 : ℕ) : ℝ) ^ (l - j) / ((l - j).factorial : ℝ)) • (L ^ (l - j)) *
                  NormedSpace.exp (L + H)) =
              (∑ r ∈ Finset.range l,
                (((k + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)) • (L ^ r)) *
                NormedSpace.exp (L + H) := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_bij (fun j _ ↦ l - j) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_Icc] at hj
              rw [Finset.mem_range]
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              rw [Finset.mem_Icc] at hj₁ hj₂
              omega
            · intro r hr
              rw [Finset.mem_range] at hr
              refine ⟨l - r, ?_, by omega⟩
              rw [Finset.mem_Icc]
              omega
            · intro _ _
              rfl
          rw [hrev]
          have hcomm_sum : Commute
              (∑ r ∈ Finset.range l, (((k + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)) • (L ^ r))
              (NormedSpace.exp (L + H)) :=
            Commute.sum_left _ _ _ fun r _ ↦ (hcommLexp.pow_left r).smul_left _
          exact hcomm_sum.eq
        · have hinner :
              (∑ j ∈ Finset.Icc 1 l,
                (((k + 1 : ℕ) : ℝ) ^ (l - j) / ((l - j).factorial : ℝ)) • (L ^ (l - j)) *
                  ∑ i ∈ Finset.range j, ((i.factorial : ℝ)⁻¹) • (L ^ i)) =
              ∑ j ∈ Finset.Icc 1 l, ∑ i ∈ Finset.range j,
                (((k + 1 : ℕ) : ℝ) ^ (l - j) / (((l - j).factorial : ℝ) * (i.factorial : ℝ))) •
                  (L ^ (l + i - j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i < j := Finset.mem_range.mp hi
            rw [smul_mul_smul_comm, ← pow_add, show l - j + i = l + i - j by omega]
            congr 1
            field_simp
          rw [hinner]
          have hbin := binomial_double_sum_eq l (by omega : 1 ≤ k + 2) L
          rw [show k + 2 - 1 = k + 1 by omega] at hbin
          rw [hbin]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hpow_r : (((k + 2 : ℕ) : ℝ) • L) ^ r = (((k + 2 : ℕ) : ℝ) ^ r) • (L ^ r) :=
            smul_pow _ _ _
          rw [hpow_r, smul_smul, div_eq_mul_inv, mul_comm]
      rw [hterm1, hterm2, ← add_apply, sub_add_sub_cancel]

/-- Cleared-denominator Theorem 1 (`\label{th1}`, Equation `\label{2.11}`):
for $s \ge 1$ and $s^{-1}\mathcal{L}_A \in \Omega_m$,
$\mathcal{L}_A^l \Phi_s^{(l)} = \left(e^{\mathcal{L}_A + \Delta\mathcal{L}_A} -
\sum_{j=0}^{l-1} \frac{1}{j!} \mathcal{L}_A^j\right)[Q]$
with $\Delta\mathcal{L}_A = s h_{m+l}(s^{-1}\mathcal{L}_A)$. -/
theorem thm1_cleared (l m : ℕ) {s : ℕ} (hs : 1 ≤ s) (A Q : Matrix n n ℝ)
    (hOmega : ((s : ℝ)⁻¹ • lyapunovCLM A) ∈ omegaSet l m) :
    let deltaL := (s : ℝ) • backwardErrorH l m ((s : ℝ)⁻¹ • lyapunovCLM A)
    (lyapunovCLM A ^ l) (matrixEuclideanEquiv n (alg1Solve l m s A Q)) =
      (NormedSpace.exp (lyapunovCLM A + deltaL) -
        ∑ j ∈ Finset.range l, ((j.factorial : ℝ)⁻¹) • (lyapunovCLM A ^ j))
          (matrixEuclideanEquiv n Q) := by
  intro deltaL
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := alg1Phi_pow_mul_equiv l m s A Q hOmega hs
  dsimp only at h
  have hsL : (s : ℝ) • ((s : ℝ)⁻¹ • lyapunovCLM A) = lyapunovCLM A := by
    rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  have hsLH :
      (s : ℝ) • (((s : ℝ)⁻¹ • lyapunovCLM A) + backwardErrorH l m ((s : ℝ)⁻¹ • lyapunovCLM A)) =
        lyapunovCLM A + deltaL := by
    rw [smul_add, hsL]
  rw [hsL, hsLH] at h
  exact h

/-- Theorem 1 (`\label{th1}`, Equation `\label{2.11}`): when $\mathcal{L}_A$ is invertible and
$s^{-1}\mathcal{L}_A \in \Omega_m$ ($s \ge 1$), the output $\Phi_s^{(l)}$ of Algorithm 1 satisfies
$\Phi_s^{(l)} = \mathcal{L}_A^{-l} \left(e^{\mathcal{L}_A + \Delta\mathcal{L}_A} -
\sum_{j=0}^{l-1} \mathcal{L}_A^j / j!\right)[Q]$. -/
theorem thm1_quasiBackwardError (l m : ℕ) {s : ℕ} (hs : 1 ≤ s) (A Q : Matrix n n ℝ)
    (hOmega : ((s : ℝ)⁻¹ • lyapunovCLM A) ∈ omegaSet l m)
    (hL : IsUnit (lyapunovCLM A)) :
    let deltaL := (s : ℝ) • backwardErrorH l m ((s : ℝ)⁻¹ • lyapunovCLM A)
    matrixEuclideanEquiv n (alg1Solve l m s A Q) =
      (((hL.unit⁻¹ : (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n))ˣ) :
        EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) ^ l *
        (NormedSpace.exp (lyapunovCLM A + deltaL) -
          ∑ j ∈ Finset.range l, ((j.factorial : ℝ)⁻¹) • (lyapunovCLM A ^ j)))
            (matrixEuclideanEquiv n Q) := by
  intro deltaL
  have h := thm1_cleared l m hs A Q hOmega
  dsimp only at h
  rw [mul_apply_eq_comp, ← h, ← mul_apply_eq_comp,
    isUnit_inv_pow_mul_pow hL l, one_apply_eq_self]

end Theorem1

end Papers.arxiv_2212_02408
