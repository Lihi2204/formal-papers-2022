module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_08647.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Moments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eigenfunction Identities and Asymptotics for the $(n, k)$-Bernoulli–Laplace Model

Spectral identities and asymptotic expansions for $f_1, f_2, f_3$ of the $(n, k)$-Bernoulli–Laplace
chain (`mixing_penultimate.tex`, `arXiv:2203.08647`, Sec. 3.1 & 6):
* `sum_blStepProb_mul_blEigen1`, `sum_blStepProb_mul_blEigen2`, `sum_blMatrix_pow_mul_blEigen1`,
  `sum_blMatrix_pow_mul_blEigen2`, `sum_blMatrix_pow_mul_blEigen1_sq`.
* `sum_blStationary_mul_blEigen1`, `sum_blStationary_mul_blEigen2`,
  `abs_blEigen2_le_of_abs_sub_half_le`, `blEigen2_isBigO`.
* `blH1`, `blH2`, `blDelta`, `blDelta'`, `blDelta''`, `abs_blDelta'_le`, `abs_blDelta''_le`,
  `blEigen1_pow_taylor`, `blEigen2_pow_taylor`, `blEigen3_pow_taylor`
  (, repaired , repaired ), and
  `tendsto_blEigen1_pow_div`, `tendsto_blEigen2_pow_div`, `tendsto_blEigen3_pow_div`.
-/

@[expose] public section

open scoped Asymptotics BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2203_08647

private lemma blEigen1_eq (n : ℕ) (x : ℝ) : blEigen1 n x = 1 - 2 * x / n := rfl
private lemma blEigen2_eq (n : ℕ) (x : ℝ) :
    blEigen2 n x = 1 - 2 * (2 * (n : ℝ) - 1) * x / (n : ℝ) ^ 2 +
      2 * (2 * (n : ℝ) - 1) * x * (x - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := rfl
private lemma blEigen3_eq (n : ℕ) (x : ℝ) :
    blEigen3 n x = 1 - 2 * x * ((n : ℝ) - x) / (n : ℝ) ^ 2 := rfl

/-! ### 1. Hypergeometric Moments and Eigenfunction Identities -/

private lemma sum_hgWeight_eq_one {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∑ i ∈ Finset.range (m + 1), (hypergeometricWeight N K m i).toReal = 1 := by
  have h := congrArg ENNReal.toReal (sum_hypergeometricWeight hK hm)
  rwa [ENNReal.toReal_sum (fun i _ ↦ hypergeometricWeight_ne_top N K m i hm),
    ENNReal.toReal_one] at h

private lemma sum_hgWeight_mul {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∑ i ∈ Finset.range (m + 1), (hypergeometricWeight N K m i).toReal * (i : ℝ) =
      (m : ℝ) * (K : ℝ) / (N : ℝ) := by
  have h := integral_descFactorial_hypergeometricMeasure hK hm 1
  rw [integral_hypergeometricMeasure (fun i : ℕ ↦ (i.descFactorial 1 : ℝ)) hK] at h
  simpa [Nat.descFactorial_one, smul_eq_mul] using h

private lemma sum_hgWeight_mul_sub_one {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∑ i ∈ Finset.range (m + 1),
        (hypergeometricWeight N K m i).toReal * ((i : ℝ) * ((i : ℝ) - 1)) =
      ((m : ℝ) * ((m : ℝ) - 1)) * ((K : ℝ) * ((K : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have h := integral_descFactorial_hypergeometricMeasure hK hm 2
  rw [integral_hypergeometricMeasure (fun i : ℕ ↦ (i.descFactorial 2 : ℝ)) hK] at h
  have hcast (a : ℕ) : ((a.descFactorial 2 : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
    cases a with
    | zero => simp
    | succ a => rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  simp only [hcast, smul_eq_mul] at h; exact h

private lemma sum_blStepProb_mul {n k : ℕ} (hk : k ≤ n) (x : Fin (n + 1)) (g : ℝ → ℝ) :
    ∑ y : Fin (n + 1), blStepProb n k x y * g y =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (hypergeometricWeight n x k i).toReal * (hypergeometricWeight n (n - x) k j).toReal *
          g ((x : ℝ) - (i : ℝ) + (j : ℝ)) := by
  classical
  simp only [blStepProb_of_le hk, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hsupp : hypergeometricWeight n x k i ≠ 0 ∧ hypergeometricWeight n (n - x) k j ≠ 0
  · obtain ⟨hix, _, _⟩ := (hypergeometricWeight_ne_zero_iff n x k i).mp hsupp.1
    obtain ⟨hjnx, _, _⟩ := (hypergeometricWeight_ne_zero_iff n (n - x) k j).mp hsupp.2
    have hxle : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
    let y₀ : Fin (n + 1) := ⟨(x : ℕ) - i + j, Nat.lt_succ_of_le (by omega)⟩
    rw [Finset.sum_eq_single y₀]
    · have hy₀ : ((y₀ : ℕ) : ℝ) = (x : ℝ) - (i : ℝ) + (j : ℝ) := by
        dsimp [y₀]; rw [Nat.cast_add, Nat.cast_sub hix]
      simp [y₀, show (x : ℕ) + j = ((x : ℕ) - i + j) + i by omega, hy₀]
    · intro y _ hyne
      simp [show (x : ℕ) + j ≠ (y : ℕ) + i from fun h ↦ hyne (by ext; dsimp [y₀]; omega)]
    · intro hmem; exact absurd (Finset.mem_univ y₀) hmem
  · rw [not_and_or, not_ne_iff, not_ne_iff] at hsupp
    rcases hsupp with h0 | h0 <;> simp [h0]

/-- One-step eigenfunction identity for $f_1$. -/
theorem sum_blStepProb_mul_blEigen1 {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), blStepProb n k x y * blEigen1 n y = blEigen1 n k * blEigen1 n x := by
  have hxle : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_blStepProb_mul hk]
  have h1i := sum_hgWeight_eq_one hxle hk; have h1j := sum_hgWeight_eq_one (Nat.sub_le n x) hk
  have hmi := sum_hgWeight_mul hxle hk; have hmj := sum_hgWeight_mul (Nat.sub_le n x) hk
  rw [Nat.cast_sub hxle] at hmj
  have hterm (i j : ℕ) :
      (hypergeometricWeight n x k i).toReal * (hypergeometricWeight n (n - x) k j).toReal *
        blEigen1 n ((x : ℝ) - (i : ℝ) + (j : ℝ)) =
      blEigen1 n x * ((hypergeometricWeight n x k i).toReal *
          (hypergeometricWeight n (n - x) k j).toReal) +
        (2 / (n : ℝ)) * (((hypergeometricWeight n x k i).toReal * (i : ℝ)) *
          (hypergeometricWeight n (n - x) k j).toReal) -
        (2 / (n : ℝ)) * ((hypergeometricWeight n x k i).toReal *
          ((hypergeometricWeight n (n - x) k j).toReal * (j : ℝ))) := by
    simp only [blEigen1_eq]; field_simp [hn0]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h1j, mul_one, h1i, hmi, hmj]
  simp only [blEigen1_eq]; field_simp [hn0]; ring

/-- One-step eigenfunction identity for $f_2$. -/
theorem sum_blStepProb_mul_blEigen2 {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), blStepProb n k x y * blEigen2 n y = blEigen2 n k * blEigen2 n x := by
  have hxle : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [sum_blStepProb_mul hk]
  have h1i := sum_hgWeight_eq_one hxle hk; have h1j := sum_hgWeight_eq_one (Nat.sub_le n x) hk
  have hmi := sum_hgWeight_mul hxle hk; have hmj := sum_hgWeight_mul (Nat.sub_le n x) hk
  have hm2i := sum_hgWeight_mul_sub_one hxle hk
  have hm2j := sum_hgWeight_mul_sub_one (Nat.sub_le n x) hk
  rw [Nat.cast_sub hxle] at hmj hm2j
  set A : ℝ := 2 * (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2
  set B : ℝ := 2 * (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))
  have hterm (i j : ℕ) :
      (hypergeometricWeight n x k i).toReal * (hypergeometricWeight n (n - x) k j).toReal *
        blEigen2 n ((x : ℝ) - (i : ℝ) + (j : ℝ)) =
      blEigen2 n x * ((hypergeometricWeight n x k i).toReal *
          (hypergeometricWeight n (n - x) k j).toReal) +
        (A - 2 * B * ((x : ℝ) - 1)) * (((hypergeometricWeight n x k i).toReal * (i : ℝ)) *
          (hypergeometricWeight n (n - x) k j).toReal) +
        (2 * B * (x : ℝ) - A) * ((hypergeometricWeight n x k i).toReal *
          ((hypergeometricWeight n (n - x) k j).toReal * (j : ℝ))) +
        B * (((hypergeometricWeight n x k i).toReal * ((i : ℝ) * ((i : ℝ) - 1))) *
          (hypergeometricWeight n (n - x) k j).toReal) +
        B * ((hypergeometricWeight n x k i).toReal *
          ((hypergeometricWeight n (n - x) k j).toReal * ((j : ℝ) * ((j : ℝ) - 1)))) -
        (2 * B) * (((hypergeometricWeight n x k i).toReal * (i : ℝ)) *
          ((hypergeometricWeight n (n - x) k j).toReal * (j : ℝ))) := by
    simp only [blEigen2_eq, A, B]; field_simp [hn0, hn1]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h1j, mul_one, h1i, hmi, hmj, hm2i, hm2j]
  simp only [blEigen2_eq, A, B]; field_simp [hn0, hn1]; ring

private lemma sum_blMatrix_pow_mul_eigen {n k : ℕ} {g : Fin (n + 1) → ℝ} {ev : ℝ}
    (hg : ∀ x : Fin (n + 1), ∑ y : Fin (n + 1), blStepProb n k x y * g y = ev * g x)
    (t : ℕ) (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), (blMatrix n k ^ t) x y * g y = ev ^ t * g x := by
  induction t generalizing x with
  | zero => simp [pow_zero, Matrix.one_apply]
  | succ t ih =>
    calc ∑ y : Fin (n + 1), (blMatrix n k ^ (t + 1)) x y * g y
        = ∑ z : Fin (n + 1),
            blStepProb n k x z * ∑ y : Fin (n + 1), (blMatrix n k ^ t) z y * g y := by
          simp_rw [pow_succ', Matrix.mul_apply, blMatrix_apply, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ev ^ (t + 1) * g x := by
          simp_rw [ih, mul_left_comm (blStepProb n k x _), ← Finset.mul_sum, hg x]; ring

/-- Multi-step eigenfunction identity for $f_1$. -/
theorem sum_blMatrix_pow_mul_blEigen1 {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (t : ℕ)
    (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), (blMatrix n k ^ t) x y * blEigen1 n y = blEigen1 n k ^ t * blEigen1 n x :=
  sum_blMatrix_pow_mul_eigen (sum_blStepProb_mul_blEigen1 hn hk) t x

/-- Multi-step eigenfunction identity for $f_2$. -/
theorem sum_blMatrix_pow_mul_blEigen2 {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (t : ℕ)
    (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), (blMatrix n k ^ t) x y * blEigen2 n y = blEigen2 n k ^ t * blEigen2 n x :=
  sum_blMatrix_pow_mul_eigen (sum_blStepProb_mul_blEigen2 hn hk) t x

/-- Second-moment identity for $f_1(X_t)$. -/
theorem sum_blMatrix_pow_mul_blEigen1_sq {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (t : ℕ)
    (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), (blMatrix n k ^ t) x y * blEigen1 n y ^ 2 =
      1 / (2 * (n : ℝ) - 1) +
        (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * (blEigen2 n k ^ t * blEigen2 n x) := by
  have hrow : ∑ y : Fin (n + 1), (blMatrix n k ^ t) x y = 1 := by
    simpa using sum_blMatrix_pow_mul_eigen (g := fun _ ↦ (1 : ℝ)) (ev := 1)
      (fun z ↦ by simpa using sum_blStepProb n k z) t x
  simp_rw [blEigen1_sq_eq hn, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_left_comm, ← Finset.mul_sum, hrow, one_mul, sum_blMatrix_pow_mul_blEigen2 hn hk t x]

/-- Orthogonality of $f_1$ to the stationary distribution $\pi_n$. -/
theorem sum_blStationary_mul_blEigen1 {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin (n + 1), blStationary n x * blEigen1 n x = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := sum_hgWeight_eq_one (N := 2 * n) (K := n) (m := n) (by omega) (by omega)
  have hm := sum_hgWeight_mul (N := 2 * n) (K := n) (m := n) (by omega) (by omega)
  simp only [blStationary_def, Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ (hypergeometricWeight (2 * n) n n i).toReal * blEigen1 n i)]
  have hterm (i : ℕ) : (hypergeometricWeight (2 * n) n n i).toReal * blEigen1 n i =
      (hypergeometricWeight (2 * n) n n i).toReal -
        (2 / (n : ℝ)) * ((hypergeometricWeight (2 * n) n n i).toReal * (i : ℝ)) := by
    simp only [blEigen1_eq]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hm, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hn0]; ring

/-- Orthogonality of $f_2$ to the stationary distribution $\pi_n$. -/
theorem sum_blStationary_mul_blEigen2 {n : ℕ} (hn : 2 ≤ n) :
    ∑ x : Fin (n + 1), blStationary n x * blEigen2 n x = 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ⟨hn0, hn1, h2n1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ 2 * (n : ℝ) - 1 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have h1 := sum_hgWeight_eq_one (N := 2 * n) (K := n) (m := n) (by omega) (by omega)
  have hm := sum_hgWeight_mul (N := 2 * n) (K := n) (m := n) (by omega) (by omega)
  have hm2 := sum_hgWeight_mul_sub_one (N := 2 * n) (K := n) (m := n) (by omega) (by omega)
  simp only [blStationary_def, Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ (hypergeometricWeight (2 * n) n n i).toReal * blEigen2 n i)]
  have hterm (i : ℕ) : (hypergeometricWeight (2 * n) n n i).toReal * blEigen2 n i =
      (hypergeometricWeight (2 * n) n n i).toReal -
        (2 * (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2) *
          ((hypergeometricWeight (2 * n) n n i).toReal * (i : ℝ)) +
        (2 * (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
          ((hypergeometricWeight (2 * n) n n i).toReal * ((i : ℝ) * ((i : ℝ) - 1))) := by
    simp only [blEigen2_eq]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1, hm, hm2, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hn0, hn1, h2n1]; ring

/-- Quadratic near-center bound for $f_2$ using the exact constant term
$n^2 / 2$ in the numerator (valid for all $n \ge 2$). -/
theorem abs_blEigen2_le_of_abs_sub_half_le {n : ℕ} (hn : 2 ≤ n) {q C x : ℝ}
    (hC : 0 ≤ C) (hlog : 0 ≤ Real.log n)
    (hx : |x - (n : ℝ) / 2| ≤ C * Real.sqrt n * (Real.log n) ^ (q / 2)) :
    |blEigen2 n x| ≤
      (2 * (2 * (n : ℝ) - 1) * C ^ 2 * n * (Real.log n) ^ q + (n : ℝ) ^ 2 / 2) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n1_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hid : blEigen2 n x =
      (2 * (2 * (n : ℝ) - 1) * (x - (n : ℝ) / 2) ^ 2 - (n : ℝ) ^ 2 / 2) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    have ⟨hn0, hn1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨by linarith, by linarith⟩
    simp only [blEigen2_eq]; field_simp [hn0, hn1]; ring
  have hrpow : ((Real.log n) ^ (q / 2)) ^ 2 = (Real.log n) ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]; norm_num
  have hsq : (x - (n : ℝ) / 2) ^ 2 ≤ C ^ 2 * (n : ℝ) * (Real.log n) ^ q := by
    calc (x - (n : ℝ) / 2) ^ 2 ≤ (C * Real.sqrt n * (Real.log n) ^ (q / 2)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = C ^ 2 * (n : ℝ) * (Real.log n) ^ q := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), hrpow]
  rw [hid, abs_div, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have := mul_nonneg hC hC
  have hmul : 2 * (2 * (n : ℝ) - 1) * (x - (n : ℝ) / 2) ^ 2 ≤
      2 * (2 * (n : ℝ) - 1) * (C ^ 2 * (n : ℝ) * (Real.log n) ^ q) := by gcongr
  calc |2 * (2 * (n : ℝ) - 1) * (x - (n : ℝ) / 2) ^ 2 - (n : ℝ) ^ 2 / 2|
      ≤ |2 * (2 * (n : ℝ) - 1) * (x - (n : ℝ) / 2) ^ 2| + |(n : ℝ) ^ 2 / 2| := abs_sub _ _
    _ = 2 * (2 * (n : ℝ) - 1) * (x - (n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ 2 * (2 * (n : ℝ) - 1) * C ^ 2 * n * (Real.log n) ^ q + (n : ℝ) ^ 2 / 2 := by linarith

/-- Asymptotic bound $f_2(X_0(n)) = O(n^{-1} (\log n)^q)$ for near-center sequences. -/
theorem blEigen2_isBigO {q : ℝ} (hq : 0 ≤ q) {x : ℕ → ℝ}
    (hx : (fun n : ℕ ↦ x n - (n : ℝ) / 2) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt n * (Real.log n) ^ (q / 2))) :
    (fun n : ℕ ↦ blEigen2 n (x n)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Real.log n) ^ q) := by
  obtain ⟨C, hC0, hC⟩ := hx.exists_nonneg
  have hexp3 : Real.exp 1 ≤ 3 := by
    have hb := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, abs_le] at hb; norm_num at hb; linarith
  rw [Asymptotics.isBigO_iff]; refine ⟨8 * C ^ 2 + 1, ?_⟩
  filter_upwards [hC.bound, eventually_ge_atTop 3] with n hxn hn3
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr (hexp3.trans hnR)
  have hlog_nn : 0 ≤ Real.log n := by linarith
  have hrpow_q_ge : 1 ≤ (Real.log n) ^ q := Real.one_le_rpow hlog1 hq
  have hxn' : |x n - (n : ℝ) / 2| ≤ C * Real.sqrt n * (Real.log n) ^ (q / 2) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hlog_nn _))] at hxn
    simpa [mul_assoc] using hxn
  have hbound := abs_blEigen2_le_of_abs_sub_half_le (by omega) hC0 hlog_nn hxn'
  have hden : (1 / 2 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by nlinarith
  have hnum : 2 * (2 * (n : ℝ) - 1) * C ^ 2 * n * (Real.log n) ^ q + (n : ℝ) ^ 2 / 2 ≤
      (4 * C ^ 2 + 1 / 2) * (n : ℝ) ^ 2 * (Real.log n) ^ q := by
    have := mul_le_mul_of_nonneg_right
      (show 2 * (2 * (n : ℝ) - 1) * C ^ 2 * n ≤ 4 * C ^ 2 * (n : ℝ) ^ 2 by nlinarith)
      (by positivity : 0 ≤ (Real.log n) ^ q)
    nlinarith [sq_nonneg (n : ℝ)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (by positivity))]
  calc |blEigen2 n (x n)|
      ≤ (2 * (2 * (n : ℝ) - 1) * C ^ 2 * n * (Real.log n) ^ q + (n : ℝ) ^ 2 / 2) /
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := hbound
    _ ≤ ((4 * C ^ 2 + 1 / 2) * (n : ℝ) ^ 2 * (Real.log n) ^ q) / ((1 / 2 : ℝ) * (n : ℝ) ^ 3) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (8 * C ^ 2 + 1) * ((n : ℝ)⁻¹ * (Real.log n) ^ q) := by
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn0]; ring

/-! ### 2. Perturbation Bounds and Eigenvalue Power Expansions -/

/-- Auxiliary parameter $h_1(k) = (1 - f_2(k)) / 2$. -/
noncomputable def blH1 (n : ℕ) (k : ℝ) : ℝ := (1 - blEigen2 n k) / 2
/-- Limiting parameter $h_2(\lambda) = (1 - (1 - 2\lambda)^2) / 2$. -/
noncomputable def blH2 (lam : ℝ) : ℝ := (1 - (1 - 2 * lam) ^ 2) / 2
/-- First swap-rate deviation $\Delta_n = k(n)/n - \lambda$. -/
noncomputable def blDelta (k : ℕ → ℕ) (lam : ℝ) (n : ℕ) : ℝ := (k n : ℝ) / n - lam
/-- Second swap-rate deviation $\Delta_n' = h_1(k(n)) - h_2(\lambda)$. -/
noncomputable def blDelta' (k : ℕ → ℕ) (lam : ℝ) (n : ℕ) : ℝ := blH1 n (k n) - blH2 lam
/-- Third swap-rate deviation $\Delta_n'' = \frac{k(n)(n - k(n))}{n^2} - (\lambda - \lambda^2)$. -/
noncomputable def blDelta'' (k : ℕ → ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2 - (lam - lam ^ 2)

/-- Unfolding formula for `blH1`. -/
theorem blH1_def (n : ℕ) (k : ℝ) : blH1 n k = (1 - blEigen2 n k) / 2 := rfl
/-- Unfolding formula for `blH2`. -/
theorem blH2_def (lam : ℝ) : blH2 lam = (1 - (1 - 2 * lam) ^ 2) / 2 := rfl
/-- Unfolding formula for `blDelta`. -/
theorem blDelta_def (k : ℕ → ℕ) (lam : ℝ) (n : ℕ) :
    blDelta k lam n = (k n : ℝ) / n - lam := rfl
/-- Unfolding formula for `blDelta'`. -/
theorem blDelta'_def (k : ℕ → ℕ) (lam : ℝ) (n : ℕ) :
    blDelta' k lam n = blH1 n (k n) - blH2 lam := rfl
/-- Unfolding formula for `blDelta''`. -/
theorem blDelta''_def (k : ℕ → ℕ) (lam : ℝ) (n : ℕ) :
    blDelta'' k lam n = (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2 - (lam - lam ^ 2) := rfl

/-- Bound $|\Delta_n''| \le |\Delta_n|$. -/
theorem abs_blDelta''_le {k : ℕ → ℕ} {lam : ℝ} {n : ℕ} (hn : 1 ≤ n) (hk : k n ≤ n)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) : |blDelta'' k lam n| ≤ |blDelta k lam n| := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk0 : 0 ≤ (k n : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hk1 : (k n : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
  rw [show blDelta'' k lam n = blDelta k lam n * (1 - (k n : ℝ) / n - lam) by
    simp only [blDelta'', blDelta]; field_simp [hn0]; ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)).trans_eq (mul_one _)

/-- Bound $|\Delta_n'| \le 2|\Delta_n| + \frac{2}{n - 1}$. -/
theorem abs_blDelta'_le {k : ℕ → ℕ} {lam : ℝ} {n : ℕ} (hn : 2 ≤ n) (hk : k n ≤ n)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    |blDelta' k lam n| ≤ 2 * |blDelta k lam n| + 2 / ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hkR : (k n : ℝ) ≤ n := by exact_mod_cast hk
  have hid : blDelta' k lam n = 2 * blDelta'' k lam n +
      ((k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2) / ((n : ℝ) - 1) := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    simp only [blDelta', blH1, blEigen2_eq, blH2, blDelta'']; field_simp [hn0, hn1_pos.ne']; ring
  have hq_nn : 0 ≤ (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkR)) (sq_nonneg _)
  have hq_le : (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith [Nat.cast_nonneg (α := ℝ) (k n)]
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (div_nonneg hq_nn hn1_pos.le)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (abs_blDelta''_le (by omega) hk hlam0.le (by linarith)) (by norm_num))
    (div_le_div_of_nonneg_right hq_le hn1_pos.le)

private lemma log_sub_taylor_bound {a b : ℝ} (hb : b < 1 / 2)
    (hab : |a - b| ≤ (1 - 2 * b) / 4) :
    |Real.log (1 - 2 * a) - Real.log (1 - 2 * b) + 2 / (1 - 2 * b) * (a - b)| ≤
      8 / (1 - 2 * b) ^ 2 * (a - b) ^ 2 := by
  set c : ℝ := 1 - 2 * b; have hc : 0 < c := by dsimp [c]; linarith
  set s : Set ℝ := Set.Icc (b - |a - b|) (b + |a - b|)
  let h : ℝ → ℝ := fun x ↦ Real.log (1 - 2 * x) - Real.log c + 2 / c * (x - b)
  let h' : ℝ → ℝ := fun x ↦ -4 * (x - b) / ((1 - 2 * x) * c)
  have hderiv : ∀ x ∈ s, HasDerivWithinAt h (h' x) s x := by
    intro x hx
    have hx_sub : 1 - 2 * x ≠ 0 := by have := hx.2; dsimp [c] at hc hab; linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 1
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 / c * (y - b)) (2 / c) x := by
      simpa using ((hasDerivAt_id' x).sub_const b).const_mul (2 / c)
    have hsum := (((Real.hasDerivAt_log hx_sub).comp x hd1).sub_const (Real.log c)).add hd3
    rw [show (1 - 2 * x)⁻¹ * (-2) + 2 / c = h' x by
      dsimp [h', c] at hx_sub hc ⊢; field_simp [hx_sub, hc.ne']; ring] at hsum
    exact hsum.hasDerivWithinAt
  have hbound : ∀ x ∈ s, ‖h' x‖ ≤ 8 / c ^ 2 * |a - b| := by
    intro x hx
    have hxb : |x - b| ≤ |a - b| := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h1x : c / 2 ≤ 1 - 2 * x := by have := hx.2; dsimp [c] at hab ⊢; linarith
    have hden : c ^ 2 / 2 ≤ (1 - 2 * x) * c := by nlinarith
    rw [Real.norm_eq_abs]; dsimp [h']
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (mul_pos (by linarith) hc)]
    calc 4 * |x - b| / ((1 - 2 * x) * c) ≤ 4 * |a - b| / (c ^ 2 / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = 8 / c ^ 2 * |a - b| := by field_simp [hc.ne']; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := b) (y := a) hderiv hbound
    (convex_Icc _ _) ⟨by linarith [abs_nonneg (a - b)], by linarith [abs_nonneg (a - b)]⟩
    ⟨by linarith [neg_abs_le (a - b)], by linarith [le_abs_self (a - b)]⟩
  rw [show h b = 0 by dsimp [h, c]; simp, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |h a| ≤ 8 / c ^ 2 * |a - b| * |a - b| := hmvt
    _ = 8 / (1 - 2 * b) ^ 2 * (a - b) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma tendsto_abs_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, |f n| ≤ ε := by
  filter_upwards [(tendsto_order.mp hf).1 (-ε) (by linarith),
    (tendsto_order.mp hf).2 ε hε] with n h1 h2
  rw [abs_le]; exact ⟨h1.le, h2.le⟩

private lemma taylor_pow_master {a : ℕ → ℝ} {b : ℝ} {t : ℕ → ℕ} (hb : b < 1 / 2)
    (ha : Tendsto a atTop (𝓝 b))
    (hta : Tendsto (fun n : ℕ ↦ (t n : ℝ) * (a n - b)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ (1 - 2 * a n) ^ t n -
      (1 - 2 * b) ^ t n * (1 - 2 * (t n : ℝ) * (a n - b) / (1 - 2 * b))) =O[atTop]
    (fun n : ℕ ↦ (1 - 2 * b) ^ t n * ((t n : ℝ) ^ 2 * (a n - b) ^ 2)) := by
  set c : ℝ := 1 - 2 * b; have hc : 0 < c := by dsimp [c]; linarith
  set K : ℝ := 8 / c ^ 2 + (2 / c + 8 / c ^ 2) ^ 2
  rw [Asymptotics.isBigO_iff]; refine ⟨K, ?_⟩
  have hsub0 : Tendsto (fun n : ℕ ↦ a n - b) atTop (𝓝 0) := by
    simpa using ha.sub (tendsto_const_nhds (x := b))
  have hv_norm :
      Tendsto (fun n : ℕ ↦ (2 / c + 8 / c ^ 2) * |(t n : ℝ) * (a n - b)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 / c + 8 / c ^ 2)).mul
      (tendsto_zero_iff_norm_tendsto_zero.mp hta)
  filter_upwards [tendsto_abs_le_of_tendsto_zero hsub0 (by positivity : 0 < c / 4),
    tendsto_abs_le_of_tendsto_zero hta zero_lt_one,
    (tendsto_order.mp hv_norm).2 1 zero_lt_one] with n hab h2 hbn
  have hlog := log_sub_taylor_bound hb hab
  have htm : (t n : ℝ) ≤ (t n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self (t n)
  have hdiff : |(t n : ℝ) * (Real.log (1 - 2 * a n) - Real.log c) -
      (-2 * (t n : ℝ) * (a n - b) / c)| ≤ 8 / c ^ 2 * ((t n : ℝ) * (a n - b)) ^ 2 := by
    rw [show (t n : ℝ) * (Real.log (1 - 2 * a n) - Real.log c) - (-2 * (t n : ℝ) * (a n - b) / c) =
        (t n : ℝ) * (Real.log (1 - 2 * a n) - Real.log c + 2 / c * (a n - b)) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg (t n))]
    calc (t n : ℝ) * |Real.log (1 - 2 * a n) - Real.log c + 2 / c * (a n - b)|
        ≤ (t n : ℝ) * (8 / c ^ 2 * (a n - b) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ 8 / c ^ 2 * ((t n : ℝ) ^ 2 * (a n - b) ^ 2) := by
          rw [show (t n : ℝ) * (8 / c ^ 2 * (a n - b) ^ 2) =
            8 / c ^ 2 * ((t n : ℝ) * (a n - b) ^ 2) by ring]; gcongr
      _ = 8 / c ^ 2 * ((t n : ℝ) * (a n - b)) ^ 2 := by ring
  have hv : |-2 * (t n : ℝ) * (a n - b) / c| = 2 / c * |(t n : ℝ) * (a n - b)| := by
    rw [abs_div, abs_of_pos hc, show -2 * (t n : ℝ) * (a n - b) =
      (-2) * ((t n : ℝ) * (a n - b)) by ring, abs_mul]; norm_num; ring
  have hsq1 : ((t n : ℝ) * (a n - b)) ^ 2 ≤ |(t n : ℝ) * (a n - b)| := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((t n : ℝ) * (a n - b))]
  have htri1 := abs_add_le
    ((t n : ℝ) * (Real.log (1 - 2 * a n) - Real.log c) - (-2 * (t n : ℝ) * (a n - b) / c))
    (-2 * (t n : ℝ) * (a n - b) / c); rw [sub_add_cancel] at htri1
  have h8c : 0 ≤ 8 / c ^ 2 := by positivity
  have hu_le_v : |(t n : ℝ) * (Real.log (1 - 2 * a n) - Real.log c)| ≤
      (2 / c + 8 / c ^ 2) * |(t n : ℝ) * (a n - b)| := by nlinarith
  have ha_pos : 0 < 1 - 2 * a n := by
    have : a n ≤ b + |a n - b| := by linarith [le_abs_self (a n - b)]
    dsimp [c] at hc hab; linarith
  set u : ℝ := (t n : ℝ) * (Real.log (1 - 2 * a n) - Real.log c)
  set v : ℝ := -2 * (t n : ℝ) * (a n - b) / c
  have hexp_eq : (1 - 2 * a n) ^ t n = c ^ t n * Real.exp u := by
    have hdiv : ((1 - 2 * a n) / c) ^ t n = Real.exp u := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.exp_log (div_pos ha_pos hc), ← Real.exp_mul,
        Real.log_div ha_pos.ne' hc.ne', mul_comm]
    rw [← hdiv, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hc.ne')]
  have hexp_rem : |Real.exp u - (1 + v)| ≤ K * ((t n : ℝ) ^ 2 * (a n - b) ^ 2) := by
    have he1 : |Real.exp u - (1 + u)| ≤ u ^ 2 := by
      have hb := Real.exp_bound (hu_le_v.trans hbn.le) (n := 2) (by norm_num)
      simp [Finset.sum_range_succ] at hb; exact hb.trans (by nlinarith [sq_nonneg u])
    have husq : u ^ 2 ≤ (2 / c + 8 / c ^ 2) ^ 2 * ((t n : ℝ) * (a n - b)) ^ 2 := by
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ ≤ ((2 / c + 8 / c ^ 2) * |(t n : ℝ) * (a n - b)|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hu_le_v 2
        _ = (2 / c + 8 / c ^ 2) ^ 2 * ((t n : ℝ) * (a n - b)) ^ 2 := by rw [mul_pow, sq_abs]
    have htri2 := abs_add_le (Real.exp u - (1 + u)) (u - v)
    rw [show Real.exp u - (1 + u) + (u - v) = Real.exp u - (1 + v) by ring] at htri2
    calc |Real.exp u - (1 + v)| ≤ |Real.exp u - (1 + u)| + |u - v| := htri2
      _ ≤ (2 / c + 8 / c ^ 2) ^ 2 * ((t n : ℝ) * (a n - b)) ^ 2 +
            8 / c ^ 2 * ((t n : ℝ) * (a n - b)) ^ 2 := add_le_add (he1.trans husq) hdiff
      _ = K * ((t n : ℝ) ^ 2 * (a n - b) ^ 2) := by dsimp [K]; ring
  have hfac : (1 - 2 * a n) ^ t n - c ^ t n * (1 - 2 * (t n : ℝ) * (a n - b) / c) =
      c ^ t n * (Real.exp u - (1 + v)) := by rw [hexp_eq]; dsimp [v]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (pow_pos hc _),
    abs_of_nonneg (mul_nonneg (pow_pos hc _).le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact (mul_le_mul_of_nonneg_left hexp_rem (pow_pos hc _).le).trans_eq (by ring)

private lemma tendsto_pow_div_one {a : ℕ → ℝ} {b : ℝ} {t : ℕ → ℕ} (hb : b < 1 / 2)
    (ha : Tendsto a atTop (𝓝 b))
    (hta : Tendsto (fun n : ℕ ↦ (t n : ℝ) * (a n - b)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 - 2 * a n) ^ t n / (1 - 2 * b) ^ t n) atTop (𝓝 1) := by
  set c : ℝ := 1 - 2 * b; have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨K, _, hK⟩ := (taylor_pow_master hb ha hta).exists_nonneg
  have hlin : Tendsto (fun n : ℕ ↦ -2 * (t n : ℝ) * (a n - b) / c) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := -2 / c)).mul hta using 1; · ext n; ring
    · simp
  have hquad : Tendsto (fun n : ℕ ↦ K * ((t n : ℝ) ^ 2 * (a n - b) ^ 2)) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := K)).mul (hta.mul hta) using 1; · ext n; ring
    · simp
  have hsum_lim : Tendsto (fun n : ℕ ↦ K * ((t n : ℝ) ^ 2 * (a n - b) ^ 2) +
      ‖-2 * (t n : ℝ) * (a n - b) / c‖) atTop (𝓝 0) := by
    simpa using hquad.add (tendsto_zero_iff_norm_tendsto_zero.mp hlin)
  have hdiff0 : Tendsto (fun n : ℕ ↦ (1 - 2 * a n) ^ t n / c ^ t n - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim)
    filter_upwards [hK.bound] with n hKn
    have hsplit : (1 - 2 * a n) ^ t n / c ^ t n - 1 =
        ((1 - 2 * a n) ^ t n - c ^ t n * (1 - 2 * (t n : ℝ) * (a n - b) / c)) / c ^ t n +
          (-2 * (t n : ℝ) * (a n - b) / c) := by field_simp [pow_ne_zero _ hc.ne']; ring
    rw [Real.norm_eq_abs, hsplit]
    have hq_div :
        |((1 - 2 * a n) ^ t n - c ^ t n * (1 - 2 * (t n : ℝ) * (a n - b) / c)) / c ^ t n| ≤
          K * ((t n : ℝ) ^ 2 * (a n - b) ^ 2) := by
      rw [abs_div, abs_of_pos (pow_pos hc _), div_le_iff₀ (pow_pos hc _)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hc _),
        abs_of_nonneg (mul_nonneg (sq_nonneg (t n : ℝ)) (sq_nonneg (a n - b)))] at hKn
      dsimp [c] at hKn; linarith [show K * (c ^ t n * ((t n : ℝ) ^ 2 * (a n - b) ^ 2)) =
        K * ((t n : ℝ) ^ 2 * (a n - b) ^ 2) * c ^ t n by ring]
    exact (abs_add_le _ _).trans (by rw [Real.norm_eq_abs]; gcongr)
  simpa using hdiff0.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma blSwapAssump_eventually_le {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∀ᶠ n : ℕ in atTop, k n ≤ n := by
  obtain ⟨_, _, _, ⟨_, ⟨_, hδ1⟩, hδ⟩, _⟩ := hk
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hklt := (hδ n hn3).2; rw [div_lt_iff₀ hn_pos] at hklt
  have hkR : (k n : ℝ) ≤ (n : ℝ) := by nlinarith [mul_pos (sub_pos.mpr hδ1) hn_pos]
  exact Nat.cast_le.mp hkR

private lemma tendsto_mul_blDeltas {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ}
    (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    Tendsto (fun n : ℕ ↦ (t n : ℝ) * blDelta k lam n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (t n : ℝ) * blDelta' k lam n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (t n : ℝ) * blDelta'' k lam n) atTop (𝓝 0) := by
  have hkn_le := blSwapAssump_eventually_le hk; obtain ⟨hlam0, hlam1, _, _, hdlog⟩ := hk
  have hdlog' : Tendsto (fun n : ℕ ↦ blDelta k lam n * Real.log n) atTop (𝓝 0) := hdlog
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  set L : ℝ := 2 * |Real.log (1 - 2 * lam)|
  have hL_pos : 0 < L := mul_pos (by norm_num) (abs_pos.mpr hlog_neg.ne)
  set C : ℝ := 1 / L + 3 * lam⁻¹
  have hC_pos : 0 < C := by positivity
  have ht_le : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ C * Real.log n := by
    filter_upwards [ht, eventually_ge_atTop 3] with n htn hn3
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hloglog_le : Real.log (Real.log n) ≤ Real.log n :=
      (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))).trans (by linarith)
    calc (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n := htn
      _ = Real.log n / L + 3 * (lam⁻¹ * Real.log (Real.log n)) := by
          rw [blCutoffTime_def, blWindowScale_def]
      _ ≤ Real.log n / L + 3 * (lam⁻¹ * Real.log n) := by gcongr
      _ = C * Real.log n := by dsimp [C]; ring
  have htd : Tendsto (fun n : ℕ ↦ (t n : ℝ) * blDelta k lam n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ C * ‖blDelta k lam n * Real.log n‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (tendsto_zero_iff_norm_tendsto_zero.mp hdlog')
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [ht_le, eventually_ge_atTop 3] with n htn hn3
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact (mul_le_mul_of_nonneg_right htn (abs_nonneg _)).trans_eq (by ring)
  have htd2 : Tendsto (fun n : ℕ ↦ (t n : ℝ) * blDelta'' k lam n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp htd))
    filter_upwards [hkn_le, eventually_ge_atTop 1] with n hkn hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_blDelta''_le hn1 hkn hlam0.le (by linarith))
      (Nat.cast_nonneg _)
  have htd1 : Tendsto (fun n : ℕ ↦ (t n : ℝ) * blDelta' k lam n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hln : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ 2 * ‖(t n : ℝ) * blDelta k lam n‖ +
        (4 * C) * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_zero_iff_norm_tendsto_zero.mp htd)).add ((tendsto_const_nhds (x := 4 * C)).mul hln)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [ht_le, hkn_le, eventually_ge_atTop 3] with n htn hkn hn3
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hdiv_le : Real.log n / ((n : ℝ) - 1) ≤ 2 * (Real.log n / (n : ℝ)) := by
      rw [div_le_iff₀ hn1_pos, show 2 * (Real.log n / (n : ℝ)) * ((n : ℝ) - 1) =
        Real.log n * (2 * ((n : ℝ) - 1) / (n : ℝ)) by ring]
      nlinarith [show 1 ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) by rw [le_div_iff₀ hn_pos]; linarith]
    calc (t n : ℝ) * |blDelta' k lam n|
        ≤ (t n : ℝ) * (2 * |blDelta k lam n| + 2 / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left
          (abs_blDelta'_le (by omega) hkn hlam0 hlam1) (Nat.cast_nonneg _)
      _ = 2 * ((t n : ℝ) * |blDelta k lam n|) + (t n : ℝ) * (2 / ((n : ℝ) - 1)) := by ring
      _ ≤ 2 * ((t n : ℝ) * |blDelta k lam n|) + (C * Real.log n) * (2 / ((n : ℝ) - 1)) := by gcongr
      _ = 2 * ((t n : ℝ) * |blDelta k lam n|) + (2 * C) * (Real.log n / ((n : ℝ) - 1)) := by ring
      _ ≤ 2 * ((t n : ℝ) * |blDelta k lam n|) + (4 * C) * (Real.log n / (n : ℝ)) := by nlinarith
  exact ⟨htd, htd1, htd2⟩

private lemma tendsto_blDeltas_zero {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 lam) ∧
    Tendsto (fun n : ℕ ↦ blH1 n (k n)) atTop (𝓝 (blH2 lam)) ∧
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2)
      atTop (𝓝 (lam - lam ^ 2)) := by
  have hkn_le := blSwapAssump_eventually_le hk; obtain ⟨hlam0, hlam1, hlim_k, _, _⟩ := hk
  have hd0 : Tendsto (fun n : ℕ ↦ blDelta k lam n) atTop (𝓝 0) := by
    simpa only [blDelta, sub_self] using hlim_k.sub (tendsto_const_nhds (x := lam))
  have hd2_0 : Tendsto (fun n : ℕ ↦ blDelta'' k lam n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hd0))
    filter_upwards [hkn_le, eventually_ge_atTop 1] with n hkn hn1
    simpa [Real.norm_eq_abs] using abs_blDelta''_le hn1 hkn hlam0.le (by linarith)
  have hd1_0 : Tendsto (fun n : ℕ ↦ blDelta' k lam n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hinv : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have hlim : Tendsto (fun n : ℕ ↦ 2 * ‖blDelta k lam n‖ + 2 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_zero_iff_norm_tendsto_zero.mp hd0)).add hinv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [hkn_le, eventually_ge_atTop 2] with n hkn hn2
    simpa [Real.norm_eq_abs] using abs_blDelta'_le hn2 hkn hlam0 hlam1
  have h1 : Tendsto (fun n : ℕ ↦ blH1 n (k n)) atTop (𝓝 (blH2 lam)) := by
    convert hd1_0.add (tendsto_const_nhds (x := blH2 lam)) using 1
    · ext n; dsimp [blDelta']; ring
    · congr 1; exact (zero_add (blH2 lam)).symm
  have h2 : Tendsto (fun n : ℕ ↦ (k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2)
      atTop (𝓝 (lam - lam ^ 2)) := by
    convert hd2_0.add (tendsto_const_nhds (x := lam - lam ^ 2)) using 1
    · ext n; dsimp [blDelta'']; ring
    · congr 1; exact (zero_add (lam - lam ^ 2)).symm
  exact ⟨hlim_k, h1, h2⟩

private lemma blH2_lt_half {lam : ℝ} (hlam1 : lam < 1 / 2) : blH2 lam < 1 / 2 := by
  dsimp [blH2]; nlinarith [sq_pos_of_ne_zero (show 1 - 2 * lam ≠ 0 by linarith)]
private lemma blEigen3_lt_half {lam : ℝ} (hlam1 : lam < 1 / 2) : lam - lam ^ 2 < 1 / 2 := by
  nlinarith [sq_nonneg (1 - 2 * lam)]
private lemma one_sub_two_blEigen1 (k : ℕ → ℕ) (n : ℕ) :
    1 - 2 * ((k n : ℝ) / n) = blEigen1 n (k n) := by simp only [blEigen1_eq]; ring
private lemma one_sub_two_blH1 (n : ℕ) (x : ℝ) : 1 - 2 * blH1 n x = blEigen2 n x := by
  dsimp [blH1]; ring
private lemma one_sub_two_blH2 (lam : ℝ) : 1 - 2 * blH2 lam = (1 - 2 * lam) ^ 2 := by
  dsimp [blH2]; ring
private lemma one_sub_two_blEigen3 (k : ℕ → ℕ) (n : ℕ) :
    1 - 2 * ((k n : ℝ) * ((n : ℝ) - k n) / (n : ℝ) ^ 2) = blEigen3 n (k n) := by
  simp only [blEigen3_eq]; ring
private lemma one_sub_two_blEigen3_lam (lam : ℝ) :
    1 - 2 * (lam - lam ^ 2) = 1 - 2 * lam + 2 * lam ^ 2 := by ring

/-- Taylor expansion of $f_1(k(n))^t$. -/
theorem blEigen1_pow_taylor {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ} (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    (fun n : ℕ ↦ blEigen1 n (k n) ^ t n -
      (1 - 2 * lam) ^ t n * (1 - 2 * (t n : ℝ) * blDelta k lam n / (1 - 2 * lam))) =O[atTop]
    (fun n : ℕ ↦ (1 - 2 * lam) ^ t n * ((t n : ℝ) ^ 2 * blDelta k lam n ^ 2)) := by
  have hm := taylor_pow_master (b := lam) hk.2.1 (tendsto_blDeltas_zero hk).1
    (tendsto_mul_blDeltas hk ht).1; simp only [one_sub_two_blEigen1] at hm; exact hm
/-- Taylor expansion of $f_2(k(n))^t$ with exact first-order denominator $(1 - 2\lambda)^2$. -/
theorem blEigen2_pow_taylor {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ} (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    (fun n : ℕ ↦ blEigen2 n (k n) ^ t n -
      (1 - 2 * lam) ^ (2 * t n) *
        (1 - 2 * (t n : ℝ) * blDelta' k lam n / (1 - 2 * lam) ^ 2)) =O[atTop]
    (fun n : ℕ ↦ (1 - 2 * lam) ^ (2 * t n) * ((t n : ℝ) ^ 2 * blDelta' k lam n ^ 2)) := by
  have hm := taylor_pow_master (b := blH2 lam) (blH2_lt_half hk.2.1)
    (tendsto_blDeltas_zero hk).2.1 (tendsto_mul_blDeltas hk ht).2.1
  simp only [one_sub_two_blH1, one_sub_two_blH2, ← pow_mul] at hm; exact hm
/-- Taylor expansion of $f_3(k(n))^t$ with exact first-order denominator
$1 - 2\lambda + 2\lambda^2$. -/
theorem blEigen3_pow_taylor {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ} (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    (fun n : ℕ ↦ blEigen3 n (k n) ^ t n -
      (1 - 2 * lam + 2 * lam ^ 2) ^ t n *
        (1 - 2 * (t n : ℝ) * blDelta'' k lam n / (1 - 2 * lam + 2 * lam ^ 2))) =O[atTop]
    (fun n : ℕ ↦ (1 - 2 * lam + 2 * lam ^ 2) ^ t n *
      ((t n : ℝ) ^ 2 * blDelta'' k lam n ^ 2)) := by
  have hm := taylor_pow_master (b := lam - lam ^ 2) (blEigen3_lt_half hk.2.1)
    (tendsto_blDeltas_zero hk).2.2 (tendsto_mul_blDeltas hk ht).2.2
  simp only [one_sub_two_blEigen3, one_sub_two_blEigen3_lam] at hm; exact hm
/-- Uniform $(1 + o(1))$ multiplicative convergence $f_1(k)^t / (1 - 2\lambda)^t \to 1$. -/
theorem tendsto_blEigen1_pow_div {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ} (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    Tendsto (fun n : ℕ ↦ blEigen1 n (k n) ^ t n / (1 - 2 * lam) ^ t n) atTop (𝓝 1) := by
  have hm := tendsto_pow_div_one (b := lam) hk.2.1 (tendsto_blDeltas_zero hk).1
    (tendsto_mul_blDeltas hk ht).1; simp only [one_sub_two_blEigen1] at hm; exact hm
/-- Uniform $(1 + o(1))$ multiplicative convergence $f_2(k)^t / (1 - 2\lambda)^{2t} \to 1$. -/
theorem tendsto_blEigen2_pow_div {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ} (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    Tendsto (fun n : ℕ ↦ blEigen2 n (k n) ^ t n / (1 - 2 * lam) ^ (2 * t n)) atTop (𝓝 1) := by
  have hm := tendsto_pow_div_one (b := blH2 lam) (blH2_lt_half hk.2.1)
    (tendsto_blDeltas_zero hk).2.1 (tendsto_mul_blDeltas hk ht).2.1
  simp only [one_sub_two_blH1, one_sub_two_blH2, ← pow_mul] at hm; exact hm
/-- Uniform $(1 + o(1))$ multiplicative convergence
$f_3(k)^t / (1 - 2\lambda + 2\lambda^2)^t \to 1$. -/
theorem tendsto_blEigen3_pow_div {k : ℕ → ℕ} {lam : ℝ} {t : ℕ → ℕ} (hk : BLSwapAssump k lam)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ blCutoffTime lam n + 3 * blWindowScale lam n) :
    Tendsto (fun n : ℕ ↦ blEigen3 n (k n) ^ t n / (1 - 2 * lam + 2 * lam ^ 2) ^ t n)
      atTop (𝓝 1) := by
  have hm := tendsto_pow_div_one (b := lam - lam ^ 2) (blEigen3_lt_half hk.2.1)
    (tendsto_blDeltas_zero hk).2.2 (tendsto_mul_blDeltas hk ht).2.2
  simp only [one_sub_two_blEigen3, one_sub_two_blEigen3_lam] at hm; exact hm
end Papers.arxiv_2203_08647
