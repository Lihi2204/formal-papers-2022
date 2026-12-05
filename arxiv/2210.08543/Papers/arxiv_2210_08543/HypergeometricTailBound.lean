module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.HypergeometricExchangeability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hypergeometric Tail Bounds and Doubling-Tower Convergence (`arXiv:2210.08543`)

Lean 4 formalization of the exponential binomial Hoeffding bound, the finite-alphabet
hypergeometric word-count tail bound, polynomial-exponential summability, and a deterministic
doubling-tower Cauchy criterion supporting Section 3 of A. M. Vershik, *One-dimensional central
measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, before `\end{document}`), under standard Lean axioms:

- `binom_tail_le_two_exp`: Hoeffding exponential tail bound for binomial deviations.
- `hypergeom_wordCount_tail_le`: exponential tail bound for `m`-prefix symbol counts in uniform
  hypergeometric samples from `N`-letter words (`2 * m ^ 2 ≤ N`).
- `summable_poly_mul_exp_neg_sqrt`: summability of `C * (m + 1) ^ D * exp (-√m / 4)`.
- `exists_tendsto_of_eventually_pow_diff_le`: Cauchy convergence from `1 / m ^ (1/4)` bounds along
  `2 * m ^ 2 ≤ n ≤ 8 * m ^ 4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter TauCeti TauCeti.Probability
open scoped Topology

/-! ### 1. Binomial Hoeffding tail bound -/

section BinomialHoeffding

private theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (by norm_num : 0 < 2)
  have hsum : ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  have hrem : |u| ^ 2 * (↑(Nat.succ 2) / (↑(Nat.factorial 2) * ↑(2 : ℕ)) : ℝ) ≤ u ^ 2 := by
    rw [sq_abs]
    have hcoeff : (↑(Nat.succ 2) / (↑(Nat.factorial 2) * ↑(2 : ℕ)) : ℝ) ≤ 1 := by norm_num
    nlinarith [sq_nonneg u]
  linarith

private theorem binom_mgf_le {m : ℕ} {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1) :
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) * Real.exp (t * ((k : ℝ) - m * q)) ≤
      Real.exp ((m : ℝ) * t ^ 2) := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have ht_abs := abs_le.mp ht
  have ht1 : |t * (1 - q)| ≤ 1 := by rw [abs_mul, abs_of_nonneg h1q]; nlinarith [abs_nonneg t]
  have ht2 : |-t * q| ≤ 1 := by rw [abs_mul, abs_neg, abs_of_nonneg hq0]; nlinarith [abs_nonneg t]
  have hstep : q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q) ≤ Real.exp (t ^ 2) := by
    have h_e1 := exp_le_one_add_add_sq ht1
    have h_e2 := exp_le_one_add_add_sq ht2
    have hcomb : q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q) ≤
        1 + t ^ 2 * (q * (1 - q)) := by
      have h_id : q * (1 + t * (1 - q) + (t * (1 - q)) ^ 2) +
          (1 - q) * (1 + -t * q + (-t * q) ^ 2) = 1 + t ^ 2 * (q * (1 - q)) := by ring
      nlinarith
    have hpoly : 1 + t ^ 2 * (q * (1 - q)) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    linarith [Real.add_one_le_exp (t ^ 2)]
  have hid :
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) * Real.exp (t * ((k : ℝ) - m * q)) =
        (q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q)) ^ m := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : Real.exp ((k : ℝ) * (t * (1 - q))) * Real.exp (((m - k : ℕ) : ℝ) * (-t * q)) =
        Real.exp (t * ((k : ℝ) - m * q)) := by
      rw [← Real.exp_add, Nat.cast_sub hkm]; congr 1; ring
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    calc (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) * Real.exp (t * ((k : ℝ) - m * q))
        = (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) *
            (Real.exp ((k : ℝ) * (t * (1 - q))) *
              Real.exp (((m - k : ℕ) : ℝ) * (-t * q))) := by rw [hexp]
      _ = _ := by ring
  rw [hid]
  calc (q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (-t * q)) ^ m
      ≤ (Real.exp (t ^ 2)) ^ m := pow_le_pow_left₀ (by positivity) hstep m
    _ = Real.exp ((m : ℝ) * t ^ 2) := by rw [← Real.exp_nat_mul]

private theorem binom_signed_tail_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε s : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) (hs : |s| = 1) :
    ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < s * ((k : ℝ) / m - q),
      (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
      Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let t : ℝ := s * (ε / 2)
  have ht_abs : |t| ≤ 1 := by
    dsimp [t]; rw [abs_mul, hs, one_mul, abs_of_pos (by positivity)]; linarith
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hmarkov : Real.exp ((ε / 2) * (m : ℝ) * ε) *
      ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < s * ((k : ℝ) / m - q),
        (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
      Real.exp ((m : ℝ) * t ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < s * ((k : ℝ) / m - q),
          Real.exp ((ε / 2) * (m : ℝ) * ε) *
            ((Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k))
        ≤ ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < s * ((k : ℝ) / m - q),
            (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) *
              Real.exp (t * ((k : ℝ) - m * q)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hdev : ε < s * ((k : ℝ) / m - q) := (Finset.mem_filter.mp hk).2
          have htid : t * ((k : ℝ) - m * q) =
              (ε / 2) * (m : ℝ) * (s * ((k : ℝ) / m - q)) := by
            dsimp [t]; field_simp
          rw [mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [htid]; exact mul_le_mul_of_nonneg_left hdev.le (by positivity)
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) *
              Real.exp (t * ((k : ℝ) - m * q)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ Real.exp ((m : ℝ) * t ^ 2) := binom_mgf_le hq0 hq1 ht_abs
  have ht2 : t ^ 2 = (ε / 2) ^ 2 := by
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs s, hs, one_pow]
    dsimp [t]; rw [mul_pow, hs2, one_mul]
  calc ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < s * ((k : ℝ) / m - q),
        (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k)
      = Real.exp (-((ε / 2) * (m : ℝ) * ε)) *
          (Real.exp ((ε / 2) * (m : ℝ) * ε) *
            ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < s * ((k : ℝ) / m - q),
              (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-((ε / 2) * (m : ℝ) * ε)) * Real.exp ((m : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
    _ = Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) := by rw [← Real.exp_add, ht2]; congr 1; ring

/-- Binomial Hoeffding exponential tail bound for deviations larger than `ε ∈ (0, 2]`. -/
theorem binom_tail_le_two_exp {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < |(k : ℝ) / m - q|,
      (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
    2 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) := by
  let S₁ := (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < (1 : ℝ) * ((k : ℝ) / m - q)
  let S₂ := (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < (-1 : ℝ) * ((k : ℝ) / m - q)
  have hsub : (Finset.range (m + 1)).filter (fun k : ℕ ↦ ε < |(k : ℝ) / m - q|) ⊆ S₁ ∪ S₂ := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hka⟩
    rcases lt_or_ge ((k : ℝ) / m - q) 0 with hn | hp
    · rw [abs_of_neg hn] at hka
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkr, by linarith⟩)
    · rw [abs_of_nonneg hp] at hka
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkr, by linarith⟩)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hunion :
      ∑ k ∈ S₁ ∪ S₂, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
        ∑ k ∈ S₁, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) +
          ∑ k ∈ S₂, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) := by
    have h1 := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
      (f := fun k ↦ (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k))
    have h2 : 0 ≤ ∑ k ∈ S₁ ∩ S₂, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  calc ∑ k ∈ (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < |(k : ℝ) / m - q|,
        (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k)
      ≤ ∑ k ∈ S₁ ∪ S₂, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ S₁, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) +
          ∑ k ∈ S₂, (Nat.choose m k : ℝ) * q ^ k * (1 - q) ^ (m - k) := hunion
    _ ≤ Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) + Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) :=
        add_le_add (binom_signed_tail_le hm hq0 hq1 hε0 hε2 (by norm_num))
          (binom_signed_tail_le hm hq0 hq1 hε0 hε2 (by norm_num))
    _ = 2 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) := by ring

end BinomialHoeffding

/-! ### 2. Hypergeometric word-count tail bound -/

section HypergeometricTail

private theorem factorial_eq_mul_prod : ∀ (a k : ℕ), k ≤ a →
    a.factorial = (a - k).factorial * ∏ i ∈ Finset.range k, (a - i)
  | a, 0, _ => by simp
  | a, k + 1, hk => by
    rw [Finset.prod_range_succ, factorial_eq_mul_prod a k (by omega)]
    rw [show a - k = (a - (k + 1)) + 1 by omega, Nat.factorial_succ]; ring

private theorem choose_sub_le_two_mul_choose_mul_binom {m N K k : ℕ} (hm : 1 ≤ m)
    (hN_big : 2 * m ^ 2 ≤ N) (hKN : K ≤ N) (hkm : k ≤ m) (hkK : k ≤ K) (hmkNK : m - k ≤ N - K) :
    (Nat.choose (N - m) (K - k) : ℝ) ≤
      2 * (Nat.choose N K : ℝ) * (((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (m - k)) := by
  have hmN : m ≤ N := by nlinarith
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hid_nat :
      Nat.choose (N - m) (K - k) * (∏ t ∈ Finset.range m, (N - t)) =
        Nat.choose N K * (∏ i ∈ Finset.range k, (K - i)) *
          (∏ j ∈ Finset.range (m - k), (N - K - j)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : K - k ≤ N - m)
    have h2 := Nat.choose_mul_factorial_mul_factorial hKN
    rw [show N - m - (K - k) = N - K - (m - k) by omega] at h1
    have hfac_pos : 0 < (K - k).factorial * (N - K - (m - k)).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
    calc (Nat.choose (N - m) (K - k) * ∏ t ∈ Finset.range m, (N - t)) *
          ((K - k).factorial * (N - K - (m - k)).factorial)
        = (Nat.choose (N - m) (K - k) * (K - k).factorial * (N - K - (m - k)).factorial) *
            ∏ t ∈ Finset.range m, (N - t) := by ring
      _ = (N - m).factorial * ∏ t ∈ Finset.range m, (N - t) := by rw [h1]
      _ = N.factorial := (factorial_eq_mul_prod N m hmN).symm
      _ = Nat.choose N K * K.factorial * (N - K).factorial := h2.symm
      _ = Nat.choose N K * ((K - k).factorial * ∏ i ∈ Finset.range k, (K - i)) *
            ((N - K - (m - k)).factorial * ∏ j ∈ Finset.range (m - k), (N - K - j)) := by
          rw [factorial_eq_mul_prod K k hkK, factorial_eq_mul_prod (N - K) (m - k) hmkNK]
      _ = _ := by ring
  have hid_real :
      (Nat.choose (N - m) (K - k) : ℝ) * (∏ t ∈ Finset.range m, ((N : ℝ) - t)) =
        (Nat.choose N K : ℝ) * (∏ i ∈ Finset.range k, ((K : ℝ) - i)) *
          (∏ j ∈ Finset.range (m - k), ((N : ℝ) - K - j)) := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hid_nat
    push_cast at hcast
    have hs1 : ∀ t ∈ Finset.range m, (((N - t : ℕ) : ℝ)) = (N : ℝ) - t := fun t ht ↦
      Nat.cast_sub (by have := Finset.mem_range.mp ht; omega)
    have hs2 : ∀ i ∈ Finset.range k, (((K - i : ℕ) : ℝ)) = (K : ℝ) - i := fun i hi ↦
      Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
    have hs3 : ∀ j ∈ Finset.range (m - k), (((N - K - j : ℕ) : ℝ)) = (N : ℝ) - K - j := by
      intro j hj; rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega), Nat.cast_sub hKN]
    simpa only [Finset.prod_congr rfl hs1, Finset.prod_congr rfl hs2,
      Finset.prod_congr rfl hs3] using hcast
  have hp1 : ∏ i ∈ Finset.range k, ((K : ℝ) - i) ≤ (K : ℝ) ^ k := by
    calc ∏ i ∈ Finset.range k, ((K : ℝ) - i)
        ≤ ∏ _i ∈ Finset.range k, (K : ℝ) :=
          Finset.prod_le_prod₀ (fun i hi ↦ by
            have : (i : ℝ) ≤ K := by
              exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ K)
            linarith) fun _ _ ↦ sub_le_self _ (Nat.cast_nonneg _)
      _ = (K : ℝ) ^ k := by simp
  have hp2 : ∏ j ∈ Finset.range (m - k), ((N : ℝ) - K - j) ≤ ((N : ℝ) - K) ^ (m - k) := by
    calc ∏ j ∈ Finset.range (m - k), ((N : ℝ) - K - j)
        ≤ ∏ _j ∈ Finset.range (m - k), ((N : ℝ) - K) :=
          Finset.prod_le_prod₀ (fun j hj ↦ by
            have : (K : ℝ) + j ≤ N := by
              exact_mod_cast (by have := Finset.mem_range.mp hj; omega : K + j ≤ N)
            linarith) fun _ _ ↦ sub_le_self _ (Nat.cast_nonneg _)
      _ = ((N : ℝ) - K) ^ (m - k) := by simp
  have hp3 : (1 / 2 : ℝ) * (N : ℝ) ^ m ≤ ∏ t ∈ Finset.range m, ((N : ℝ) - t) := by
    have hlow : ((N : ℝ) - m) ^ m ≤ ∏ t ∈ Finset.range m, ((N : ℝ) - t) := by
      calc ((N : ℝ) - m) ^ m = ∏ _t ∈ Finset.range m, ((N : ℝ) - m) := by simp
        _ ≤ ∏ t ∈ Finset.range m, ((N : ℝ) - t) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by
            have : (m : ℝ) ≤ N := Nat.cast_le.mpr hmN; linarith) fun t ht ↦ by
            have : (t : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_range.mp ht).le; linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - (m : ℝ) / N) ^ m := by
      have hm_le_N : (m : ℝ) / N ≤ 1 := (div_le_one hN_r).mpr (Nat.cast_le.mpr hmN)
      have h1 := one_add_mul_le_pow (by linarith : -(2 : ℝ) ≤ -((m : ℝ) / N)) m
      have h2m2 : 2 * (m : ℝ) ^ 2 ≤ N := by exact_mod_cast hN_big
      have hmul : (m : ℝ) * ((m : ℝ) / N) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hN_r]; nlinarith
      rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      linarith
    calc (1 / 2 : ℝ) * (N : ℝ) ^ m ≤ (1 - (m : ℝ) / N) ^ m * (N : ℝ) ^ m := by gcongr
      _ = ((1 - (m : ℝ) / N) * (N : ℝ)) ^ m := (mul_pow _ _ m).symm
      _ = ((N : ℝ) - m) ^ m := by congr 1; field_simp
      _ ≤ ∏ t ∈ Finset.range m, ((N : ℝ) - t) := hlow
  have hNK_nn : 0 ≤ (N : ℝ) - K := sub_nonneg.mpr (Nat.cast_le.mpr hKN)
  have hRHS : (Nat.choose (N - m) (K - k) : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ m) ≤
      (Nat.choose N K : ℝ) * (K : ℝ) ^ k * ((N : ℝ) - K) ^ (m - k) := by
    have h1 : 0 ≤ (Nat.choose N K : ℝ) * (∏ i ∈ Finset.range k, ((K : ℝ) - i)) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i hi ↦ by
        have : (i : ℝ) ≤ K := by exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ K)
        linarith)
    calc (Nat.choose (N - m) (K - k) : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ m)
        ≤ (Nat.choose (N - m) (K - k) : ℝ) * (∏ t ∈ Finset.range m, ((N : ℝ) - t)) := by gcongr
      _ = (Nat.choose N K : ℝ) * (∏ i ∈ Finset.range k, ((K : ℝ) - i)) *
            (∏ j ∈ Finset.range (m - k), ((N : ℝ) - K - j)) := hid_real
      _ ≤ (Nat.choose N K : ℝ) * (∏ i ∈ Finset.range k, ((K : ℝ) - i)) *
            ((N : ℝ) - K) ^ (m - k) := mul_le_mul_of_nonneg_left hp2 h1
      _ ≤ (Nat.choose N K : ℝ) * (K : ℝ) ^ k * ((N : ℝ) - K) ^ (m - k) := by gcongr
  have hpow : (N : ℝ) ^ m = (N : ℝ) ^ k * (N : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [show 1 - (K : ℝ) / N = ((N : ℝ) - K) / N by field_simp, div_pow, div_pow, div_mul_div_comm,
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc (Nat.choose (N - m) (K - k) : ℝ) * ((N : ℝ) ^ k * (N : ℝ) ^ (m - k))
      = 2 * ((Nat.choose (N - m) (K - k) : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ m)) := by
          rw [hpow]; ring
    _ ≤ 2 * ((Nat.choose N K : ℝ) * (K : ℝ) ^ k * ((N : ℝ) - K) ^ (m - k)) := by gcongr
    _ = 2 * (Nat.choose N K : ℝ) * ((K : ℝ) ^ k * ((N : ℝ) - K) ^ (m - k)) := by ring

private def prefixOnes {m N : ℕ} (hmN : m ≤ N) (b : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ b (Fin.castLE hmN i) = 1).card

private theorem fin2_eq_of_eq_one_iff {a b : Fin 2} (h : a = 1 ↔ b = 1) : a = b := by
  omega

private theorem card_binary_words (N K : ℕ) :
    ((Finset.univ : Finset (Fin N → Fin 2)).filter
      fun b ↦ (Finset.univ.filter fun i : Fin N ↦ b i = 1).card = K).card = Nat.choose N K := by
  have hpow : ((Finset.univ : Finset (Fin N)).powersetCard K).card = Nat.choose N K := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun b _ ↦ Finset.univ.filter fun i : Fin N ↦ b i = 1)
    (fun b hb ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩)
    (fun b₁ _ b₂ _ heq ↦ funext fun i ↦
      fin2_eq_of_eq_one_iff (by simpa using Finset.ext_iff.mp heq i))
    fun S hS ↦ ⟨fun i ↦ if i ∈ S then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hfilt : (Finset.univ.filter fun i : Fin N ↦ (if i ∈ S then (1 : Fin 2) else 0) = 1) =
          S := by ext i; simp
      rw [hfilt, (Finset.mem_powersetCard.mp hS).2]⟩, by ext i; simp⟩

private theorem prefixOnes_split {m N : ℕ} (hmN : m ≤ N) (b : Fin N → Fin 2) :
    (Finset.univ.filter fun i : Fin N ↦ b i = 1).card =
      prefixOnes hmN b +
        (Finset.univ.filter fun j : Fin (N - m) ↦ b (tailIndex hmN j) = 1).card := by
  have hpart : (Finset.univ : Finset (Fin N)) =
      (Finset.univ.image (Fin.castLE hmN)) ∪ (Finset.univ.image (tailIndex hmN)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases lt_or_ge (k : ℕ) m with hk | hk
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - m, by omega⟩, Fin.ext (by simp; omega)⟩
  have hdisj : Disjoint ((Finset.univ.image (Fin.castLE hmN)).filter fun i ↦ b i = 1)
      ((Finset.univ.image (tailIndex hmN)).filter fun i ↦ b i = 1) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j, _, h⟩
      have := congrArg Fin.val h
      simp only [Fin.val_castLE, val_tailIndex] at this
      omega
  rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint hdisj, Finset.filter_image,
    Finset.card_image_of_injective _ (Fin.castLE_injective hmN), Finset.filter_image,
    Finset.card_image_of_injective _ (tailIndex_injective hmN)]
  rfl

private theorem card_binary_prefix_fiber {m N K k : ℕ} (hmN : m ≤ N) (hkK : k ≤ K) :
    (((Finset.univ : Finset (Fin N → Fin 2)).filter
        fun b ↦ (Finset.univ.filter fun i : Fin N ↦ b i = 1).card = K).filter
        fun b ↦ prefixOnes hmN b = k).card =
      Nat.choose m k * Nat.choose (N - m) (K - k) := by
  have hpow : (((Finset.univ : Finset (Fin m)).powersetCard k) ×ˢ
      ((Finset.univ : Finset (Fin (N - m))).powersetCard (K - k))).card =
      Nat.choose m k * Nat.choose (N - m) (K - k) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij
    (fun b _ ↦ (Finset.univ.filter fun i : Fin m ↦ b (Fin.castLE hmN i) = 1,
      Finset.univ.filter fun j : Fin (N - m) ↦ b (tailIndex hmN j) = 1))
    (fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbB, hpk⟩
      have htot := (Finset.mem_filter.mp hbB).2
      have hsplit := prefixOnes_split hmN b
      have htail :
          (Finset.univ.filter fun j : Fin (N - m) ↦ b (tailIndex hmN j) = 1).card = K - k := by
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpk⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htail⟩⟩)
    (fun b₁ _ b₂ _ heq ↦ funext fun r ↦ by
      rcases lt_or_ge (r : ℕ) m with hr | hr
      · have hmem : b₁ (Fin.castLE hmN ⟨r, hr⟩) = 1 ↔ b₂ (Fin.castLE hmN ⟨r, hr⟩) = 1 := by
          simpa using Finset.ext_iff.mp (congrArg Prod.fst heq) ⟨r, hr⟩
        exact fin2_eq_of_eq_one_iff hmem
      · have hr_eq : r = tailIndex hmN ⟨r - m, by omega⟩ := Fin.ext (by simp; omega)
        have hmem : b₁ (tailIndex hmN ⟨r - m, by omega⟩) = 1 ↔
            b₂ (tailIndex hmN ⟨r - m, by omega⟩) = 1 := by
          simpa using Finset.ext_iff.mp (congrArg Prod.snd heq) ⟨r - m, by omega⟩
        rw [← hr_eq] at hmem
        exact fin2_eq_of_eq_one_iff hmem)
    fun ⟨S₁, S₂⟩ hS ↦ by
      rcases Finset.mem_product.mp hS with ⟨hS1, hS2⟩
      let b : Fin N → Fin 2 := fun r ↦
        if hr : (r : ℕ) < m then (if ⟨r, hr⟩ ∈ S₁ then 1 else 0)
        else (if ⟨r - m, by omega⟩ ∈ S₂ then 1 else 0)
      have hb1 : (Finset.univ.filter fun i : Fin m ↦ b (Fin.castLE hmN i) = 1) = S₁ := by
        ext i; simp [b]
      have hb2 : (Finset.univ.filter fun j : Fin (N - m) ↦ b (tailIndex hmN j) = 1) = S₂ := by
        ext j; simp [b]
      have hsplit := prefixOnes_split hmN b
      have hS1c := (Finset.mem_powersetCard.mp hS1).2
      have hS2c := (Finset.mem_powersetCard.mp hS2).2
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hsplit, prefixOnes, hb1, hb2, hS1c, hS2c]; omega⟩, by
        rw [prefixOnes, hb1, hS1c]⟩, Prod.ext hb1 hb2⟩

private theorem binom_hypergeom_tail_le {N m K : ℕ} (hm : 1 ≤ m) (hN_big : 2 * m ^ 2 ≤ N)
    (hKN : K ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    let hmN : m ≤ N := by nlinarith
    let B := (Finset.univ : Finset (Fin N → Fin 2)).filter
      fun b ↦ (Finset.univ.filter fun i : Fin N ↦ b i = 1).card = K
    let badB := B.filter fun b ↦ ε < |(prefixOnes hmN b : ℝ) / m - (K : ℝ) / N|
    (badB.card : ℝ) ≤ 4 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) * (B.card : ℝ) := by
  intro hmN B badB
  have hN_pos : 0 < N := by omega
  let badK := (Finset.range (m + 1)).filter fun k : ℕ ↦ ε < |(k : ℝ) / m - (K : ℝ) / N|
  have hmaps : ∀ b ∈ badB, prefixOnes hmN b ∈ badK := fun b hb ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))), (Finset.mem_filter.mp hb).2⟩
  have hcard_sum : badB.card = ∑ k ∈ badK, (B.filter fun b ↦ prefixOnes hmN b = k).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := prefixOnes hmN) hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card ?_
    ext b; simp only [Finset.mem_filter, badB]
    exact ⟨fun ⟨⟨hb, _⟩, hp⟩ ↦ ⟨hb, hp⟩,
      fun ⟨hb, hp⟩ ↦ ⟨⟨hb, by simpa [hp] using (Finset.mem_filter.mp hk).2⟩, hp⟩⟩
  have hK0 : 0 ≤ (K : ℝ) / N := by positivity
  have hK1 : (K : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hKN)
  have h1K : 0 ≤ 1 - (K : ℝ) / N := sub_nonneg.mpr hK1
  have hfib_le : ∀ k ∈ badK,
      ((B.filter fun b ↦ prefixOnes hmN b = k).card : ℝ) ≤
        2 * (Nat.choose N K : ℝ) *
          ((Nat.choose m k : ℝ) * ((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (m - k)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    by_cases hcond : k ≤ K ∧ m - k ≤ N - K
    · rw [card_binary_prefix_fiber hmN hcond.1, Nat.cast_mul]
      have hcb := choose_sub_le_two_mul_choose_mul_binom hm hN_big hKN hkm hcond.1 hcond.2
      calc (Nat.choose m k : ℝ) * (Nat.choose (N - m) (K - k) : ℝ)
          ≤ (Nat.choose m k : ℝ) *
              (2 * (Nat.choose N K : ℝ) * (((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (m - k))) :=
            mul_le_mul_of_nonneg_left hcb (Nat.cast_nonneg _)
        _ = _ := by ring
    · have hempty : B.filter (fun b ↦ prefixOnes hmN b = k) = ∅ := by
        ext b; simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
        intro hbB hpk
        have htot := (Finset.mem_filter.mp hbB).2
        have hsplit := prefixOnes_split hmN b
        have htail_le :
            (Finset.univ.filter fun j : Fin (N - m) ↦ b (tailIndex hmN j) = 1).card ≤ N - m :=
          (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (N - m))
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  calc (badB.card : ℝ)
      = ∑ k ∈ badK, ((B.filter fun b ↦ prefixOnes hmN b = k).card : ℝ) := by
        exact_mod_cast hcard_sum
    _ ≤ ∑ k ∈ badK, 2 * (Nat.choose N K : ℝ) *
          ((Nat.choose m k : ℝ) * ((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (m - k)) :=
        Finset.sum_le_sum hfib_le
    _ = 2 * (Nat.choose N K : ℝ) *
          ∑ k ∈ badK, (Nat.choose m k : ℝ) * ((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (m - k) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (Nat.choose N K : ℝ) * (2 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left (binom_tail_le_two_exp hm hK0 hK1 hε0 hε2) (by positivity)
    _ = 4 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) * (B.card : ℝ) := by
        rw [show (B.card : ℝ) = (Nat.choose N K : ℝ) by exact_mod_cast card_binary_words N K]; ring

/-- Exponential hypergeometric tail bound for `m`-prefix symbol counts in uniform samples from
length-`N` words over any finite alphabet `P` with prescribed counts `c` (`2 * m ^ 2 ≤ N`). -/
theorem hypergeom_wordCount_tail_le {P : Type*} [Fintype P] [DecidableEq P]
    {N m : ℕ} (hm : 1 ≤ m) (hN_big : 2 * m ^ 2 ≤ N)
    (c : P → ℕ) (hsum : ∑ q : P, c q = N) (p : P)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    let hmN : m ≤ N := by nlinarith
    let W := (Finset.univ : Finset (Fin N → P)).filter fun v ↦ ∀ q, wordCount v q = c q
    let bad := W.filter fun v ↦
      ε < |((Finset.univ.filter fun i : Fin m ↦ v (Fin.castLE hmN i) = p).card : ℝ) / m -
        (c p : ℝ) / N|
    (bad.card : ℝ) ≤ 4 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) * (W.card : ℝ) := by
  intro hmN W bad
  have hKN : c p ≤ N := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  let B := (Finset.univ : Finset (Fin N → Fin 2)).filter
    fun b ↦ (Finset.univ.filter fun i : Fin N ↦ b i = 1).card = c p
  let proj (v : Fin N → P) (i : Fin N) : Fin 2 := if v i = p then 1 else 0
  have hproj_mem : ∀ v ∈ W, proj v ∈ B := fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hwc := (Finset.mem_filter.mp hv).2 p
    rw [wordCount_def, count_prefixMultiset] at hwc
    simpa only [proj, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] using hwc⟩
  have hprefix_eq : ∀ v : Fin N → P,
      (Finset.univ.filter fun i : Fin m ↦ v (Fin.castLE hmN i) = p).card =
        prefixOnes hmN (proj v) := fun v ↦ by congr 1; ext i; simp [proj]
  let badB := B.filter fun b ↦ ε < |(prefixOnes hmN b : ℝ) / m - (c p : ℝ) / N|
  let b₀ : Fin N → Fin 2 := fun i ↦ if (i : ℕ) < c p then 1 else 0
  have hb₀_mem : b₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show (Finset.univ.filter fun i : Fin N ↦ b₀ i = 1) =
        Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < c p by ext i; simp [b₀]]
    have hbij : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < c p).card =
        (Finset.univ : Finset (Fin (c p))).card :=
      Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hKN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    simpa [Finset.card_univ, Fintype.card_fin] using hbij⟩
  have hfib_eq : ∀ b ∈ B,
      (W.filter fun v ↦ proj v = b).card = (W.filter fun v ↦ proj v = b₀).card := by
    intro b hb
    have hmult : prefixMultiset b = prefixMultiset b₀ := by
      ext a
      have h1b : Multiset.count (1 : Fin 2) (prefixMultiset b) = c p := by
        rw [count_prefixMultiset]; exact (Finset.mem_filter.mp hb).2
      have h1b₀ : Multiset.count (1 : Fin 2) (prefixMultiset b₀) = c p := by
        rw [count_prefixMultiset]; exact (Finset.mem_filter.mp hb₀_mem).2
      have htot : ∀ u : Fin N → Fin 2,
          Multiset.count (0 : Fin 2) (prefixMultiset u) +
            Multiset.count (1 : Fin 2) (prefixMultiset u) = N := fun u ↦ by
        rw [← wordCount_def u (0 : Fin 2), ← wordCount_def u (1 : Fin 2),
          ← Fin.sum_univ_two, sum_wordCount]
      fin_cases a
      · have := htot b; have := htot b₀; change Multiset.count 0 _ = Multiset.count 0 _; omega
      · exact h1b.trans h1b₀.symm
    obtain ⟨σ, hσ⟩ := (prefixMultiset_eq_iff_exists_perm b₀ b).mp hmult.symm
    refine Finset.card_bij (fun v _ ↦ v ∘ ⇑σ)
      (fun v hv ↦ by
        rcases Finset.mem_filter.mp hv with ⟨hvW, hv_proj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q ↦ ?_⟩, ?_⟩
        · simpa only [wordCount_def, prefixMultiset_comp_perm] using (Finset.mem_filter.mp hvW).2 q
        · refine funext fun i ↦ ?_
          change proj v (σ i) = b₀ i
          rw [hv_proj]; exact (congrFun hσ i).symm)
      (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ.symm i))
      fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hwW, hw_proj⟩
        refine ⟨w ∘ ⇑σ.symm, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q ↦ by
            simpa only [wordCount_def, prefixMultiset_comp_perm] using
              (Finset.mem_filter.mp hwW).2 q⟩,
           funext fun i ↦ by
             change proj w (σ.symm i) = b i
             rw [hw_proj]; simpa using congrFun hσ (σ.symm i)⟩,
          funext fun i ↦ by simp⟩
  have hW_card : W.card = B.card * (W.filter fun v ↦ proj v = b₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) hproj_mem,
      Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
  have hbad_maps : ∀ v ∈ bad, proj v ∈ badB := fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hvW, hdev⟩
    exact Finset.mem_filter.mpr ⟨hproj_mem v hvW, by rwa [← hprefix_eq v]⟩
  have hbad_card : bad.card = badB.card * (W.filter fun v ↦ proj v = b₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) hbad_maps]
    have hfib_bad : ∀ b ∈ badB, (bad.filter fun v ↦ proj v = b).card =
        (W.filter fun v ↦ proj v = b₀).card := fun b hb ↦ by
      rw [← hfib_eq b (Finset.mem_filter.mp hb).1]
      congr 1; ext v; simp only [Finset.mem_filter, bad]
      exact ⟨fun ⟨⟨hv, _⟩, hp⟩ ↦ ⟨hv, hp⟩,
        fun ⟨hv, hp⟩ ↦ ⟨⟨hv, by simpa [hprefix_eq v, hp] using (Finset.mem_filter.mp hb).2⟩, hp⟩⟩
    rw [Finset.sum_congr rfl hfib_bad, Finset.sum_const, smul_eq_mul]
  have hbin := binom_hypergeom_tail_le hm hN_big hKN hε0 hε2
  dsimp only at hbin
  have hF_nn : (0 : ℝ) ≤ ((W.filter fun v ↦ proj v = b₀).card : ℝ) := Nat.cast_nonneg _
  calc (bad.card : ℝ)
      = (badB.card : ℝ) * ((W.filter fun v ↦ proj v = b₀).card : ℝ) := by exact_mod_cast hbad_card
    _ ≤ (4 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) * (B.card : ℝ)) *
          ((W.filter fun v ↦ proj v = b₀).card : ℝ) := mul_le_mul_of_nonneg_right hbin hF_nn
    _ = 4 * Real.exp (-(ε ^ 2 * (m : ℝ) / 4)) * (W.card : ℝ) := by
        rw [show (W.card : ℝ) = (B.card : ℝ) * ((W.filter fun v ↦ proj v = b₀).card : ℝ) by
          exact_mod_cast hW_card]; ring

end HypergeometricTail

/-! ### 3. Summability and doubling-tower Cauchy convergence -/

section ConvergenceTools

/-- Summability of `C * (m + 1) ^ D * exp (-√m / 4)` over `m : ℕ`. -/
theorem summable_poly_mul_exp_neg_sqrt (D : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Summable fun m : ℕ ↦ C * ((m + 1 : ℝ) ^ D) * Real.exp (-(Real.sqrt (m : ℝ) / 4)) := by
  let K : ℕ := 2 * D + 4
  let C' : ℝ := C * 2 ^ D * (K.factorial : ℝ) * 4 ^ K
  have hinv_sum : Summable fun m : ℕ ↦ C' * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left C'
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hinv_sum
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  let u : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ) / 4
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hexp_pow := Real.pow_div_factorial_le_exp u hu_pos.le K
  have hexp_inv : Real.exp (-u) ≤ (K.factorial : ℝ) / u ^ K := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos K)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K))] at hexp_pow
    linarith
  have hu_eq : u ^ K = ((m + 1 : ℕ) : ℝ) ^ (D + 2) / 4 ^ K := by
    rw [show K = 2 * (D + 2) by dsimp [K]; omega, div_pow, pow_mul, Real.sq_sqrt hm_pos.le]
  have hexp_bound : Real.exp (-u) ≤
      (K.factorial : ℝ) * 4 ^ K / ((m + 1 : ℕ) : ℝ) ^ (D + 2) := by
    refine hexp_inv.trans_eq ?_; rw [hu_eq, div_div_eq_mul_div]
  have hpoly : (((m + 1 : ℕ) : ℝ) + 1) ^ D ≤ 2 ^ D * ((m + 1 : ℕ) : ℝ) ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) D
  have hpow_split : ((m + 1 : ℕ) : ℝ) ^ (D + 2) =
      ((m + 1 : ℕ) : ℝ) ^ D * ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
  calc C * (((m + 1 : ℕ) : ℝ) + 1) ^ D * Real.exp (-u)
      ≤ C * (2 ^ D * ((m + 1 : ℕ) : ℝ) ^ D) *
          ((K.factorial : ℝ) * 4 ^ K / ((m + 1 : ℕ) : ℝ) ^ (D + 2)) := by gcongr
    _ = C' * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by dsimp [C']; rw [hpow_split]; field_simp

private def doublingTower (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | k + 1 => 2 * (doublingTower m₀ k) ^ 2

private theorem sixteen_le_doublingTower {m₀ : ℕ} (hm₀ : 16 ≤ m₀) (k : ℕ) :
    16 ≤ doublingTower m₀ k := by
  induction k with
  | zero => exact hm₀
  | succ k ih => dsimp [doublingTower]; nlinarith

private theorem doublingTower_gt {m₀ : ℕ} (hm₀ : 16 ≤ m₀) (k : ℕ) :
    m₀ + k ≤ doublingTower m₀ k := by
  induction k with
  | zero => simp [doublingTower]
  | succ k ih => have hk := sixteen_le_doublingTower hm₀ k; dsimp [doublingTower]; nlinarith

private theorem inv_fourthRoot_doublingTower_le {m₀ : ℕ} (hm₀ : 16 ≤ m₀) (k : ℕ) :
    1 / Real.sqrt (Real.sqrt (doublingTower m₀ k : ℝ)) ≤
      (1 / 2 : ℝ) ^ k * (1 / Real.sqrt (Real.sqrt (m₀ : ℝ))) := by
  induction k with
  | zero => simp [doublingTower]
  | succ k ih =>
    have hk16 := sixteen_le_doublingTower hm₀ k
    have hstep : (16 : ℝ) * (doublingTower m₀ k : ℝ) ≤ (doublingTower m₀ (k + 1) : ℝ) := by
      exact_mod_cast (by dsimp [doublingTower]; nlinarith :
        16 * doublingTower m₀ k ≤ doublingTower m₀ (k + 1))
    have hk_pos : (0 : ℝ) < doublingTower m₀ k := Nat.cast_pos.mpr (by omega)
    have hsqrt1 : 4 * Real.sqrt (doublingTower m₀ k : ℝ) ≤
        Real.sqrt (doublingTower m₀ (k + 1) : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) ^ 2 = 16 by norm_num,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hstep
    have hsqrt2 : 2 * Real.sqrt (Real.sqrt (doublingTower m₀ k : ℝ)) ≤
        Real.sqrt (Real.sqrt (doublingTower m₀ (k + 1) : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hsqrt1
    have h4rt_pos : 0 < Real.sqrt (Real.sqrt (doublingTower m₀ k : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos)
    have hdiv : 1 / Real.sqrt (Real.sqrt (doublingTower m₀ (k + 1) : ℝ)) ≤
        (1 / 2 : ℝ) * (1 / Real.sqrt (Real.sqrt (doublingTower m₀ k : ℝ))) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt2
    calc 1 / Real.sqrt (Real.sqrt (doublingTower m₀ (k + 1) : ℝ))
        ≤ (1 / 2 : ℝ) * (1 / Real.sqrt (Real.sqrt (doublingTower m₀ k : ℝ))) := hdiv
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / Real.sqrt (Real.sqrt (m₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * (1 / Real.sqrt (Real.sqrt (m₀ : ℝ))) := by
          rw [pow_succ']; ring

/-- Deterministic doubling-tower Cauchy criterion: if `|f m - f n| ≤ m ^ (-1 / 4)` whenever
`m ≥ M₀` and `2 * m ^ 2 ≤ n ≤ 8 * m ^ 4`, then `f` converges as `n → ∞`. -/
theorem exists_tendsto_of_eventually_pow_diff_le {f : ℕ → ℝ}
    (h : ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → ∀ n : ℕ, 2 * m ^ 2 ≤ n → n ≤ 8 * m ^ 4 →
      |f m - f n| ≤ 1 / Real.sqrt (Real.sqrt (m : ℝ))) :
    ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  classical
  rcases h with ⟨M₀, hM₀_16, hbound⟩
  have hsum_half : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := fun n ↦ by
    have hs : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n by positivity]
  have htower_bound : ∀ {m₀ : ℕ}, M₀ ≤ m₀ → ∀ {N : ℕ}, 2 * m₀ ^ 2 ≤ N →
      |f m₀ - f N| ≤ 2 / Real.sqrt (Real.sqrt (m₀ : ℝ)) := by
    intro m₀ hm₀ N hN
    have hm₀_16 : 16 ≤ m₀ := le_trans hM₀_16 hm₀
    have hex : ∃ k : ℕ, N ≤ 8 * (doublingTower m₀ k) ^ 4 := ⟨N, by
      have hgt := doublingTower_gt hm₀_16 N
      have hpow : doublingTower m₀ N ≤ (doublingTower m₀ N) ^ 4 :=
        Nat.le_self_pow (by norm_num) _
      omega⟩
    have hk_ub : N ≤ 8 * (doublingTower m₀ (Nat.find hex)) ^ 4 := Nat.find_spec hex
    have hk_lb : 2 * (doublingTower m₀ (Nat.find hex)) ^ 2 ≤ N := by
      cases hk : Nat.find hex with
      | zero => exact hN
      | succ k' =>
        have hlt := Nat.find_min hex (show k' < Nat.find hex by omega)
        have h8 : 8 * (doublingTower m₀ k') ^ 4 = 2 * (doublingTower m₀ (k' + 1)) ^ 2 := by
          dsimp [doublingTower]; ring
        rw [← h8]; omega
    have hwalk : ∀ j : ℕ, |f m₀ - f (doublingTower m₀ j)| ≤
        ∑ i ∈ Finset.range j, 1 / Real.sqrt (Real.sqrt (doublingTower m₀ i : ℝ)) := fun j ↦ by
      induction j with
      | zero => simp [doublingTower]
      | succ j ih =>
        have hmj : M₀ ≤ doublingTower m₀ j := le_trans hm₀ (by linarith [doublingTower_gt hm₀_16 j])
        have hj16 := sixteen_le_doublingTower hm₀_16 j
        have hsq : (doublingTower m₀ j) ^ 2 ≤ (doublingTower m₀ j) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
        have hstep := hbound (doublingTower m₀ j) hmj (doublingTower m₀ (j + 1)) le_rfl
          (by dsimp [doublingTower]; omega)
        rw [Finset.sum_range_succ]
        exact (abs_sub_le _ _ _).trans (add_le_add ih hstep)
    have hlast := hbound (doublingTower m₀ (Nat.find hex))
      (le_trans hm₀ (by linarith [doublingTower_gt hm₀_16 (Nat.find hex)])) N hk_lb hk_ub
    calc |f m₀ - f N|
        ≤ |f m₀ - f (doublingTower m₀ (Nat.find hex))| +
            |f (doublingTower m₀ (Nat.find hex)) - f N| := abs_sub_le _ _ _
      _ ≤ ∑ i ∈ Finset.range (Nat.find hex + 1),
            1 / Real.sqrt (Real.sqrt (doublingTower m₀ i : ℝ)) := by
          rw [Finset.sum_range_succ]; exact add_le_add (hwalk (Nat.find hex)) hlast
      _ ≤ ∑ i ∈ Finset.range (Nat.find hex + 1),
            (1 / 2 : ℝ) ^ i * (1 / Real.sqrt (Real.sqrt (m₀ : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ inv_fourthRoot_doublingTower_le hm₀_16 i
      _ = (∑ i ∈ Finset.range (Nat.find hex + 1), (1 / 2 : ℝ) ^ i) *
            (1 / Real.sqrt (Real.sqrt (m₀ : ℝ))) := by rw [← Finset.sum_mul]
      _ ≤ 2 * (1 / Real.sqrt (Real.sqrt (m₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right (hsum_half (Nat.find hex + 1)) (by positivity)
      _ = 2 / Real.sqrt (Real.sqrt (m₀ : ℝ)) := by ring
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let m₀ : ℕ := max M₀ (Nat.ceil ((4 / ε) ^ (4 : ℕ)) + 1)
    have hm₀_ge : M₀ ≤ m₀ := le_max_left _ _
    have hm₀_lt : (4 / ε) ^ (4 : ℕ) < (m₀ : ℝ) := by
      have hceil : (4 / ε) ^ (4 : ℕ) ≤ Nat.ceil ((4 / ε) ^ (4 : ℕ)) := Nat.le_ceil _
      have hcast : ((Nat.ceil ((4 / ε) ^ (4 : ℕ)) : ℝ) + 1) ≤ (m₀ : ℝ) := by
        exact_mod_cast (le_max_right M₀ (Nat.ceil ((4 / ε) ^ (4 : ℕ)) + 1))
      linarith
    have h4rt_lt : 4 / ε < Real.sqrt (Real.sqrt (m₀ : ℝ)) :=
      Real.lt_sqrt_of_sq_lt (Real.lt_sqrt_of_sq_lt (by
        calc ((4 / ε) ^ 2) ^ 2 = (4 / ε) ^ (4 : ℕ) := by ring
          _ < (m₀ : ℝ) := hm₀_lt))
    have h4_lt : 4 / Real.sqrt (Real.sqrt (m₀ : ℝ)) < ε := by
      have hpos : 0 < Real.sqrt (Real.sqrt (m₀ : ℝ)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m₀)))
      rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hε] at h4rt_lt; linarith
    refine ⟨2 * m₀ ^ 2, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    rw [Real.dist_eq]
    calc |f n₁ - f n₂|
        ≤ |f n₁ - f m₀| + |f m₀ - f n₂| := abs_sub_le _ _ _
      _ = |f m₀ - f n₁| + |f m₀ - f n₂| := by rw [abs_sub_comm (f n₁)]
      _ ≤ 2 / Real.sqrt (Real.sqrt (m₀ : ℝ)) + 2 / Real.sqrt (Real.sqrt (m₀ : ℝ)) :=
          add_le_add (htower_bound hm₀_ge hn₁) (htower_bound hm₀_ge hn₂)
      _ = 4 / Real.sqrt (Real.sqrt (m₀ : ℝ)) := by ring
      _ < ε := h4_lt
  exact cauchySeq_tendsto_of_complete hcauchy

end ConvergenceTools

end Papers.arxiv_2210_08543
