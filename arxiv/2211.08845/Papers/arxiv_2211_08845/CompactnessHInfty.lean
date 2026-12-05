/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma and Ajay K. Sharma,
   "Compact and order bounded sum of weighted differentiation composition operators",
   arXiv:2211.08845v1, https://arxiv.org/abs/2211.08845. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08845.Compactness

/-!
# Coefficient Bounds and $H^\infty(\mathbb{D})$ Monomial-to-Quotient Vanishing

This module supplies the coefficient-bounding and $H^\infty(\mathbb{D})$ test-function lemmas
used in Section 4 of Aakriti Sharma and Ajay K. Sharma, *"Compact and order
bounded sum of weighted differentiation composition operators"* (`arXiv:2211.08845v1`):

1. **`exists_bound_weight_mul_u_of_map`**: any operator $T : X \to H_\nu^\infty(\mathbb{D})$
   realizing $S_{\vec{u},\tau}^n$ on monomials satisfies $\sup_{z \in \mathbb{D}} \nu(z)
   |u_k(z)| < \infty$ for all $0 \le k \le n$.
2. **`hasBoundedDiskWeightSum_of_vanishing_and_u_bd`**: boundary vanishing
   (`HasVanishingDiskWeightSum`) together with $\sup_{z \in \mathbb{D}} \nu(z)|u_k(z)| < \infty$
   yields `HasBoundedDiskWeightSum`.
3. **`compactness_hInfty_v_imp_iii`**: implication `(v) ⇒ (iii)` of Theorem 2(A) for
   $X = H^\infty(\mathbb{D})$ ($\gamma = 0$), proved via the weighted-sum small-gain estimate
   on $\sigma_a^k - a^k$ ($1 \le k \le n$) and high-degree monomials $p_m$.
4. **`isBoundedDiskOperator_of_hasBoundedDiskWeightSum`**: `HasBoundedDiskWeightSum` implies
   `IsBoundedDiskOperator` via `sumWeightedDiffCompWeighted`.

## Main declarations

* `Papers.arxiv_2211_08845.exists_bound_weight_mul_u_of_map`
* `Papers.arxiv_2211_08845.hasBoundedDiskWeightSum_of_vanishing_and_u_bd`
* `Papers.arxiv_2211_08845.compactness_hInfty_v_imp_iii`
* `Papers.arxiv_2211_08845.isBoundedDiskOperator_of_hasBoundedDiskWeightSum`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Section 4, Theorem 2 (, lines 322–484): auxiliary coefficient-bounding and
    $H^\infty$ `(v) ⇒ (iii)` steps.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

private lemma iteratedDeriv_pow_eq_descFactorial (i k : ℕ) (w : ℂ) :
    iteratedDeriv i (fun z : ℂ ↦ z ^ k) w =
      (Nat.descFactorial k i : ℂ) * w ^ (k - i) := by
  induction i generalizing k with
  | zero =>
    simp
  | succ i ih =>
    cases k with
    | zero =>
      rw [iteratedDeriv_succ']
      simp
    | succ m =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun z : ℂ ↦ z ^ (m + 1)) =
          fun z : ℂ ↦ ((m + 1 : ℕ) : ℂ) * z ^ m := by
        ext z
        rw [deriv_fun_pow differentiableAt_id]
        simp
      rw [hderiv]
      have hconst : iteratedDeriv i (fun z : ℂ ↦ ((m + 1 : ℕ) : ℂ) * z ^ m) w =
          ((m + 1 : ℕ) : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z ^ m) w := by
        simp
      rw [hconst, ih m, ← mul_assoc, ← Nat.cast_mul, ← Nat.succ_descFactorial_succ,
        Nat.succ_sub_succ]

private lemma iteratedDeriv_pow_self_eq_factorial (k : ℕ) (w : ℂ) :
    iteratedDeriv k (fun z : ℂ ↦ z ^ k) w = (k.factorial : ℂ) := by
  rw [iteratedDeriv_pow_eq_descFactorial, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]

private lemma iteratedDeriv_pow_of_lt {i k : ℕ} (hki : k < i) (w : ℂ) :
    iteratedDeriv i (fun z : ℂ ↦ z ^ k) w = 0 := by
  rw [iteratedDeriv_pow_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hki,
    Nat.cast_zero, zero_mul]

private lemma descFactorial_le_factorial (k i : ℕ) :
    Nat.descFactorial k i ≤ k.factorial := by
  induction i generalizing k with
  | zero =>
    rw [Nat.descFactorial_zero]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  | succ i ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.succ_descFactorial_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul_left (m + 1) (ih m)

/-- Every operator $T : X \to H_\nu^\infty$ realizing $S_{\vec{u},\tau}^n$ on monomials has
uniformly bounded weighted coefficients $\sup_{z \in \mathbb{D}} \nu(z)|u_k(z)| < \infty$ for
all $0 \le k \le n$. -/
theorem exists_bound_weight_mul_u_of_map {X : Type*} [FunLike X ℂ ℂ]
    {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : X → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z)
    (monomial : ℕ → X)
    (hmon_apply : ∀ (m : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) 1 → monomial m z = z ^ m) :
    ∀ k ≤ n, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖u k z‖ ≤ Ck := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    choose Ci hCi0 hCi using fun i (hi : i < k) ↦ ih i hi (le_of_lt (lt_of_lt_of_le hi hk))
    set B : ℝ := ‖T (monomial k)‖ +
      ∑ i ∈ Finset.range k, (k.factorial : ℝ) * (if hi : i < k then Ci i hi else 0)
    have hB0 : 0 ≤ B := by
      refine add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs with hi
      · exact mul_nonneg (Nat.cast_nonneg _) (hCi0 i hi)
      · exact mul_nonneg (Nat.cast_nonneg _) le_rfl
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    refine ⟨B / (k.factorial : ℝ), div_nonneg hB0 (Nat.cast_nonneg _), fun z hz ↦ ?_⟩
    rw [le_div_iff₀' hfac_pos]
    have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    have hτz_le1 : ‖τ z‖ ≤ 1 := (mem_ball_zero_iff.mp (hτ.mapsTo hz)).le
    have hTk : T (monomial k) z =
        ∑ i ∈ Finset.range (k + 1), u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z) := by
      rw [hT_apply, sumWeightedDiffComp_congr_ball u hτ n (hmon_apply k) z,
        sumWeightedDiffComp_apply_of_mem u τ n _ hz]
      have hsplit := Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1))
        (f := fun i ↦ u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z))
      refine (hsplit fun i _ hi_not ↦ ?_).symm
      have hki : k < i := by
        simp only [Finset.mem_range] at hi_not
        omega
      rw [iteratedDeriv_pow_of_lt hki, mul_zero]
    rw [Finset.sum_range_succ, iteratedDeriv_pow_self_eq_factorial] at hTk
    have huk_eq : u k z * (k.factorial : ℂ) =
        T (monomial k) z -
          ∑ i ∈ Finset.range k, u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z) := by
      rw [hTk, add_sub_cancel_left]
    have hnorm_lhs : (k.factorial : ℝ) * (ν z * ‖u k z‖) =
        ν z * ‖u k z * (k.factorial : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    rw [hnorm_lhs, huk_eq]
    calc ν z * ‖T (monomial k) z -
            ∑ i ∈ Finset.range k, u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖
        ≤ ν z * (‖T (monomial k) z‖ +
            ‖∑ i ∈ Finset.range k, u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖) := by
          gcongr; exact norm_sub_le _ _
      _ = ν z * ‖T (monomial k) z‖ +
            ν z * ‖∑ i ∈ Finset.range k, u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖ := by
          ring
      _ ≤ ‖T (monomial k)‖ +
            ∑ i ∈ Finset.range k, (k.factorial : ℝ) * (if hi : i < k then Ci i hi else 0) := by
          refine add_le_add (DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz) ?_
          calc ν z * ‖∑ i ∈ Finset.range k, u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖
              ≤ ν z * ∑ i ∈ Finset.range k,
                  ‖u i z * iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖ := by
                gcongr; exact norm_sum_le _ _
            _ = ∑ i ∈ Finset.range k,
                  (ν z * ‖u i z‖) * ‖iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul]; ring
            _ ≤ ∑ i ∈ Finset.range k,
                  (k.factorial : ℝ) * (if hi : i < k then Ci i hi else 0) := by
                refine Finset.sum_le_sum fun i hi_mem ↦ ?_
                have hi : i < k := Finset.mem_range.mp hi_mem
                rw [dite_eq_left_of_eq_true (eq_true hi)]
                have hderiv_le : ‖iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖ ≤
                    (k.factorial : ℝ) := by
                  rw [iteratedDeriv_pow_eq_descFactorial, norm_mul, Complex.norm_natCast,
                    norm_pow]
                  have hdf : (Nat.descFactorial k i : ℝ) ≤ (k.factorial : ℝ) := by
                    exact_mod_cast descFactorial_le_factorial k i
                  calc (Nat.descFactorial k i : ℝ) * ‖τ z‖ ^ (k - i)
                      ≤ (k.factorial : ℝ) * 1 ^ (k - i) := by gcongr
                    _ = (k.factorial : ℝ) := by simp
                calc (ν z * ‖u i z‖) * ‖iteratedDeriv i (fun w : ℂ ↦ w ^ k) (τ z)‖
                    ≤ Ci i hi * (k.factorial : ℝ) :=
                      mul_le_mul (hCi i hi z hz) hderiv_le (norm_nonneg _) (hCi0 i hi)
                  _ = (k.factorial : ℝ) * Ci i hi := mul_comm _ _

/-- `HasVanishingDiskWeightSum` plus coefficient bounds `ν z * ‖u k z‖ ≤ Ck` implies
`HasBoundedDiskWeightSum`. -/
theorem hasBoundedDiskWeightSum_of_vanishing_and_u_bd {ν : ℂ → ℝ}
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} (_hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (n : ℕ)
    (hu_bd : ∀ k ≤ n, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖u k z‖ ≤ Ck)
    (hii : HasVanishingDiskWeightSum ν u τ γ n) :
    HasBoundedDiskWeightSum ν u τ γ n := by
  obtain ⟨r, hr0, hr1, hr⟩ := hii 1 zero_lt_one
  choose Ck hCk0 hCk using fun k (hk : k ≤ n) ↦ hu_bd k hk
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  set M_in : ℝ := ∑ k ∈ Finset.range (n + 1),
    (if hk : k ≤ n then Ck k hk else 0) * max 1 ((1 - r ^ 2) ^ (-((k : ℝ) + γ)))
  have hM_in0 : 0 ≤ M_in := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (le_trans zero_le_one (le_max_left _ _))
    split_ifs with hk
    · exact hCk0 k hk
    · exact le_rfl
  refine ⟨max 1 M_in, le_trans zero_le_one (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hτr : r < ‖τ z‖
  · exact (hr z hz hτr).le.trans (le_max_left _ _)
  · push Not at hτr
    have h1τ_ge : 1 - r ^ 2 ≤ 1 - ‖τ z‖ ^ 2 := by nlinarith [norm_nonneg (τ z)]
    refine (Finset.sum_le_sum fun k hk_mem ↦ ?_).trans (le_max_right _ _)
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    rw [dite_eq_left_of_eq_true (eq_true hk), diskWeightQuotient_def]
    have hpow_le : (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) ≤
        max 1 ((1 - r ^ 2) ^ (-((k : ℝ) + γ))) := by
      rcases le_total 0 ((k : ℝ) + γ) with hpos | hneg
      · refine (Real.rpow_le_rpow_of_nonpos h1r2_pos h1τ_ge (neg_nonpos.mpr hpos)).trans
          (le_max_right _ _)
      · have h1τ_le1 : 1 - ‖τ z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (τ z)]
        exact (Real.rpow_le_one (by linarith) h1τ_le1 (by linarith)).trans (le_max_left _ _)
    exact mul_le_mul (hCk k hk z hz) hpow_le
      (Real.rpow_pos_of_pos (by linarith) _).le (hCk0 k hk)

private lemma descFactorial_le_pow (m i : ℕ) :
    (Nat.descFactorial m i : ℝ) ≤ (m : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    have h1 : ((m - i : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m i
    exact mul_le_mul h1 ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma bernoulli_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * s ≤ (1 - s) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1s : 0 ≤ 1 - s := by linarith
    have hsq : 0 ≤ (m : ℝ) * (s * s) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs0 hs0)
    nlinarith

private lemma one_sub_sq_mul_rpow_le_two_pow_ct {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {s : ℝ}
    (hs : 0 ≤ s) :
    (1 - ‖a‖ ^ 2) ^ s * (1 - ‖a‖) ^ (-s) ≤ (2 : ℝ) ^ s := by
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have hfac : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
  calc (1 - ‖a‖ ^ 2) ^ s * (1 - ‖a‖) ^ (-s)
      = ((1 - ‖a‖) * (1 + ‖a‖)) ^ s * (1 - ‖a‖) ^ (-s) := by rw [hfac]
    _ = ((1 - ‖a‖) ^ s * (1 + ‖a‖) ^ s) * (1 - ‖a‖) ^ (-s) := by
        rw [Real.mul_rpow h1a.le (by positivity)]
    _ = ((1 - ‖a‖) ^ s * (1 - ‖a‖) ^ (-s)) * (1 + ‖a‖) ^ s := by ring
    _ = (1 + ‖a‖) ^ s := by
        rw [← Real.rpow_add h1a, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs

private lemma norm_le_of_hasSum_le_ct {f : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    {g : ℕ → ℝ} {t : ℝ} (hg : HasSum g t) (hfg : ∀ m : ℕ, ‖f m‖ ≤ g m) :
    ‖s‖ ≤ t := by
  have hnorm_sum : Summable fun m ↦ ‖f m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfg hg.summable
  calc ‖s‖ = ‖∑' m : ℕ, f m‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖f m‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, g m := hnorm_sum.tsum_le_tsum hfg hg.summable
    _ = t := hg.tsum_eq

private lemma tendsto_norm_diskMoebius_pow_sub_zero_of_zero {ν : ℂ → ℝ} [IsDiskWeight ν]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ)
    (hu_bd : ∀ k ≤ n, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖u k z‖ ≤ Ck)
    (hv : HasVanishingMonomialWeightedNorm ν u τ 0 n)
    {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ a : ℂ, a ∈ ball (0 : ℂ) 1 → r < ‖a‖ →
        ∀ z ∈ ball (0 : ℂ) 1,
          ν z * ‖sumWeightedDiffComp u τ n
            (fun w : ℂ ↦ diskKernelMoebiusPow 0 k a w - a ^ k) z‖ < ε := by
  intro ε hε
  choose Ck hCk0 hCk using fun j (hj : j ≤ n) ↦ hu_bd j hj
  set C_u : ℝ := ∑ j ∈ Finset.range (n + 1), if hj : j ≤ n then Ck j hj else 0
  have hCu0 : 0 ≤ C_u := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hj
    · exact hCk0 j hj
    · exact le_rfl
  set ε₁ : ℝ := ε / ((2 : ℝ) ^ k + 1)
  have hε₁ : 0 < ε₁ := by positivity
  set ε₂ : ℝ := ε₁ / (2 * (2 : ℝ) ^ k)
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨N, hN⟩ := hv ε₂ hε₂
  set B_head : ℝ := C_u * (((N + k : ℕ) : ℝ) + 1) ^ n
  have hB_head0 : 0 ≤ B_head := by positivity
  have hmon_head : ∀ (m : ℕ), m ≤ N + k → ∀ z ∈ ball (0 : ℂ) 1,
      ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ B_head := by
    intro m hm z hz
    have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    have hτz1 : ‖τ z‖ ≤ 1 := (mem_ball_zero_iff.mp (hτ.mapsTo hz)).le
    rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz]
    calc ν z * ‖∑ j ∈ Finset.range (n + 1), u j z * iteratedDeriv j (fun w : ℂ ↦ w ^ m) (τ z)‖
        ≤ ν z * ∑ j ∈ Finset.range (n + 1),
            ‖u j z * iteratedDeriv j (fun w : ℂ ↦ w ^ m) (τ z)‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (n + 1),
            (ν z * ‖u j z‖) * ‖iteratedDeriv j (fun w : ℂ ↦ w ^ m) (τ z)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul]; ring
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            (if hj : j ≤ n then Ck j hj else 0) * (((N + k : ℕ) : ℝ) + 1) ^ n := by
          refine Finset.sum_le_sum fun j hj_mem ↦ ?_
          have hj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
          rw [dite_eq_left_of_eq_true (eq_true hj)]
          have hderiv_le : ‖iteratedDeriv j (fun w : ℂ ↦ w ^ m) (τ z)‖ ≤
              (((N + k : ℕ) : ℝ) + 1) ^ n := by
            rw [iteratedDeriv_pow_eq_descFactorial, norm_mul, Complex.norm_natCast, norm_pow]
            have hm_le : (m : ℝ) ≤ ((N + k : ℕ) : ℝ) + 1 := by
              have : (m : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast hm
              linarith
            calc (Nat.descFactorial m j : ℝ) * ‖τ z‖ ^ (m - j)
                ≤ (m : ℝ) ^ j * 1 ^ (m - j) := by
                  gcongr
                  exact descFactorial_le_pow m j
              _ = (m : ℝ) ^ j := by simp
              _ ≤ (((N + k : ℕ) : ℝ) + 1) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le j
              _ ≤ (((N + k : ℕ) : ℝ) + 1) ^ n :=
                  pow_le_pow_right₀
                    (by linarith [show (0 : ℝ) ≤ ((N + k : ℕ) : ℝ) by positivity]) hj
          exact mul_le_mul (hCk j hj z hz) hderiv_le (norm_nonneg _) (hCk0 j hj)
      _ = B_head := by rw [← Finset.sum_mul]
  set C_head : ℝ := ∑ d ∈ Finset.range (k + 1),
    ∑ m ∈ Finset.range N, risingCoeff (d : ℝ) m * B_head
  have hC_head0 : 0 ≤ C_head :=
    Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (risingCoeff_nonneg (Nat.cast_nonneg d) m) hB_head0
  set δ : ℝ := ε₁ / (2 * (C_head + 1))
  have hδ_pos : 0 < δ := by positivity
  set r : ℝ := max (1 / 2) (Real.sqrt (max 0 (1 - δ / 2)))
  refine ⟨r, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, fun a ha hr z hz ↦ ?_⟩
  · rw [max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Real.sqrt_lt' zero_lt_one]
    simp only [one_pow, max_lt_iff]
    exact ⟨zero_lt_one, by linarith⟩
  · have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have ha_le1 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    have hs_lt_δ : 1 - ‖a‖ ^ 2 < δ := by
      have hr_sq : Real.sqrt (max 0 (1 - δ / 2)) < ‖a‖ :=
        lt_of_le_of_lt (le_max_right (1 / 2) _) hr
      rw [← Real.sqrt_sq (norm_nonneg a)] at hr_sq
      have h1 : max 0 (1 - δ / 2) < ‖a‖ ^ 2 :=
        (Real.sqrt_lt_sqrt_iff (le_max_left _ _)).mp hr_sq
      linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
    have hsub_decomp : (fun w : ℂ ↦ diskKernelMoebiusPow 0 k a w - a ^ k) =
        ∑ j ∈ Finset.range k,
          ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) •
            fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1) := by
      ext w
      rw [diskKernelMoebiusPow_eq_sum_sub 0 k a w, Finset.sum_range_succ']
      simp [diskKernelPower_zero]
    have hterm_holo : ∀ j : ℕ,
        DifferentiableOn ℂ (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1))
          (ball (0 : ℂ) 1) := fun j ↦
      (differentiableOn_diskKernelPower 0 ha).mul
        ((differentiableOn_const a).sub (differentiableOn_diskMoebius ha) |>.pow (j + 1))
    have hS_sub : sumWeightedDiffComp u τ n
        (fun w : ℂ ↦ diskKernelMoebiusPow 0 k a w - a ^ k) z =
        ∑ j ∈ Finset.range k,
          ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z := by
      rw [hsub_decomp]
      have hlin : ∀ m : ℕ,
          sumWeightedDiffComp u τ n
            (∑ j ∈ Finset.range m,
              ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) •
                fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z =
          ∑ j ∈ Finset.range m,
            ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) *
              sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z := by
        intro m
        induction m with
        | zero => simp
        | succ d ih =>
          have hsum_holo : DifferentiableOn ℂ
              (∑ j ∈ Finset.range d,
                ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) •
                  fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1))
              (ball (0 : ℂ) 1) := by
            have h1 : DifferentiableOn ℂ
                (fun w : ℂ ↦ ∑ j ∈ Finset.range d,
                  ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) *
                    (diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)))
                (ball (0 : ℂ) 1) :=
              DifferentiableOn.fun_sum fun j _ ↦ (hterm_holo j).const_mul _
            exact h1.congr fun w _ ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_range_succ _ d, Finset.sum_range_succ _ d,
            sumWeightedDiffComp_add u hτ n hsum_holo ((hterm_holo d).const_smul _) z,
            ih, sumWeightedDiffComp_smul u τ n _ _ z]
      exact hlin k
    have hj_bound : ∀ j ∈ Finset.range k,
        ν z * ‖sumWeightedDiffComp u τ n
          (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z‖ < ε₁ := by
      intro j hj_mem
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj_mem)
      set d : ℕ := j + 1
      have hd1 : 1 ≤ d := Nat.succ_pos j
      have hseries := hasSum_sumWeightedDiffComp_kernelSubPow u hτ n le_rfl d ha hz
      set g : ℕ → ℂ := fun m ↦
        (((1 - ‖a‖ ^ 2 : ℝ) ^ (0 + (d : ℝ)) : ℝ) : ℂ) *
          (risingCoeff (2 * (0 : ℝ) + (d : ℝ)) m : ℂ) * (star a) ^ m *
          sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + d)) z
      set S_g : ℂ := sumWeightedDiffComp u τ n
        (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ d) z
      have hseries_tail : HasSum (fun m ↦ g (m + N)) (S_g - ∑ m ∈ Finset.range N, g m) :=
        (hasSum_nat_add_iff (f := g) N).mpr (by rwa [sub_add_cancel])
      have hhead_le : ν z * ‖∑ m ∈ Finset.range N, g m‖ < ε₁ / 2 := by
        have h1 : ν z * ‖∑ m ∈ Finset.range N, g m‖ ≤
            (1 - ‖a‖ ^ 2) * ∑ m ∈ Finset.range N, risingCoeff (d : ℝ) m * B_head := by
          calc ν z * ‖∑ m ∈ Finset.range N, g m‖
              ≤ ν z * ∑ m ∈ Finset.range N, ‖g m‖ := by gcongr; exact norm_sum_le _ _
            _ = ∑ m ∈ Finset.range N,
                  ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * risingCoeff (d : ℝ) m * ‖a‖ ^ m) *
                    (ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + d)) z‖) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                have hrc_nn : 0 ≤ risingCoeff (d : ℝ) m :=
                  risingCoeff_nonneg (Nat.cast_nonneg d) m
                simp only [g, zero_add, mul_zero, norm_mul, norm_pow, norm_star, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le,
                  Real.norm_of_nonneg hrc_nn]
                ring
            _ ≤ ∑ m ∈ Finset.range N,
                  ((1 - ‖a‖ ^ 2) * risingCoeff (d : ℝ) m * 1) * B_head := by
                refine Finset.sum_le_sum fun m hm_mem ↦ ?_
                have hmN : m < N := Finset.mem_range.mp hm_mem
                have hrc_nn : 0 ≤ risingCoeff (d : ℝ) m :=
                  risingCoeff_nonneg (Nat.cast_nonneg d) m
                have hrpow_le : (1 - ‖a‖ ^ 2) ^ (d : ℝ) ≤ 1 - ‖a‖ ^ 2 := by
                  rw [Real.rpow_natCast]
                  simpa using pow_le_pow_of_le_one ha_pos.le ha_le1 hd1
                have hapow_le : ‖a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg a) ha1.le
                have hmon_le : ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + d)) z‖ ≤
                    B_head := hmon_head (m + d) (by omega) z hz
                have hcoeff_le : (1 - ‖a‖ ^ 2) ^ (d : ℝ) * risingCoeff (d : ℝ) m * ‖a‖ ^ m ≤
                    (1 - ‖a‖ ^ 2) * risingCoeff (d : ℝ) m * 1 := by gcongr
                exact mul_le_mul hcoeff_le hmon_le
                  (mul_nonneg hν_nn (norm_nonneg _)) (by positivity)
            _ = (1 - ‖a‖ ^ 2) * ∑ m ∈ Finset.range N, risingCoeff (d : ℝ) m * B_head := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ by ring
        have hsum_le : ∑ m ∈ Finset.range N, risingCoeff (d : ℝ) m * B_head ≤ C_head :=
          Finset.single_le_sum
            (fun d' _ ↦ Finset.sum_nonneg fun m _ ↦
              mul_nonneg (risingCoeff_nonneg (Nat.cast_nonneg d') m) hB_head0)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
        have h2 : (1 - ‖a‖ ^ 2) * ∑ m ∈ Finset.range N, risingCoeff (d : ℝ) m * B_head <
            δ * (C_head + 1) :=
          mul_lt_mul'' hs_lt_δ (by linarith) ha_pos.le
            (Finset.sum_nonneg fun m _ ↦
              mul_nonneg (risingCoeff_nonneg (Nat.cast_nonneg d) m) hB_head0)
        have h3 : δ * (C_head + 1) = ε₁ / 2 := by
          dsimp only [δ]
          field_simp [hε₁.ne', (show (C_head + 1) ≠ 0 by positivity)]
        linarith
      have htail_le : ν z * ‖S_g - ∑ m ∈ Finset.range N, g m‖ ≤ ε₁ / 2 := by
        have hr_total' := (hasSum_one_sub_mul_rpow_real (norm_nonneg a) ha1 (d : ℝ)).mul_left
          ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂)
        have hr_tail' : HasSum
            (fun m : ℕ ↦ ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) *
              (risingCoeff (d : ℝ) (m + N) * ‖a‖ ^ (m + N)))
            (((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) * (1 - ‖a‖) ^ (-(d : ℝ)) -
              ∑ m ∈ Finset.range N, ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) *
                (risingCoeff (d : ℝ) m * ‖a‖ ^ m)) :=
          (hasSum_nat_add_iff
            (f := fun m : ℕ ↦ ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) *
              (risingCoeff (d : ℝ) m * ‖a‖ ^ m)) N).mpr (by rwa [sub_add_cancel])
        have hseries_ν : HasSum (fun m ↦ ((ν z : ℝ) : ℂ) * g (m + N))
            (((ν z : ℝ) : ℂ) * (S_g - ∑ m ∈ Finset.range N, g m)) :=
          hseries_tail.mul_left ((ν z : ℝ) : ℂ)
        have hnorm' : ‖((ν z : ℝ) : ℂ) * (S_g - ∑ m ∈ Finset.range N, g m)‖ ≤
            ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) * (1 - ‖a‖) ^ (-(d : ℝ)) -
              ∑ m ∈ Finset.range N, ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) *
                (risingCoeff (d : ℝ) m * ‖a‖ ^ m) := by
          refine norm_le_of_hasSum_le_ct hseries_ν hr_tail' fun m ↦ ?_
          have hrc_nn : 0 ≤ risingCoeff (d : ℝ) (m + N) :=
            risingCoeff_nonneg (Nat.cast_nonneg d) (m + N)
          have hv_lt := hN (m + N + d) (by omega) z hz
          rw [Real.rpow_zero, one_mul] at hv_lt
          have hnorm_lhs :
              ‖((ν z : ℝ) : ℂ) * g (m + N)‖ =
                ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * (risingCoeff (d : ℝ) (m + N) * ‖a‖ ^ (m + N))) *
                  (ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + N + d)) z‖) := by
            simp only [g, zero_add, mul_zero, norm_mul, norm_pow, norm_star, Complex.norm_real,
              Real.norm_of_nonneg hν_nn,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le,
              Real.norm_of_nonneg hrc_nn]
            ring
          rw [hnorm_lhs]
          exact (mul_le_mul_of_nonneg_left hv_lt.le (by positivity)).trans (by ring_nf; rfl)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν_nn] at hnorm'
        have hhead_nn : 0 ≤ ∑ m ∈ Finset.range N, ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) *
            (risingCoeff (d : ℝ) m * ‖a‖ ^ m) :=
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity)
            (mul_nonneg (risingCoeff_nonneg (Nat.cast_nonneg d) m) (pow_nonneg (norm_nonneg a) m))
        calc ν z * ‖S_g - ∑ m ∈ Finset.range N, g m‖
            ≤ ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * ε₂) * (1 - ‖a‖) ^ (-(d : ℝ)) := by linarith
          _ = ((1 - ‖a‖ ^ 2) ^ (d : ℝ) * (1 - ‖a‖) ^ (-(d : ℝ))) * ε₂ := by ring
          _ ≤ (2 : ℝ) ^ (d : ℝ) * ε₂ :=
              mul_le_mul_of_nonneg_right
                (one_sub_sq_mul_rpow_le_two_pow_ct ha (Nat.cast_nonneg d)) hε₂.le
          _ ≤ (2 : ℝ) ^ (k : ℝ) * ε₂ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_le.mpr hjk)) hε₂.le
          _ = (2 : ℝ) ^ k * ε₂ := by rw [Real.rpow_natCast]
          _ = ε₁ / 2 := by
              dsimp only [ε₂]
              field_simp [hε₁.ne']
      have hsplit_Sg : S_g = (∑ m ∈ Finset.range N, g m) + (S_g - ∑ m ∈ Finset.range N, g m) := by
        ring
      calc ν z * ‖S_g‖
          = ν z * ‖(∑ m ∈ Finset.range N, g m) + (S_g - ∑ m ∈ Finset.range N, g m)‖ := by
            conv_lhs => rw [hsplit_Sg]
        _ ≤ ν z * (‖∑ m ∈ Finset.range N, g m‖ + ‖S_g - ∑ m ∈ Finset.range N, g m‖) := by
            gcongr; exact norm_add_le _ _
        _ = ν z * ‖∑ m ∈ Finset.range N, g m‖ + ν z * ‖S_g - ∑ m ∈ Finset.range N, g m‖ := by ring
        _ < ε₁ / 2 + ε₁ / 2 := add_lt_add_of_lt_of_le hhead_le htail_le
        _ = ε₁ := add_halves ε₁
    rw [hS_sub]
    calc ν z * ‖∑ j ∈ Finset.range k,
            ((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) *
              sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z‖
        ≤ ν z * ∑ j ∈ Finset.range k,
            ‖((Nat.choose k (j + 1) : ℂ) * (-1 : ℂ) ^ (j + 1) * a ^ (k - (j + 1))) *
              sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℝ) * ε₁ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj_mem ↦ ?_
          simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_one, one_pow, mul_one]
          have hapow1 : ‖a‖ ^ (k - (j + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg a) ha1.le
          have hj_lt := (hj_bound j hj_mem).le
          calc ν z * ((Nat.choose k (j + 1) : ℝ) * ‖a‖ ^ (k - (j + 1)) *
                ‖sumWeightedDiffComp u τ n
                  (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z‖)
              = (Nat.choose k (j + 1) : ℝ) * ‖a‖ ^ (k - (j + 1)) *
                  (ν z * ‖sumWeightedDiffComp u τ n
                    (fun w : ℂ ↦ diskKernelPower 0 a w * (a - diskMoebius a w) ^ (j + 1)) z‖) := by
                ring
            _ ≤ (Nat.choose k (j + 1) : ℝ) * 1 * ε₁ := by gcongr
            _ = (Nat.choose k (j + 1) : ℝ) * ε₁ := by ring
      _ = (∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℝ)) * ε₁ := by rw [← Finset.sum_mul]
      _ < ((2 : ℝ) ^ k + 1) * ε₁ := by
          refine mul_lt_mul_of_pos_right ?_ hε₁
          have hbin : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) = (2 : ℝ) ^ k := by
            have h1 : (∑ j ∈ Finset.range (k + 1), Nat.choose k j : ℕ) = 2 ^ k :=
              Nat.sum_range_choose k
            exact_mod_cast h1
          rw [Finset.sum_range_succ'] at hbin
          have hnn : (0 : ℝ) ≤ (Nat.choose k 0 : ℝ) := Nat.cast_nonneg _
          linarith
      _ = ε := by
          dsimp only [ε₁]
          field_simp [hε.ne']

private lemma smallGain_diskWeightQuotient (n : ℕ) (C ε : ℝ) (hC0 : 0 < C) (hε : 0 < ε)
    (Q : ℕ → ℝ) (hQ_nn : ∀ k : ℕ, 0 ≤ Q k)
    (hQ0_bound : Q 0 ≤
      2 * (ε / (16 * ((∑ k ∈ Finset.Icc 1 n, (2 * ((n : ℝ) + 1) * (C + 1)) ^ k) + 1))) +
        (4 / (16 * ((n : ℝ) + 1) *
          ((∑ k ∈ Finset.Icc 1 n, (2 * ((n : ℝ) + 1) * (C + 1)) ^ k) + 1))) *
          ∑ i ∈ Finset.Icc 1 n, Q i)
    (hQk_bound : ∀ k ∈ Finset.Icc 1 n,
      Q k ≤ ε / (16 * ((∑ k ∈ Finset.Icc 1 n, (2 * ((n : ℝ) + 1) * (C + 1)) ^ k) + 1)) +
        Q 0 + C * ∑ i ∈ Finset.Ioc k n, Q i) :
    ∀ k ≤ n, Q k < ε := by
  set B : ℝ := 2 * ((n : ℝ) + 1) * (C + 1)
  have hB_ge2 : 2 ≤ B := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (2 : ℝ) = 2 * 1 * 1 := by ring
      _ ≤ 2 * ((n : ℝ) + 1) * (C + 1) := by gcongr <;> linarith
  set W : ℕ → ℝ := fun k ↦ B ^ k
  have hW_ge1 : ∀ k : ℕ, 1 ≤ W k := fun k ↦ one_le_pow₀ (by linarith)
  set W_sum : ℝ := ∑ k ∈ Finset.Icc 1 n, W k
  have hW_sum_nn : 0 ≤ W_sum := Finset.sum_nonneg fun k _ ↦ by linarith [hW_ge1 k]
  set M0 : ℝ := 16 * ((n : ℝ) + 1) * (W_sum + 1)
  have hM0_ge4 : 4 ≤ M0 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (4 : ℝ) = 4 * 1 * 1 := by ring
      _ ≤ 16 * ((n : ℝ) + 1) * (W_sum + 1) := by gcongr <;> linarith
  set ε_v : ℝ := ε / (16 * (W_sum + 1))
  have hε_v : 0 < ε_v := by positivity
  set S_W : ℝ := ∑ k ∈ Finset.Icc 1 n, W k * Q k
  have hS_W_nn : 0 ≤ S_W :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith [hW_ge1 k]) (hQ_nn k)
  have hsum_Q_le_SW : ∑ i ∈ Finset.Icc 1 n, Q i ≤ S_W :=
    Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_left (hQ_nn i) (hW_ge1 i)
  have hW_eps_eq : (W_sum + 1) * ε_v = ε / 16 := by
    dsimp only [ε_v]
    rw [← div_div, mul_div_cancel₀ _ (by linarith [hW_sum_nn] : W_sum + 1 ≠ 0)]
  have hW_eps : W_sum * ε_v ≤ ε / 16 := by
    calc W_sum * ε_v ≤ (W_sum + 1) * ε_v :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε_v.le
      _ = ε / 16 := hW_eps_eq
  have h4W_M0 : 4 * W_sum / M0 ≤ 1 / 4 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hM0_pos : 0 < M0 := by linarith [hM0_ge4]
    have hden : 4 * W_sum * 4 ≤ 1 * M0 := by
      calc 4 * W_sum * 4 ≤ 16 * 1 * (W_sum + 1) := by linarith
        _ ≤ 16 * ((n : ℝ) + 1) * (W_sum + 1) := by gcongr
        _ = 1 * M0 := by dsimp only [M0]; ring
    exact (div_le_div_iff₀ hM0_pos (by norm_num)).mpr hden
  have hW_Q0 : W_sum * Q 0 ≤ ε / 8 + (1 / 4) * S_W := by
    calc W_sum * Q 0 ≤ W_sum * (2 * ε_v + (4 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i) := by gcongr
      _ = 2 * (W_sum * ε_v) + (4 * W_sum / M0) * ∑ i ∈ Finset.Icc 1 n, Q i := by ring
      _ ≤ 2 * (ε / 16) + (1 / 4) * S_W := by
          gcongr
          exact Finset.sum_nonneg fun i _ ↦ hQ_nn i
      _ = ε / 8 + (1 / 4) * S_W := by ring
  have hdouble : ∑ k ∈ Finset.Icc 1 n, W k * (C * ∑ i ∈ Finset.Ioc k n, Q i) ≤ (1 / 2) * S_W := by
    have hrew : ∑ k ∈ Finset.Icc 1 n, W k * (C * ∑ i ∈ Finset.Ioc k n, Q i) =
        ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
          (if k < i then (W k * C) * Q i else 0) := by
      refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun i _ ↦ by ring
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hrew, Finset.sum_comm]
    calc ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (if k < i then (W k * C) * Q i else 0)
        ≤ ∑ i ∈ Finset.Icc 1 n, (1 / 2) * (W i * Q i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hinner : ∑ k ∈ Finset.Icc 1 n, (if k < i then (W k * C) * Q i else 0) ≤
              ∑ _k ∈ Finset.Icc 1 n, (W i / (2 * ((n : ℝ) + 1))) * Q i := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs with hki
            · have hWkC : W k * C ≤ W i / (2 * ((n : ℝ) + 1)) := by
                rw [le_div_iff₀ (by positivity)]
                have hBk1 : W k * B = W (k + 1) := by
                  dsimp only [W]; rw [pow_succ]
                have hBi : W (k + 1) ≤ W i :=
                  pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hki)
                have hC_le : 2 * ((n : ℝ) + 1) * C ≤ B := by
                  have : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
                  calc 2 * ((n : ℝ) + 1) * C ≤ 2 * ((n : ℝ) + 1) * (C + 1) := by gcongr; linarith
                    _ = B := rfl
                calc (W k * C) * (2 * ((n : ℝ) + 1))
                    = W k * (2 * ((n : ℝ) + 1) * C) := by ring
                  _ ≤ W k * B := by gcongr
                  _ = W (k + 1) := hBk1
                  _ ≤ W i := hBi
              exact mul_le_mul_of_nonneg_right hWkC (hQ_nn i)
            · exact mul_nonneg (div_nonneg (by linarith [hW_ge1 i]) (by positivity)) (hQ_nn i)
          have hcard : ((Finset.Icc 1 n).card : ℝ) ≤ (n : ℝ) + 1 := by
            rw [Nat.card_Icc]
            have : (n + 1 - 1 : ℕ) ≤ n := by omega
            have : ((n + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          calc ∑ k ∈ Finset.Icc 1 n, (if k < i then (W k * C) * Q i else 0)
              ≤ ∑ _k ∈ Finset.Icc 1 n, (W i / (2 * ((n : ℝ) + 1))) * Q i := hinner
            _ = ((Finset.Icc 1 n).card : ℝ) * ((W i / (2 * ((n : ℝ) + 1))) * Q i) := by
                simp [nsmul_eq_mul]
            _ ≤ ((n : ℝ) + 1) * ((W i / (2 * ((n : ℝ) + 1))) * Q i) := by
                gcongr
                exact mul_nonneg (div_nonneg (by linarith [hW_ge1 i]) (by positivity)) (hQ_nn i)
            _ = (1 / 2) * (W i * Q i) := by
                have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
                calc ((n : ℝ) + 1) * ((W i / (2 * ((n : ℝ) + 1))) * Q i)
                    = (W i * Q i / 2) * (((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
                      rw [div_eq_mul_inv, mul_inv]; ring
                  _ = (W i * Q i / 2) * 1 := by rw [div_self hn1_ne]
                  _ = (1 / 2) * (W i * Q i) := by ring
      _ = (1 / 2) * S_W := by rw [← Finset.mul_sum]
  have hS_W_master : S_W ≤ 3 * ε / 16 + (3 / 4) * S_W := by
    calc S_W ≤ ∑ k ∈ Finset.Icc 1 n, W k * (ε_v + Q 0 + C * ∑ i ∈ Finset.Ioc k n, Q i) := by
          refine Finset.sum_le_sum fun k hk_mem ↦ ?_
          exact mul_le_mul_of_nonneg_left (hQk_bound k hk_mem) (by linarith [hW_ge1 k])
      _ = W_sum * ε_v + W_sum * Q 0 +
            ∑ k ∈ Finset.Icc 1 n, W k * (C * ∑ i ∈ Finset.Ioc k n, Q i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl
      _ ≤ ε / 16 + (ε / 8 + (1 / 4) * S_W) + (1 / 2) * S_W := by linarith [hW_eps, hW_Q0, hdouble]
      _ = 3 * ε / 16 + (3 / 4) * S_W := by ring
  have hS_W_lt : S_W < ε := by linarith
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : ε_v ≤ ε / 16 := by
      have : ε_v * 1 ≤ ε_v * (W_sum + 1) := by gcongr; linarith
      linarith [hW_eps_eq]
    have hQ0_fin : Q 0 < ε := by
      have : (4 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i ≤ S_W := by
        have hM0_inv : 4 / M0 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact hM0_ge4
        calc (4 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i ≤ 1 * S_W := by
              gcongr; exact Finset.sum_nonneg fun i _ ↦ hQ_nn i
          _ = S_W := one_mul _
      linarith [hQ0_bound]
    exact hQ0_fin
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, hk⟩
    have hQk_le : Q k ≤ S_W :=
      (le_mul_of_one_le_left (hQ_nn k) (hW_ge1 k)).trans
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (by linarith [hW_ge1 j]) (hQ_nn j)) hk_mem)
    exact lt_of_le_of_lt hQk_le hS_W_lt

/-- Implication `(v) ⇒ (iii)` in Theorem 2(A) for $X = H^\infty(\mathbb{D})$ ($\gamma = 0$):
assuming uniform weighted coefficient bounds `hu_bd` and `HasVanishingMonomialWeightedNorm`,
proves `HasVanishingDiskWeightQuotient ν u τ 0 k` for all $k \le n$ via the weighted-sum
small-gain estimate on $\sigma_a^k - a^k$ ($1 \le k \le n$) and high-degree monomials $p_m$. -/
theorem compactness_hInfty_v_imp_iii {ν : ℂ → ℝ} [IsDiskWeight ν]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ)
    (hu_bd : ∀ k ≤ n, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖u k z‖ ≤ Ck)
    (hv : HasVanishingMonomialWeightedNorm ν u τ 0 n) :
    ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ 0 k := by
  suffices hunif : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, R < ‖τ z‖ → ∀ k ≤ n, diskWeightQuotient ν u τ 0 k z < ε by
    intro k hk ε hε
    obtain ⟨R, hR0, hR1, hR⟩ := hunif ε hε
    exact ⟨R, hR0, hR1, fun z hz hτz ↦ hR z hz hτz k hk⟩
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_hInfty n
  have hkernel_deriv : ∀ (k : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (i : ℕ), i ≤ n →
      ∀ w ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv i (diskKernelMoebiusPow 0 k a) w‖ ≤ C * (1 - ‖w‖ ^ 2) ^ (-(i : ℝ)) := by
    intro k a ha i hi w hw
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow 0 k a) w =
        iteratedDeriv i (DiskHInftySpace.kernelMoebiusPow k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (DiskHInftySpace.kernelMoebiusPow_apply_of_mem k ha hu').symm
    rw [hcongr]
    have h1 := hC (DiskHInftySpace.kernelMoebiusPow k ha) i hi w hw
    rw [add_zero] at h1
    have hw_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-(i : ℝ)) :=
      Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
    calc ‖iteratedDeriv i (DiskHInftySpace.kernelMoebiusPow k ha) w‖
        ≤ C * ‖DiskHInftySpace.kernelMoebiusPow k ha‖ * (1 - ‖w‖ ^ 2) ^ (-(i : ℝ)) := h1
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-(i : ℝ)) := by
          gcongr
          exact DiskHInftySpace.norm_kernelMoebiusPow_le k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-(i : ℝ)) := by ring
  set B : ℝ := 2 * ((n : ℝ) + 1) * (C + 1)
  have hB_ge2 : 2 ≤ B := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (2 : ℝ) = 2 * 1 * 1 := by ring
      _ ≤ 2 * ((n : ℝ) + 1) * (C + 1) := by gcongr <;> linarith
  set W : ℕ → ℝ := fun k ↦ B ^ k
  have hW_ge1 : ∀ k : ℕ, 1 ≤ W k := fun k ↦ one_le_pow₀ (by linarith)
  set W_sum : ℝ := ∑ k ∈ Finset.Icc 1 n, W k
  have hW_sum_nn : 0 ≤ W_sum := Finset.sum_nonneg fun k _ ↦ by linarith [hW_ge1 k]
  set M0 : ℝ := 16 * ((n : ℝ) + 1) * (W_sum + 1)
  have hM0_ge4 : 4 ≤ M0 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (4 : ℝ) = 4 * 1 * 1 := by ring
      _ ≤ 16 * ((n : ℝ) + 1) * (W_sum + 1) := by gcongr <;> linarith
  set ε_v : ℝ := ε / (16 * (W_sum + 1))
  have hε_v : 0 < ε_v := by positivity
  obtain ⟨N, hN⟩ := hv ε_v hε_v
  choose r_test hr0_test hr1_test hr_test using
    fun k (hk : 1 ≤ k) ↦ tendsto_norm_diskMoebius_pow_sub_zero_of_zero hτ n hu_bd hv hk ε_v hε_v
  set S_idx : Finset ℕ := insert 0 (Finset.Icc 1 n)
  set r_hi : ℝ := Finset.sup' S_idx (Finset.insert_nonempty _ _)
    fun k ↦ if hk : 1 ≤ k then r_test k hk else 1 / 2
  have hr_hi_lt1 : r_hi < 1 := by
    rw [Finset.sup'_lt_iff]
    intro k _
    split_ifs with hk
    · exact hr1_test k hk
    · norm_num
  set δ : ℝ := 1 / (2 * M0 * ((n : ℝ) + 1) * ((N : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  set r_small : ℝ := max (1 / 2) (Real.sqrt (max 0 (1 - δ / 2)))
  have hr_small_pos : 0 < r_small := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_small_lt1 : r_small < 1 := by
    rw [max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Real.sqrt_lt' zero_lt_one]
    simp only [one_pow, max_lt_iff]
    exact ⟨zero_lt_one, by linarith⟩
  set R : ℝ := max r_hi r_small
  refine ⟨R, lt_of_lt_of_le hr_small_pos (le_max_right _ _), max_lt hr_hi_lt1 hr_small_lt1, ?_⟩
  intro z hz hτz
  have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
  set a : ℂ := τ z
  have ha : a ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set s : ℝ := 1 - ‖a‖ ^ 2
  have hs_pos : 0 < s := by nlinarith [norm_nonneg a]
  have hs_le1 : s ≤ 1 := by nlinarith [norm_nonneg a]
  have hs_lt_δ : s < δ := by
    have hr_sq : Real.sqrt (max 0 (1 - δ / 2)) < ‖a‖ :=
      lt_of_le_of_lt (le_trans (le_max_right (1 / 2) _) (le_max_right r_hi _)) hτz
    rw [← Real.sqrt_sq (norm_nonneg a)] at hr_sq
    have h1 : max 0 (1 - δ / 2) < ‖a‖ ^ 2 :=
      (Real.sqrt_lt_sqrt_iff (le_max_left _ _)).mp hr_sq
    linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  set Q : ℕ → ℝ := fun k ↦ diskWeightQuotient ν u τ 0 k z
  have hQ_nn : ∀ k : ℕ, 0 ≤ Q k := fun k ↦ diskWeightQuotient_nonneg u hτ 0 k hz
  have hQ_eq : ∀ k : ℕ, Q k = ν z * ‖u k z‖ * s ^ (-(k : ℝ)) := by
    intro k
    dsimp only [Q, a, s]
    rw [diskWeightQuotient_def, add_zero]
  -- Step 1: High-degree monomial bound on Q 0
  have hs_prod_lt1 : 2 * M0 * ((n : ℝ) + 1) * ((N : ℝ) + 1) * s < 1 := by
    have h1 : s < 1 / (2 * M0 * ((n : ℝ) + 1) * ((N : ℝ) + 1)) := hs_lt_δ
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hn_s_le : ((n : ℝ) + 1) * s ≤ 1 / (2 * M0) := by
    rw [le_div_iff₀ (by positivity)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    have hpos_lhs : 0 ≤ 2 * M0 * ((n : ℝ) + 1) * s := by positivity
    calc ((n : ℝ) + 1) * s * (2 * M0)
        = (2 * M0 * ((n : ℝ) + 1) * s) * 1 := by ring
      _ ≤ (2 * M0 * ((n : ℝ) + 1) * s) * ((N : ℝ) + 1) := by gcongr
      _ = 2 * M0 * ((n : ℝ) + 1) * ((N : ℝ) + 1) * s := by ring
      _ ≤ 1 := hs_prod_lt1.le
  set m : ℕ := Nat.floor (1 / (M0 * s)) + n + 1
  have hm_cast : (m : ℝ) = (Nat.floor (1 / (M0 * s)) : ℝ) + (n : ℝ) + 1 := by simp [m]
  have hm_geN : N ≤ m := by
    have hfl := Nat.lt_floor_add_one (1 / (M0 * s))
    have hdiv : ((N : ℝ) + 1) ≤ 1 / (M0 * s) := by
      rw [le_div_iff₀ (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hpos : 0 ≤ M0 * ((N : ℝ) + 1) * s := by positivity
      have hpos2 : 0 ≤ M0 * ((N : ℝ) + 1) * s * ((n : ℝ) + 1) := by positivity
      calc ((N : ℝ) + 1) * (M0 * s)
          = (M0 * ((N : ℝ) + 1) * s) * 1 := by ring
        _ ≤ (M0 * ((N : ℝ) + 1) * s) * ((n : ℝ) + 1) := by gcongr
        _ ≤ 2 * (M0 * ((N : ℝ) + 1) * s * ((n : ℝ) + 1)) := by linarith
        _ = 2 * M0 * ((n : ℝ) + 1) * ((N : ℝ) + 1) * s := by ring
        _ ≤ 1 := hs_prod_lt1.le
    have : ((N : ℝ) + 1) ≤ (m : ℝ) := by
      rw [hm_cast]
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact_mod_cast (by linarith : (N : ℝ) ≤ (m : ℝ))
  have hms_le : (m : ℝ) * s ≤ 2 / M0 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / (M0 * s))
    have hterm1 : (1 / (M0 * s)) * s = 1 / M0 := by
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one, one_div]
    have hhalf : 1 / (2 * M0) ≤ 1 / M0 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2M0 : 1 / M0 + 1 / M0 = 2 / M0 := by ring
    calc (m : ℝ) * s ≤ (1 / (M0 * s) + ((n : ℝ) + 1)) * s := by
          gcongr; rw [hm_cast]; linarith
      _ = (1 / (M0 * s)) * s + ((n : ℝ) + 1) * s := by ring
      _ ≤ 1 / M0 + 1 / (2 * M0) := add_le_add hterm1.le hn_s_le
      _ ≤ 2 / M0 := by linarith
  have hms_half : (m : ℝ) * s ≤ 1 / 2 := by
    have : 2 / M0 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hms_le1 : (m : ℝ) * s ≤ 1 := by linarith
  have ha_pow_ge : 1 / 2 ≤ ‖a‖ ^ m := by
    have hbern := bernoulli_one_sub_le hs_pos.le hs_le1 m
    have hsq : (1 - s) ^ m = (‖a‖ ^ m) ^ 2 := by
      have h1s : 1 - s = ‖a‖ ^ 2 := by simp [s]
      rw [h1s, ← pow_mul, mul_comm, pow_mul]
    have hpow_ge_half : 1 / 2 ≤ (‖a‖ ^ m) ^ 2 := by linarith
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ ‖a‖ ^ m := pow_nonneg (norm_nonneg a) m
    have : (‖a‖ ^ m) ^ 2 < 1 / 2 := by nlinarith
    linarith
  have hsum_shift : ∀ f : ℕ → ℂ, ∑ x ∈ Finset.range n, f (x + 1) = ∑ i ∈ Finset.Icc 1 n, f i := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 n 1]
    simp only [zero_add]
    exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  have hQ0_bound : Q 0 ≤ 2 * ε_v + (4 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i := by
    have hS_mon : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
        u 0 z * a ^ m + ∑ i ∈ Finset.Icc 1 n,
          u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i)) := by
      rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, Finset.sum_range_succ']
      simp only [iteratedDeriv_pow_eq_descFactorial, Nat.descFactorial_zero, Nat.cast_one,
        Nat.sub_zero, one_mul]
      rw [add_comm, hsum_shift (fun i ↦ u i z * ((Nat.descFactorial m i : ℂ) * τ z ^ (m - i)))]
    have hu0_eq : u 0 z * a ^ m = sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z -
        ∑ i ∈ Finset.Icc 1 n, u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i)) := by
      rw [hS_mon, add_sub_cancel_right]
    have htri : ν z * ‖u 0 z‖ * ‖a‖ ^ m ≤
        ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ +
          (2 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i := by
      have hlhs : ν z * ‖u 0 z‖ * ‖a‖ ^ m = ν z * ‖u 0 z * a ^ m‖ := by
        rw [norm_mul, norm_pow]; ring
      rw [hlhs, hu0_eq]
      calc ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z -
              ∑ i ∈ Finset.Icc 1 n, u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i))‖
          ≤ ν z * (‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ +
              ‖∑ i ∈ Finset.Icc 1 n, u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i))‖) := by
            gcongr; exact norm_sub_le _ _
        _ = ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ +
              ν z * ‖∑ i ∈ Finset.Icc 1 n,
                u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i))‖ := by ring
        _ ≤ ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ +
              (2 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i := by
            refine add_le_add le_rfl ?_
            calc ν z * ‖∑ i ∈ Finset.Icc 1 n,
                    u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i))‖
                ≤ ν z * ∑ i ∈ Finset.Icc 1 n,
                    ‖u i z * ((Nat.descFactorial m i : ℂ) * a ^ (m - i))‖ := by
                  gcongr; exact norm_sum_le _ _
              _ = ∑ i ∈ Finset.Icc 1 n,
                    Q i * ((Nat.descFactorial m i : ℝ) * s ^ i) * ‖a‖ ^ (m - i) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [hQ_eq i]
                  have hsi_cancel : s ^ (-(i : ℝ)) * s ^ i = 1 := by
                    rw [← Real.rpow_natCast s i, ← Real.rpow_add hs_pos, neg_add_cancel,
                      Real.rpow_zero]
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
                  calc ν z * (‖u i z‖ * ((Nat.descFactorial m i : ℝ) * ‖a‖ ^ (m - i)))
                      = ν z * ‖u i z‖ * 1 * (Nat.descFactorial m i : ℝ) * ‖a‖ ^ (m - i) := by ring
                    _ = ν z * ‖u i z‖ * (s ^ (-(i : ℝ)) * s ^ i) *
                          (Nat.descFactorial m i : ℝ) * ‖a‖ ^ (m - i) := by rw [hsi_cancel]
                    _ = _ := by ring
              _ ≤ ∑ i ∈ Finset.Icc 1 n, (2 / M0) * Q i := by
                  refine Finset.sum_le_sum fun i hi_mem ↦ ?_
                  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
                  have hdesc_s : (Nat.descFactorial m i : ℝ) * s ^ i ≤ 2 / M0 := by
                    calc (Nat.descFactorial m i : ℝ) * s ^ i
                        ≤ (m : ℝ) ^ i * s ^ i := by gcongr; exact descFactorial_le_pow m i
                      _ = ((m : ℝ) * s) ^ i := (mul_pow _ _ i).symm
                      _ ≤ ((m : ℝ) * s) ^ 1 := pow_le_pow_of_le_one (by positivity) hms_le1 hi1
                      _ = (m : ℝ) * s := pow_one _
                      _ ≤ 2 / M0 := hms_le
                  have hapow1 : ‖a‖ ^ (m - i) ≤ 1 := pow_le_one₀ (norm_nonneg a) ha1.le
                  calc Q i * ((Nat.descFactorial m i : ℝ) * s ^ i) * ‖a‖ ^ (m - i)
                      ≤ Q i * (2 / M0) * 1 :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hdesc_s (hQ_nn i)) hapow1
                          (pow_nonneg (norm_nonneg a) _)
                          (mul_nonneg (hQ_nn i) (div_nonneg (by norm_num) (by linarith [hM0_ge4])))
                    _ = (2 / M0) * Q i := by ring
              _ = (2 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i := by rw [← Finset.mul_sum]
    have hv_m := hN m hm_geN z hz
    rw [Real.rpow_zero, one_mul] at hv_m
    have hQ0_eq : Q 0 = ν z * ‖u 0 z‖ := by
      rw [hQ_eq 0, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    rw [hQ0_eq]
    calc ν z * ‖u 0 z‖ = 2 * ((ν z * ‖u 0 z‖) * (1 / 2)) := by ring
      _ ≤ 2 * (ν z * ‖u 0 z‖ * ‖a‖ ^ m) := by gcongr
      _ ≤ 2 * (ε_v + (2 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i) := by linarith [htri, hv_m]
      _ = 2 * ε_v + (4 / M0) * ∑ i ∈ Finset.Icc 1 n, Q i := by ring
  -- Step 2: Test-function bound on Q k for 1 ≤ k ≤ n
  have hQk_bound : ∀ k ∈ Finset.Icc 1 n,
      Q k ≤ ε_v + Q 0 + C * ∑ i ∈ Finset.Ioc k n, Q i := by
    intro k hk_mem
    have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_mem
    set fk : ℂ → ℂ := fun w ↦ diskKernelMoebiusPow 0 k a w - a ^ k
    have hfk_deriv0 : iteratedDeriv 0 fk a = -a ^ k := by
      rw [iteratedDeriv_zero]
      dsimp only [fk]
      have h0 : diskKernelMoebiusPow 0 k a a = 0 := by
        simpa [iteratedDeriv_zero] using
          iteratedDeriv_diskKernelMoebiusPow_self_of_lt 0 (show 0 < k by omega) ha
      rw [h0, zero_sub]
    have hfk_deriv_pos : ∀ i : ℕ, 1 ≤ i →
        iteratedDeriv i fk a = iteratedDeriv i (diskKernelMoebiusPow 0 k a) a := by
      intro i hi1
      have hholo_k : DifferentiableOn ℂ (diskKernelMoebiusPow 0 k a) (ball (0 : ℂ) 1) :=
        (differentiableOn_diskKernelPower 0 ha).mul ((differentiableOn_diskMoebius ha).pow k)
      have hholo_c : DifferentiableOn ℂ (fun _ : ℂ ↦ a ^ k) (ball (0 : ℂ) 1) :=
        differentiableOn_const (a ^ k)
      have hsub := iteratedDeriv_fun_sub
        ((hholo_k.analyticAt (isOpen_ball.mem_nhds ha)).contDiffAt (n := i))
        ((hholo_c.analyticAt (isOpen_ball.mem_nhds ha)).contDiffAt (n := i))
      have hc0 : iteratedDeriv i (fun _ : ℂ ↦ a ^ k) a = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [iteratedDeriv_succ']
        simp
      simpa [fk, hc0] using hsub
    have hS_fk : sumWeightedDiffComp u τ n fk z =
        u 0 z * (-a ^ k) + u k z * iteratedDeriv k (diskKernelMoebiusPow 0 k a) a +
          ∑ i ∈ Finset.Ioc k n, u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a := by
      rw [sumWeightedDiffComp_apply_of_mem u τ n fk hz, Finset.sum_range_succ', hfk_deriv0,
        hsum_shift (fun i ↦ u i z * iteratedDeriv i fk (τ z))]
      have hsplit_Icc : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Ioc k n := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj_Icc : Disjoint (Finset.Icc 1 k) (Finset.Ioc k n) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
          omega
      rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
      have hleft : ∑ i ∈ Finset.Icc 1 k, u i z * iteratedDeriv i fk a =
          u k z * iteratedDeriv k (diskKernelMoebiusPow 0 k a) a := by
        have hk_in : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hk_in, hfk_deriv_pos k hk1]
        have hzero_rest : ∑ i ∈ (Finset.Icc 1 k).erase k, u i z * iteratedDeriv i fk a = 0 := by
          refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
          have ⟨hneq, hi_le⟩ := Finset.mem_erase.mp hi_mem
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_le).1
          have hik : i < k := by
            have := (Finset.mem_Icc.mp hi_le).2
            omega
          rw [hfk_deriv_pos i hi1, iteratedDeriv_diskKernelMoebiusPow_self_of_lt 0 hik ha,
            mul_zero]
        rw [hzero_rest, add_zero]
      have hright : ∑ i ∈ Finset.Ioc k n, u i z * iteratedDeriv i fk a =
          ∑ i ∈ Finset.Ioc k n, u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a := by
        refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
        have hki : k < i := (Finset.mem_Ioc.mp hi_mem).1
        rw [hfk_deriv_pos i (by omega)]
      rw [hleft, hright]
      ring
    have huk_eq : u k z * iteratedDeriv k (diskKernelMoebiusPow 0 k a) a =
        sumWeightedDiffComp u τ n fk z -
          (u 0 z * (-a ^ k) +
            ∑ i ∈ Finset.Ioc k n, u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a) := by
      rw [hS_fk]; ring
    have hrk_le : r_test k hk1 ≤ r_hi := by
      have hk_eq : (if hk : 1 ≤ k then r_test k hk else 1 / 2) = r_test k hk1 :=
        dite_eq_left_of_eq_true (eq_true hk1)
      have hk_in_S : k ∈ S_idx := Finset.mem_insert_of_mem hk_mem
      calc r_test k hk1 = (if hk : 1 ≤ k then r_test k hk else 1 / 2) := hk_eq.symm
        _ ≤ r_hi := Finset.le_sup' (fun j ↦ if hj : 1 ≤ j then r_test j hj else 1 / 2) hk_in_S
    have hfk_lt : ν z * ‖sumWeightedDiffComp u τ n fk z‖ < ε_v :=
      hr_test k hk1 a ha (lt_of_le_of_lt (le_trans hrk_le (le_max_left _ _)) hτz) z hz
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hQ0_eq : Q 0 = ν z * ‖u 0 z‖ := by
      rw [hQ_eq 0, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    calc Q k ≤ (k.factorial : ℝ) * Q k := le_mul_of_one_le_left (hQ_nn k) hfac1
      _ = ν z * ‖u k z * iteratedDeriv k (diskKernelMoebiusPow 0 k a) a‖ := by
          rw [hQ_eq k, norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self 0 k ha, add_zero]
          dsimp only [a, s]
          ring
      _ ≤ ν z * ‖sumWeightedDiffComp u τ n fk z‖ +
            (ν z * ‖u 0 z * (-a ^ k)‖ +
              ν z * ‖∑ i ∈ Finset.Ioc k n,
                u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖) := by
          rw [huk_eq]
          calc ν z * ‖sumWeightedDiffComp u τ n fk z -
                  (u 0 z * (-a ^ k) +
                    ∑ i ∈ Finset.Ioc k n,
                      u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a)‖
              ≤ ν z * (‖sumWeightedDiffComp u τ n fk z‖ +
                  ‖u 0 z * (-a ^ k) +
                    ∑ i ∈ Finset.Ioc k n,
                      u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖) := by
                gcongr; exact norm_sub_le _ _
            _ ≤ ν z * (‖sumWeightedDiffComp u τ n fk z‖ +
                  (‖u 0 z * (-a ^ k)‖ +
                    ‖∑ i ∈ Finset.Ioc k n,
                      u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖)) := by
                gcongr; exact norm_add_le _ _
            _ = _ := by ring
      _ ≤ ε_v + Q 0 + C * ∑ i ∈ Finset.Ioc k n, Q i := by
          have h0_le : ν z * ‖u 0 z * (-a ^ k)‖ ≤ Q 0 := by
            rw [hQ0_eq, norm_mul, norm_neg, norm_pow]
            calc ν z * (‖u 0 z‖ * ‖a‖ ^ k) = (ν z * ‖u 0 z‖) * ‖a‖ ^ k := by ring
              _ ≤ (ν z * ‖u 0 z‖) * 1 := by
                  gcongr
                  exact pow_le_one₀ (norm_nonneg a) ha1.le
              _ = ν z * ‖u 0 z‖ := by ring
          have hhi_le : ν z * ‖∑ i ∈ Finset.Ioc k n,
                u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖ ≤
              C * ∑ i ∈ Finset.Ioc k n, Q i := by
            calc ν z * ‖∑ i ∈ Finset.Ioc k n,
                    u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖
                ≤ ν z * ∑ i ∈ Finset.Ioc k n,
                    ‖u i z * iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖ := by
                  gcongr; exact norm_sum_le _ _
              _ = ∑ i ∈ Finset.Ioc k n,
                    (ν z * ‖u i z‖) * ‖iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul]; ring
              _ ≤ ∑ i ∈ Finset.Ioc k n, C * Q i := by
                  refine Finset.sum_le_sum fun i hi_mem ↦ ?_
                  have hin : i ≤ n := (Finset.mem_Ioc.mp hi_mem).2
                  calc (ν z * ‖u i z‖) * ‖iteratedDeriv i (diskKernelMoebiusPow 0 k a) a‖
                      ≤ (ν z * ‖u i z‖) * (C * (1 - ‖a‖ ^ 2) ^ (-(i : ℝ))) := by
                        gcongr
                        exact hkernel_deriv k ha i hin a ha
                    _ = C * Q i := by rw [hQ_eq i]; ring
              _ = C * ∑ i ∈ Finset.Ioc k n, Q i := by rw [← Finset.mul_sum]
          linarith [hfk_lt.le, h0_le, hhi_le]
  exact smallGain_diskWeightQuotient n C ε hC0 hε Q hQ_nn hQ0_bound hQk_bound

/-- `HasBoundedDiskWeightSum` implies `IsBoundedDiskOperator` for operators realizing
$S_{\vec{u},\tau}^n$. -/
theorem isBoundedDiskOperator_of_hasBoundedDiskWeightSum {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X] [Bornology X] [FunLike X ℂ ℂ]
    {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ)
    {T : X → DiskWeightedBanachSpace ν}
    (hT_apply : ∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z)
    (hX_holo : ∀ f : X, DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hX_zero : ∀ z : ℂ, (0 : X) z = 0)
    (hX_smul : ∀ (c : ℂ) (f : X) (z : ℂ), (c • f) z = c * f z)
    (hX_bdd : ∀ s : Set X, Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C)
    (hX_norm_nonneg : ∀ f : X, 0 ≤ ‖f‖)
    (hX_norm_eq_zero : ∀ f : X, ‖f‖ = 0 → f = 0)
    (hX_norm_smul : ∀ (c : ℂ) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖)
    (hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖))
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (f : X), ∀ k ≤ n, ∀ z ∈ ball (0 : ℂ) 1,
      ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)))
    (hb : HasBoundedDiskWeightSum ν u τ γ n) :
    IsBoundedDiskOperator T := by
  obtain ⟨M, hM0, hM⟩ := hb
  obtain ⟨C, hC0, hC⟩ := hderiv
  have hbound : ∀ (f : X) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
      ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ C * M * ‖f‖ := by
    intro f z hz
    have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    rw [sumWeightedDiffComp_apply_of_mem u τ n f hz]
    calc ν z * ‖∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z)‖
        ≤ ν z * ∑ k ∈ Finset.range (n + 1), ‖u k z * iteratedDeriv k f (τ z)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ν z * (‖u k z‖ * (C * ‖f‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hdk := hC f k hk_le (τ z) (hτ.mapsTo hz)
          rw [norm_mul]
          gcongr
      _ = (C * ‖f‖) * ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [diskWeightQuotient_def]
          ring
      _ ≤ (C * ‖f‖) * M := by
          gcongr
          · exact mul_nonneg hC0.le (hX_norm_nonneg f)
          · exact hM z hz
      _ = C * M * ‖f‖ := by ring
  rw [isBoundedDiskOperator_iff_norm_le]
  · refine ⟨C * M, mul_nonneg hC0.le hM0, fun f ↦ ?_⟩
    have hTf : T f = sumWeightedDiffCompWeighted u τ n ν hu hτ f (hX_holo f) (hbound f) := by
      refine DiskWeightedBanachSpace.ext fun z hz ↦ ?_
      rw [hT_apply, sumWeightedDiffCompWeighted_apply_of_mem u τ n ν hu hτ f (hX_holo f)
        (hbound f) hz]
    rw [hTf]
    exact norm_sumWeightedDiffCompWeighted_le u τ n ν hu hτ f (hX_holo f) (hbound f)
  · ext z
    rw [hT_apply 0 z, DiskWeightedBanachSpace.zero_apply]
    have h0 : ((0 : X) : ℂ → ℂ) = 0 := by ext w; exact hX_zero w
    rw [h0, sumWeightedDiffComp_zero]; rfl
  · intro c f
    ext z
    rw [hT_apply (c • f) z, DiskWeightedBanachSpace.smul_apply, hT_apply f z]
    have hcf : ((c • f : X) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by ext w; exact hX_smul c f w
    rw [hcf]
    exact sumWeightedDiffComp_smul u τ n c f z
  · exact hX_bdd
  · exact hX_norm_nonneg
  · exact hX_norm_eq_zero
  · exact hX_norm_smul
  · exact hX_tri

end Papers.arxiv_2211_08845
