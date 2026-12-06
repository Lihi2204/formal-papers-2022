module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.FliessSeriesAnalysis

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Resolvent Powers and Laplace-Borel Convolution Kernel (Section 5)

Establishes the coefficient formula, exponential growth bound, inverse Laplace-Borel kernel
evaluation, and one-block causal Volterra convolution bridge for Section 5 of Gowdridge, Dervilis,
and Worden (`arXiv:2209.05169v1`), proven under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `coeff_resolvent_pow`, `exp_bound_resolvent_pow`: explicit binomial coefficient formula and
  exponential bound for `(resolvent a x₀) ^ (m + 1)`.
- `fliessFunctional_resolvent_pow`: $F_{(1 - a x_0)^{-\alpha}}[\xi](t) = f_a^\alpha(t)$ (Eq. 47).
- `sum_wordsOfLength_succ_X_mul`, `sum_wordsOfLength_mul`: word-slice reindexing helpers.
- `fliessFunctional_resolvent_pow_mul_X_mul`:
  $F_{(1 - a x_0)^{-\alpha} x_1 g}[\xi](t) = \int_0^t f_a^\alpha(t - \tau)\,x(\tau)\,
  F_g[\xi](\tau)\,d\tau$ (Eq. 46 step).
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators TauCeti.WordSeries Papers.arxiv_2209_05169
open MeasureTheory intervalIntegral

section ResolventPowersAndConvolution

variable {X : Type*}

private lemma choose_add_le_two_pow_mul (k m : ℕ) :
    (Nat.choose (k + m) m : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ k := by
  have hchoose : Nat.choose (k + m) m ≤ 2 ^ (k + m) := by
    calc Nat.choose (k + m) m
        ≤ ∑ j ∈ Finset.range (k + m + 1), Nat.choose (k + m) j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (k + m) := Nat.sum_range_choose _
  have h' : ((Nat.choose (k + m) m : ℕ) : ℝ) ≤ ((2 ^ (k + m) : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  refine h'.trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm]

private lemma div_factorial_mul_div_factorial {k l d : ℕ} (hkl : k + l = d) (u v : ℝ) :
    (u ^ k / (k.factorial : ℝ)) * (v ^ l / (l.factorial : ℝ)) =
      ((Nat.choose d k : ℝ) * u ^ k * v ^ l) / (d.factorial : ℝ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ d)
  rw [show d - k = l by omega] at hch
  have hchr : (Nat.choose d k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) =
      (d.factorial : ℝ) := by exact_mod_cast hch
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hk0 hl0) hd0, ← hchr]
  ring

private lemma hockeyStick_choose (m : ℕ) :
    ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), Nat.choose (i + m) m) =
      Nat.choose (k + (m + 1)) (m + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, hockeyStick_choose m k]
    have heq1 : k + (m + 1) = k + 1 + m := by omega
    have heq2 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    rw [heq1, heq2, add_comm (Nat.choose (k + 1 + m) (m + 1)), Nat.choose_succ_succ']

private lemma replicate_append_eq_of_mul {x₀ : X} {k : ℕ} {p₁ p₂ : FreeMonoid X}
    (hp : p₁ * p₂ = (FreeMonoid.of x₀) ^ k) :
    p₁ = (FreeMonoid.of x₀) ^ p₁.toList.length ∧
      p₂ = (FreeMonoid.of x₀) ^ p₂.toList.length := by
  have hlist : p₁.toList ++ p₂.toList = List.replicate k x₀ := by
    rw [← FreeMonoid.toList_mul, hp, toList_of_pow]
  have h1 : p₁.toList = List.replicate p₁.toList.length x₀ := by
    have htake := congrArg (List.take p₁.toList.length) hlist
    rw [List.take_left, List.take_replicate] at htake
    have hlen : p₁.toList.length ≤ k := by
      have := congrArg List.length hlist
      rw [List.length_append, List.length_replicate] at this
      omega
    simpa [Nat.min_eq_left hlen] using htake
  have h2 : p₂.toList = List.replicate p₂.toList.length x₀ := by
    have hdrop := congrArg (List.drop p₁.toList.length) hlist
    rw [List.drop_left, List.drop_replicate] at hdrop
    have hlen : p₁.toList.length + p₂.toList.length = k := by
      have := congrArg List.length hlist
      rwa [List.length_append, List.length_replicate] at this
    have hsub : k - p₁.toList.length = p₂.toList.length := by omega
    rwa [hsub] at hdrop
  exact ⟨FreeMonoid.ext (by rw [toList_of_pow]; exact h1),
    FreeMonoid.ext (by rw [toList_of_pow]; exact h2)⟩

/-- Explicit coefficient formula for powers `(resolvent a x₀) ^ (m + 1)` over any ring `R`
(Section 5, Eq. 47). -/
theorem coeff_resolvent_pow {R : Type*} [Ring R] [DecidableEq X] (a : R) (x₀ : X) :
    ∀ (m : ℕ) (w : FreeMonoid X),
      TauCeti.WordSeries.coeff w ((resolvent a x₀) ^ (m + 1)) =
        if w = (FreeMonoid.of x₀) ^ w.toList.length then
          (Nat.choose (w.toList.length + m) m : R) * a ^ w.toList.length
        else 0
  | 0, w => by
    rw [pow_one, resolvent_coeff]
    simp
  | m + 1, w => by
    have ih := coeff_resolvent_pow a x₀ m
    rw [pow_succ, TauCeti.WordSeries.coeff_mul]
    simp_rw [ih, resolvent_coeff]
    by_cases hw : w = (FreeMonoid.of x₀) ^ w.toList.length
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]
      set k := w.toList.length
      have hw_k : w = (FreeMonoid.of x₀) ^ k := hw
      have hterm : ∀ p ∈ Finset.mulAntidiagonal w,
          (if p.1 = (FreeMonoid.of x₀) ^ p.1.toList.length then
            (Nat.choose (p.1.toList.length + m) m : R) * a ^ p.1.toList.length
          else 0) *
          (if p.2 = (FreeMonoid.of x₀) ^ p.2.toList.length then a ^ p.2.toList.length else 0) =
          (Nat.choose (p.1.toList.length + m) m : R) * a ^ k := by
        intro p hp
        have hp' : p.1 * p.2 = (FreeMonoid.of x₀) ^ k :=
          (Finset.mem_mulAntidiagonal.mp hp).trans hw_k
        obtain ⟨hp1, hp2⟩ := replicate_append_eq_of_mul hp'
        have hlen : p.1.toList.length + p.2.toList.length = k := by
          simpa only [FreeMonoid.toList_mul, List.length_append] using
            congrArg (fun u : FreeMonoid X ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h), mul_assoc, ← pow_add, hlen]
      rw [Finset.sum_congr rfl hterm]
      have hbij :
          ∑ p ∈ Finset.mulAntidiagonal w,
            (Nat.choose (p.1.toList.length + m) m : R) * a ^ k =
          ∑ i ∈ Finset.range (k + 1), (Nat.choose (i + m) m : R) * a ^ k := by
        refine Finset.sum_nbij' (fun p ↦ p.1.toList.length)
          (fun i ↦ ((FreeMonoid.of x₀) ^ i, (FreeMonoid.of x₀) ^ (k - i)))
          (fun p hp ↦ ?_) (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        · have hlen : p.1.toList.length + p.2.toList.length = k := by
            simpa only [FreeMonoid.toList_mul, List.length_append] using
              congrArg (fun u : FreeMonoid X ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
          exact Finset.mem_range.mpr (by omega)
        · rw [Finset.mem_range] at hi
          rw [Finset.mem_mulAntidiagonal, ← pow_add, Nat.add_sub_of_le (by omega)]
          exact hw_k.symm
        · have hp' : p.1 * p.2 = (FreeMonoid.of x₀) ^ k :=
            (Finset.mem_mulAntidiagonal.mp hp).trans hw_k
          obtain ⟨hp1, hp2⟩ := replicate_append_eq_of_mul hp'
          have hlen : p.1.toList.length + p.2.toList.length = k := by
            simpa only [FreeMonoid.toList_mul, List.length_append] using
              congrArg (fun u : FreeMonoid X ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
          have hp2len : p.2.toList.length = k - p.1.toList.length := by omega
          exact Prod.ext hp1.symm (by rw [← hp2len]; exact hp2.symm)
        · simp [toList_of_pow]
      rw [hbij, ← Finset.sum_mul, ← Nat.cast_sum, hockeyStick_choose m k]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 = (FreeMonoid.of x₀) ^ p.1.toList.length
      · by_cases hp2 : p.2 = (FreeMonoid.of x₀) ^ p.2.toList.length
        · exfalso
          apply hw
          have hmul : w = (FreeMonoid.of x₀) ^ (p.1.toList.length + p.2.toList.length) := by
            rw [← Finset.mem_mulAntidiagonal.mp hp, pow_add]
            exact congrArg₂ (· * ·) hp1 hp2
          have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
            simpa only [FreeMonoid.toList_mul, List.length_append] using
              congrArg (fun u : FreeMonoid X ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
          rwa [hlen] at hmul
        · simp [hp2]
      · simp [hp1]

/-- Exponential coefficient bound for `(resolvent a x₀) ^ α` for all `α : ℕ`. -/
theorem exp_bound_resolvent_pow (a : ℝ) (x₀ : X) (α : ℕ) (w : FreeMonoid X) :
    |TauCeti.WordSeries.coeff w ((resolvent a x₀) ^ α)| ≤
      (2 : ℝ) ^ α * (2 * |a|) ^ w.toList.length := by
  classical
  cases α with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    refine (exp_bound_one w).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ le_rfl (mul_nonneg zero_le_two (abs_nonneg a)) _
  | succ m =>
    rw [coeff_resolvent_pow]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have h1 : (Nat.choose (w.toList.length + m) m : ℝ) * |a| ^ w.toList.length ≤
          ((2 : ℝ) ^ m * (2 : ℝ) ^ w.toList.length) * |a| ^ w.toList.length :=
        mul_le_mul_of_nonneg_right (choose_add_le_two_pow_mul w.toList.length m)
          (pow_nonneg (abs_nonneg a) _)
      refine h1.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
        (pow_nonneg (mul_nonneg zero_le_two (abs_nonneg a)) _)
    · rw [abs_zero]
      exact mul_nonneg (pow_nonneg zero_le_two _)
        (pow_nonneg (mul_nonneg zero_le_two (abs_nonneg a)) _)

/-- Iterated integral of the pure single-letter power `(FreeMonoid.of x₀) ^ k` when
`deriv (ξ x₀) = 1`. -/
theorem wordIteratedIntegral_of_pow (x₀ : X) (ξ : X → ℝ → ℝ)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) :
    ∀ (k : ℕ) (t : ℝ),
      wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k) t = t ^ k / (k.factorial : ℝ)
  | 0, _ => by simp
  | k + 1, t => by
    rw [pow_succ', wordIteratedIntegral_of_mul]
    have hcongr : (∫ τ in (0 : ℝ)..t,
        deriv (ξ x₀) τ * wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k) τ) =
        ∫ τ in (0 : ℝ)..t, τ ^ k / (k.factorial : ℝ) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [hx₀ τ, one_mul, wordIteratedIntegral_of_pow x₀ ξ hx₀ k τ]
    rw [hcongr, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

private lemma choose_mul_choose_vandermonde (m k : ℕ) :
    (∑ j ∈ Finset.range (m + 1), Nat.choose m j * Nat.choose k j) = Nat.choose (k + m) m := by
  have hv := Nat.add_choose_eq m k m
  rw [add_comm m k] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Nat.choose m i * Nat.choose k j),
    ← Finset.sum_range_reflect (fun i ↦ Nat.choose m i * Nat.choose k (m - i)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  rw [hsub, Nat.choose_symm hjle, Nat.sub_sub_self hjle]

private lemma tsum_resolvent_pow_eq_laplaceBorelKernel (a : ℝ) (m : ℕ) (s : ℝ) :
    (∑' k : ℕ, (Nat.choose (k + m) m : ℝ) * a ^ k * (s ^ k / (k.factorial : ℝ))) =
      laplaceBorelKernel a (m + 1) s := by
  have hexp : Real.exp (a * s) = ∑' i : ℕ, (a * s) ^ i / (i.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hpoly : (∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * (a ^ j * s ^ j / (j.factorial : ℝ))) =
      ∑' j : ℕ, (Nat.choose m j : ℝ) * ((a * s) ^ j / (j.factorial : ℝ)) := by
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow]
    · intro j hj
      have hjgt : m < j := by simpa [Finset.mem_range] using hj
      simp [Nat.choose_eq_zero_of_lt hjgt]
  have hs1 : Summable (fun j : ℕ ↦ (Nat.choose m j : ℝ) * ((a * s) ^ j / (j.factorial : ℝ))) :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun j hj ↦ by
      have hjgt : m < j := by simpa [Finset.mem_range] using hj
      simp [Nat.choose_eq_zero_of_lt hjgt]
  have hs2 : Summable (fun i : ℕ ↦ (a * s) ^ i / (i.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (a * s)
  have hs12 : Summable (fun p : ℕ × ℕ ↦
      ((Nat.choose m p.1 : ℝ) * ((a * s) ^ p.1 / (p.1.factorial : ℝ))) *
        ((a * s) ^ p.2 / (p.2.factorial : ℝ))) := by
    refine Summable.of_norm_bounded (hs1.abs.mul_of_nonneg hs2.abs (fun _ ↦ abs_nonneg _)
      (fun _ ↦ abs_nonneg _)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
  rw [laplaceBorelKernel_def, Nat.add_sub_cancel, hpoly, hexp,
    hs1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs2 hs12]
  refine tsum_congr fun k ↦ ?_
  have hanti :
      (∑ ij ∈ Finset.antidiagonal k,
        ((Nat.choose m ij.1 : ℝ) * ((a * s) ^ ij.1 / (ij.1.factorial : ℝ))) *
          ((a * s) ^ ij.2 / (ij.2.factorial : ℝ))) =
      (∑ ij ∈ Finset.antidiagonal k, (Nat.choose m ij.1 * Nat.choose k ij.1 : ℝ)) *
        ((a * s) ^ k / (k.factorial : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [mul_assoc, div_factorial_mul_div_factorial (Finset.mem_antidiagonal.mp hij) (a * s) (a * s),
      mul_assoc (Nat.choose k ij.1 : ℝ), ← pow_add, Finset.mem_antidiagonal.mp hij]
    ring
  rw [hanti, mul_assoc, show a ^ k * (s ^ k / (k.factorial : ℝ)) =
      (a * s) ^ k / (k.factorial : ℝ) from by rw [mul_pow]; ring]
  congr 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i _ ↦ (Nat.choose m i * Nat.choose k i : ℝ))]
  have hsum_eq :
      (∑ j ∈ Finset.range (k + 1), (Nat.choose m j * Nat.choose k j : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j * Nat.choose k j : ℝ) := by
    rcases le_or_gt k m with hkm | hmk
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_
      have hjgt : k < j := by simp only [Finset.mem_range, not_lt] at hnot; exact hnot
      simp [Nat.choose_eq_zero_of_lt hjgt]
    · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_).symm
      have hjgt : m < j := by simp only [Finset.mem_range, not_lt] at hnot; exact hnot
      simp [Nat.choose_eq_zero_of_lt hjgt]
  rw [hsum_eq]
  exact_mod_cast (choose_mul_choose_vandermonde m k).symm

/-- Inverse Laplace-Borel functional evaluation of `(resolvent a x₀) ^ α` equals
`laplaceBorelKernel a α t` for all `1 ≤ α` and `t : ℝ` (Section 5, Eq. 47). -/
theorem fliessFunctional_resolvent_pow [Fintype X] (a : ℝ) (x₀ : X) {α : ℕ} (hα : 1 ≤ α)
    (ξ : X → ℝ → ℝ) (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (t : ℝ) :
    fliessFunctional ((resolvent a x₀) ^ α) ξ t = laplaceBorelKernel a α t := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  subst hm
  rw [fliessFunctional_def, ← tsum_resolvent_pow_eq_laplaceBorelKernel a m t]
  refine tsum_congr fun k ↦ ?_
  set w₀ : FreeMonoid X := (FreeMonoid.of x₀) ^ k
  have hw₀_len : w₀.toList.length = k := by simp [w₀, toList_of_pow]
  rw [Finset.sum_eq_single w₀]
  · rw [coeff_resolvent_pow, hw₀_len, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      wordIteratedIntegral_of_pow x₀ ξ hx₀ k t]
  · intro w hw hwne
    have hw_len : w.toList.length = k := TauCeti.WordSeries.mem_wordsOfLength.mp hw
    rw [coeff_resolvent_pow, hw_len, ite_eq_right_iff.mpr (fun h ↦ absurd h hwne), zero_mul]
  · intro hnot
    exact False.elim (hnot (TauCeti.WordSeries.mem_wordsOfLength.mpr hw₀_len))

/-- Reindexing a length-`n + 1` slice of a left-letter multiple `X xᵢ * g` down to length `n`. -/
theorem sum_wordsOfLength_succ_X_mul [Fintype X] (xᵢ : X) (g : TauCeti.WordSeries X ℝ)
    (φ : FreeMonoid X → ℝ) (n : ℕ) :
    (∑ u ∈ TauCeti.WordSeries.wordsOfLength (n + 1),
      TauCeti.WordSeries.coeff u (TauCeti.WordSeries.X xᵢ * g) * φ u) =
      ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
        TauCeti.WordSeries.coeff w g * φ (FreeMonoid.of xᵢ * w) := by
  classical
  have hmaps : ∀ w ∈ TauCeti.WordSeries.wordsOfLength (ι := X) n,
      FreeMonoid.of xᵢ * w ∈ TauCeti.WordSeries.wordsOfLength (n + 1) := by
    intro w hw; rw [TauCeti.WordSeries.mem_wordsOfLength] at hw ⊢; simp [hw]
  have hzero : ∀ u ∈ TauCeti.WordSeries.wordsOfLength (n + 1),
      u ∉ (TauCeti.WordSeries.wordsOfLength n).image (fun w ↦ FreeMonoid.of xᵢ * w) →
        TauCeti.WordSeries.coeff u (TauCeti.WordSeries.X xᵢ * g) * φ u = 0 := by
    intro u hu hnot
    have hulen : u.toList.length = n + 1 := TauCeti.WordSeries.mem_wordsOfLength.mp hu
    cases hl : u.toList with
    | nil => simp [hl] at hulen
    | cons y rest =>
      have hy : y ≠ xᵢ := by
        intro hyeq; subst hyeq; apply hnot
        refine Finset.mem_image.mpr ⟨FreeMonoid.ofList rest, ?_, ?_⟩
        · rw [TauCeti.WordSeries.mem_wordsOfLength]; simp [hl] at hulen; simp [hulen]
        · apply FreeMonoid.toListEquiv.injective
          change (FreeMonoid.of y * FreeMonoid.ofList rest).toList = u.toList
          simp [hl]
      rw [coeff_X_mul, hl]; simp [hy]
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hmaps) hzero,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel h)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_X_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
  simp

/-- Antidiagonal decomposition of a homogeneous length-`n` slice of a product `f₁ * f₂`. -/
theorem sum_wordsOfLength_mul [Fintype X] (f₁ f₂ : TauCeti.WordSeries X ℝ)
    (φ : FreeMonoid X → ℝ) (n : ℕ) :
    (∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
      TauCeti.WordSeries.coeff w (f₁ * f₂) * φ w) =
      ∑ kl ∈ Finset.antidiagonal n,
        ∑ p₁ ∈ TauCeti.WordSeries.wordsOfLength kl.1,
          ∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength kl.2,
            TauCeti.WordSeries.coeff p₁ f₁ * TauCeti.WordSeries.coeff p₂ f₂ * φ (p₁ * p₂) := by
  classical
  simp_rw [TauCeti.WordSeries.coeff_mul, Finset.sum_mul]
  rw [Finset.sum_sigma']
  have hrhs :
      (∑ kl ∈ Finset.antidiagonal n,
        ∑ p₁ ∈ TauCeti.WordSeries.wordsOfLength kl.1,
          ∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength kl.2,
            TauCeti.WordSeries.coeff p₁ f₁ * TauCeti.WordSeries.coeff p₂ f₂ * φ (p₁ * p₂)) =
      ∑ s ∈ (Finset.antidiagonal n).sigma
          (fun kl ↦ TauCeti.WordSeries.wordsOfLength kl.1 ×ˢ
            TauCeti.WordSeries.wordsOfLength kl.2),
        TauCeti.WordSeries.coeff s.2.1 f₁ * TauCeti.WordSeries.coeff s.2.2 f₂ *
          φ (s.2.1 * s.2.2) := by
    have hinner : ∀ kl ∈ Finset.antidiagonal n,
        (∑ p₁ ∈ TauCeti.WordSeries.wordsOfLength kl.1,
          ∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength kl.2,
            TauCeti.WordSeries.coeff p₁ f₁ * TauCeti.WordSeries.coeff p₂ f₂ * φ (p₁ * p₂)) =
        ∑ p ∈ TauCeti.WordSeries.wordsOfLength kl.1 ×ˢ TauCeti.WordSeries.wordsOfLength kl.2,
          TauCeti.WordSeries.coeff p.1 f₁ * TauCeti.WordSeries.coeff p.2 f₂ * φ (p.1 * p.2) :=
      fun kl _ ↦ (Finset.sum_product' _ _ _).symm
    rw [Finset.sum_congr rfl hinner]
    exact Finset.sum_sigma' (Finset.antidiagonal n)
      (fun kl ↦ TauCeti.WordSeries.wordsOfLength kl.1 ×ˢ TauCeti.WordSeries.wordsOfLength kl.2)
      (fun _ p ↦ TauCeti.WordSeries.coeff p.1 f₁ * TauCeti.WordSeries.coeff p.2 f₂ *
        φ (p.1 * p.2))
  rw [hrhs]
  refine Finset.sum_nbij'
    (fun s ↦ ⟨(s.2.1.toList.length, s.2.2.toList.length), s.2⟩)
    (fun s ↦ ⟨s.2.1 * s.2.2, s.2⟩)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [Finset.mem_sigma, TauCeti.WordSeries.mem_wordsOfLength, Finset.mem_mulAntidiagonal] at hs
    have hlen : s.2.1.toList.length + s.2.2.toList.length = n := by
      rw [← hs.1, ← hs.2, FreeMonoid.toList_mul, List.length_append]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hlen,
      Finset.mem_product.mpr ⟨TauCeti.WordSeries.mem_wordsOfLength.mpr rfl,
        TauCeti.WordSeries.mem_wordsOfLength.mpr rfl⟩⟩
  · rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      TauCeti.WordSeries.mem_wordsOfLength, TauCeti.WordSeries.mem_wordsOfLength] at hs
    have hlen : (s.2.1 * s.2.2).toList.length = n := by
      rw [FreeMonoid.toList_mul, List.length_append, hs.2.1, hs.2.2, hs.1]
    exact Finset.mem_sigma.mpr ⟨TauCeti.WordSeries.mem_wordsOfLength.mpr hlen,
      Finset.mem_mulAntidiagonal.mpr rfl⟩
  · rw [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hs
    exact Sigma.ext hs.2 (by simp)
  · rw [Finset.mem_sigma, Finset.mem_product, TauCeti.WordSeries.mem_wordsOfLength,
      TauCeti.WordSeries.mem_wordsOfLength] at hs
    exact Sigma.ext (Prod.ext hs.2.1 hs.2.2) (by simp)
  · rw [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hs
    rw [hs.2]

private lemma sum_antidiagonal_succ_of_zero_snd (G : ℕ × ℕ → ℝ) (d : ℕ)
    (h0 : ∀ k : ℕ, G (k, 0) = 0) :
    (∑ kl ∈ Finset.antidiagonal (d + 1), G kl) =
      ∑ kl ∈ Finset.antidiagonal d, G (kl.1, kl.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j + 1)),
    Finset.sum_range_succ, Nat.sub_self, h0, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show d + 1 - i = (d - i) + 1 by omega]

private lemma wordIteratedIntegral_of_pow_mul (x₀ : X) (ξ : X → ℝ → ℝ)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (v : FreeMonoid X) :
    ∀ (k : ℕ) (t : ℝ),
      wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k * v) t =
        iteratedIntOp k (wordIteratedIntegral ξ v) t
  | 0, _ => by simp
  | k + 1, t => by
    rw [pow_succ', mul_assoc, wordIteratedIntegral_of_mul, iteratedIntOp_succ]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [hx₀ τ, one_mul, wordIteratedIntegral_of_pow_mul x₀ ξ hx₀ v k τ]

private lemma iteratedIntOp_integral_shift (f : ℝ → ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedIntOp k (fun r ↦ ∫ τ in (0 : ℝ)..r, f τ) t = iteratedIntOp (k + 1) f t
  | 0, _ => rfl
  | k + 1, t => by
    rw [iteratedIntOp_succ, iteratedIntOp_succ]
    exact intervalIntegral.integral_congr fun r _ ↦ iteratedIntOp_integral_shift f k r

private lemma continuous_sum_finset_real {ι Y : Type*} [TopologicalSpace Y]
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_le_abs_of_mem_uIoc {t τ : ℝ} (hτ : τ ∈ Set.uIoc 0 t) :
    |τ| ≤ |t| ∧ |t - τ| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIoc_of_le ht] at hτ
    exact ⟨abs_le.mpr ⟨by linarith [hτ.1, abs_nonneg t], le_trans hτ.2 (le_abs_self t)⟩,
      abs_le.mpr ⟨by linarith [hτ.2, abs_nonneg t], by linarith [hτ.1, le_abs_self t]⟩⟩
  · rw [Set.uIoc_of_ge ht] at hτ
    exact ⟨abs_le.mpr ⟨by linarith [hτ.1, neg_abs_le t], by linarith [hτ.2, abs_nonneg t]⟩,
      abs_le.mpr ⟨by linarith [hτ.2, neg_abs_le t], by linarith [hτ.1, abs_nonneg t]⟩⟩

private lemma resolvent_pow_mul_X_slice_zero [Fintype X] (a : ℝ) (x₀ x₁ : X) (m : ℕ)
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (t : ℝ) :
    (∑ w ∈ TauCeti.WordSeries.wordsOfLength (ι := X) 0,
      TauCeti.WordSeries.coeff w ((resolvent a x₀) ^ (m + 1) * (TauCeti.WordSeries.X x₁ * g)) *
        wordIteratedIntegral ξ w t) = 0 := by
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw1 : w = 1 := FreeMonoid.toListEquiv.injective
    (List.length_eq_zero_iff.mp (TauCeti.WordSeries.mem_wordsOfLength.mp hw))
  subst hw1
  have hmul1 : TauCeti.WordSeries.coeff 1
      ((resolvent a x₀) ^ (m + 1) * (TauCeti.WordSeries.X x₁ * g)) = 0 := by
    rw [← TauCeti.WordSeries.constantCoeff_apply, map_mul, map_mul,
      TauCeti.WordSeries.constantCoeff_X, zero_mul, mul_zero]
  rw [hmul1, zero_mul]

private lemma wordIteratedIntegral_pow_x₀_mul_X_mul (x₀ x₁ : X) (ξ : X → ℝ → ℝ) (x : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (hx_cont : Continuous x)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = x τ)
    (u : FreeMonoid X) (k : ℕ) (t : ℝ) :
    wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k * (FreeMonoid.of x₁ * u)) t =
      ∫ τ in (0 : ℝ)..t, ((t -
        τ) ^ k / (k.factorial : ℝ)) * (x τ * wordIteratedIntegral ξ u τ) := by
  rw [wordIteratedIntegral_of_pow_mul x₀ ξ hx₀]
  have hfun : wordIteratedIntegral ξ (FreeMonoid.of x₁ * u) =
      fun s ↦ ∫ τ in (0 : ℝ)..s, x τ * wordIteratedIntegral ξ u τ := by
    ext s
    rw [wordIteratedIntegral_of_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hx₁ τ]
  rw [hfun, iteratedIntOp_integral_shift]
  exact iteratedIntOp_succ_eq_integral (fun τ ↦ x τ * wordIteratedIntegral ξ u τ)
    (hx_cont.mul (continuous_wordIteratedIntegral ξ hξ u)) k t

private lemma resolvent_pow_mul_X_slice_succ [Fintype X] (a : ℝ) (x₀ x₁ : X) (m : ℕ)
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (x : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a))) (hx_cont : Continuous x)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = x τ)
    (t : ℝ) (d : ℕ) :
    (∑ w ∈ TauCeti.WordSeries.wordsOfLength (d + 1),
      TauCeti.WordSeries.coeff w ((resolvent a x₀) ^ (m + 1) * (TauCeti.WordSeries.X x₁ * g)) *
        wordIteratedIntegral ξ w t) =
      ∫ τ in (0 : ℝ)..t, ∑ kl ∈ Finset.antidiagonal d,
        ((Nat.choose (kl.1 + m) m : ℝ) * a ^ kl.1 * ((t - τ) ^ kl.1 / (kl.1.factorial : ℝ))) *
          (x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength kl.2,
            TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ) := by
  classical
  let P : TauCeti.WordSeries X ℝ := (resolvent a x₀) ^ (m + 1)
  have hcont_kl : ∀ kl ∈ Finset.antidiagonal d, Continuous fun τ : ℝ ↦
      ((Nat.choose (kl.1 + m) m : ℝ) * a ^ kl.1 * ((t - τ) ^ kl.1 / (kl.1.factorial : ℝ))) *
        (x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength kl.2,
          TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ) := fun kl _ ↦
    (continuous_const.mul (((continuous_const.sub continuous_id).pow kl.1).div_const _)).mul
      (hx_cont.mul (continuous_sum_finset_real _ _ fun u _ ↦
        continuous_const.mul (continuous_wordIteratedIntegral ξ hξ u)))
  rw [sum_wordsOfLength_mul, sum_antidiagonal_succ_of_zero_snd _ d (fun k' ↦ by
    refine Finset.sum_eq_zero fun p₁ _ ↦ ?_
    have hw0 : TauCeti.WordSeries.wordsOfLength (ι := X) 0 = {(1 : FreeMonoid X)} := by
      ext p₂; simp only [TauCeti.WordSeries.mem_wordsOfLength, Finset.mem_singleton]
      exact ⟨fun h ↦ FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp h),
        fun h ↦ by subst h; simp⟩
    simp [hw0, coeff_X_mul])]
  rw [intervalIntegral_finset_sum_continuous (Finset.antidiagonal d) _ hcont_kl 0 t]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  set k := kl.1
  set l := kl.2
  have hp1_sum :
      (∑ p₁ ∈ TauCeti.WordSeries.wordsOfLength k,
        ∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength (l + 1),
          TauCeti.WordSeries.coeff p₁ P *
            TauCeti.WordSeries.coeff p₂ (TauCeti.WordSeries.X x₁ * g) *
            wordIteratedIntegral ξ (p₁ * p₂) t) =
      ((Nat.choose (k + m) m : ℝ) * a ^ k) *
        ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
          TauCeti.WordSeries.coeff u g *
            wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k * (FreeMonoid.of x₁ * u)) t := by
    have hrew : ∀ p₁ ∈ TauCeti.WordSeries.wordsOfLength (ι := X) k,
        (∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength (l + 1),
          TauCeti.WordSeries.coeff p₁ P *
            TauCeti.WordSeries.coeff p₂ (TauCeti.WordSeries.X x₁ * g) *
            wordIteratedIntegral ξ (p₁ * p₂) t) =
        TauCeti.WordSeries.coeff p₁ P *
          ∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength (l + 1),
            TauCeti.WordSeries.coeff p₂ (TauCeti.WordSeries.X x₁ * g) *
              wordIteratedIntegral ξ (p₁ * p₂) t := fun p₁ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ ↦ by ring
    have hP : ∀ p₁ ∈ TauCeti.WordSeries.wordsOfLength (ι := X) k,
        TauCeti.WordSeries.coeff p₁ P *
          ∑ p₂ ∈ TauCeti.WordSeries.wordsOfLength (l + 1),
            TauCeti.WordSeries.coeff p₂ (TauCeti.WordSeries.X x₁ * g) *
              wordIteratedIntegral ξ (p₁ * p₂) t =
        if p₁ = (FreeMonoid.of x₀) ^ k then
          ((Nat.choose (k + m) m : ℝ) * a ^ k) *
            ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
              TauCeti.WordSeries.coeff u g *
                wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k * (FreeMonoid.of x₁ * u)) t
        else 0 := by
      intro p₁ hp₁
      have hp₁_len : p₁.toList.length = k := TauCeti.WordSeries.mem_wordsOfLength.mp hp₁
      dsimp only [P]
      rw [coeff_resolvent_pow, hp₁_len]
      split_ifs with hpow
      · subst hpow; congr 1
        exact sum_wordsOfLength_succ_X_mul x₁ g
          (fun p₂ ↦ wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k * p₂) t) l
      · simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_congr rfl hP, Finset.sum_ite_eq']
    have hmem : (FreeMonoid.of x₀) ^ k ∈ TauCeti.WordSeries.wordsOfLength k := by
      rw [TauCeti.WordSeries.mem_wordsOfLength, toList_of_pow, List.length_replicate]
    simp [hmem]
  rw [hp1_sum]
  simp_rw [wordIteratedIntegral_pow_x₀_mul_X_mul x₀ x₁ ξ x hξ hx_cont hx₀ hx₁]
  have hrew2 :
      (fun τ ↦ ((Nat.choose (k + m) m : ℝ) * a ^ k * ((t - τ) ^ k / (k.factorial : ℝ))) *
        (x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
          TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ)) =
      fun τ ↦ ((Nat.choose (k + m) m : ℝ) * a ^ k) *
        ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
          TauCeti.WordSeries.coeff u g *
            (((t - τ) ^ k / (k.factorial : ℝ)) * (x τ * wordIteratedIntegral ξ u τ)) := by
    ext τ
    rw [Finset.mul_sum]
    calc ((Nat.choose (k + m) m : ℝ) * a ^ k * ((t - τ) ^ k / (k.factorial : ℝ))) *
          ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
            x τ * (TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ)
        = ((Nat.choose (k + m) m : ℝ) * a ^ k) *
            ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
              ((t - τ) ^ k / (k.factorial : ℝ)) *
                (x τ * (TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ)) := by
          rw [mul_assoc, Finset.mul_sum]
      _ = ((Nat.choose (k + m) m : ℝ) * a ^ k) *
            ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
              TauCeti.WordSeries.coeff u g *
                (((t - τ) ^ k / (k.factorial : ℝ)) * (x τ * wordIteratedIntegral ξ u τ)) := by
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hrew2, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_continuous
    (TauCeti.WordSeries.wordsOfLength l)
    (fun u τ ↦ TauCeti.WordSeries.coeff u g *
      (((t - τ) ^ k / (k.factorial : ℝ)) * (x τ * wordIteratedIntegral ξ u τ)))
    (fun u _ ↦ continuous_const.mul
      ((((continuous_const.sub continuous_id).pow k).div_const _).mul
        (hx_cont.mul (continuous_wordIteratedIntegral ξ hξ u)))) 0 t]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

private lemma resolvent_pow_mul_X_summable_norm [Fintype X] (a : ℝ) (m : ℕ)
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (x : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hx_le : ∀ τ : ℝ, |x τ| ≤ M) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (t : ℝ)
    (F : ℕ → ℝ → ℝ)
    (hF_def : F = fun d τ ↦ ∑ kl ∈ Finset.antidiagonal d,
      ((Nat.choose (kl.1 + m) m : ℝ) * a ^ kl.1 * ((t - τ) ^ kl.1 / (kl.1.factorial : ℝ))) *
        (x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength kl.2,
          TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ))
    (hF_cont : ∀ d : ℕ, Continuous (F d)) :
    Summable fun d : ℕ ↦ ∫ τ in Set.uIoc 0 t, ‖F d τ‖ := by
  subst hF_def
  set r : ℝ := (Fintype.card X : ℝ) * K * M * |t|
  let C₀ : ℝ := (2 : ℝ) ^ m * M * C
  let R₀ : ℝ := 2 * |a| * |t| + r
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun d ↦ ?_) (((Real.summable_pow_div_factorial R₀).mul_left C₀).mul_left
      (volume.real (Set.uIoc 0 t)))
  have hpt : ∀ τ ∈ Set.uIoc 0 t, ‖∑ kl ∈ Finset.antidiagonal d,
      ((Nat.choose (kl.1 + m) m : ℝ) * a ^ kl.1 * ((t - τ) ^ kl.1 / (kl.1.factorial : ℝ))) *
        (x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength kl.2,
          TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ)‖ ≤
      C₀ * (R₀ ^ d / (d.factorial : ℝ)) := by
    intro τ hτ
    obtain ⟨habs_τ, habs_sub⟩ := abs_le_abs_of_mem_uIoc hτ
    have hA_le : ∀ k : ℕ,
        |(Nat.choose (k + m) m : ℝ) * a ^ k * ((t - τ) ^ k / (k.factorial : ℝ))| ≤
          (2 : ℝ) ^ m * ((2 * |a| * |t|) ^ k / (k.factorial : ℝ)) := fun k ↦ by
      have hkf : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hchf : |(Nat.choose (k + m) m : ℝ)| = (Nat.choose (k + m) m : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul, abs_div, hchf, abs_pow, abs_pow, hkf]
      calc (Nat.choose (k + m) m : ℝ) * |a| ^ k * (|t - τ| ^ k / (k.factorial : ℝ))
          ≤ ((2 : ℝ) ^ m * (2 : ℝ) ^ k) * |a| ^ k * (|t| ^ k / (k.factorial : ℝ)) := by
            gcongr; exact choose_add_le_two_pow_mul k m
        _ = (2 : ℝ) ^ m * ((2 * |a| * |t|) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow, mul_pow]; ring
    have hB_le : ∀ l : ℕ,
        |x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
          TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ| ≤
          M * C * (r ^ l / (l.factorial : ℝ)) := fun l ↦ by
      rw [abs_mul]
      have hs := norm_slice_le_of_abs_le g ξ hξ hM0 hM hC0 hK0 hg habs_τ l
      rw [Real.norm_eq_abs] at hs
      calc |x τ| * |∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
              TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ|
          ≤ M * (C * (r ^ l / (l.factorial : ℝ))) := mul_le_mul (hx_le τ) hs (abs_nonneg _) hM0
        _ = M * C * (r ^ l / (l.factorial : ℝ)) := by ring
    calc ‖∑ kl ∈ Finset.antidiagonal d, _‖
        ≤ ∑ kl ∈ Finset.antidiagonal d, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ kl ∈ Finset.antidiagonal d,
            ((2 : ℝ) ^ m * ((2 * |a| * |t|) ^ kl.1 / (kl.1.factorial : ℝ))) *
              (M * C * (r ^ kl.2 / (kl.2.factorial : ℝ))) := by
          refine Finset.sum_le_sum fun kl _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hA_le kl.1) (hB_le kl.2) (abs_nonneg _) (by positivity)
      _ = C₀ * (∑ kl ∈ Finset.antidiagonal d,
            (Nat.choose d kl.1 : ℝ) * (2 * |a| * |t|) ^ kl.1 * r ^ kl.2) / (d.factorial : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          rw [show (2 : ℝ) ^ m * ((2 * |a| * |t|) ^ kl.1 / (kl.1.factorial : ℝ)) *
              (M * C * (r ^ kl.2 / (kl.2.factorial : ℝ))) =
              ((2 : ℝ) ^ m * M * C) *
                (((2 * |a| * |t|) ^ kl.1 / (kl.1.factorial : ℝ)) *
                  (r ^ kl.2 / (kl.2.factorial : ℝ))) by ring,
            div_factorial_mul_div_factorial (Finset.mem_antidiagonal.mp hkl)]
          dsimp only [C₀]; ring
      _ = C₀ * (R₀ ^ d / (d.factorial : ℝ)) := by
          have hbin : R₀ ^ d = ∑ kl ∈ Finset.antidiagonal d,
              (Nat.choose d kl.1 : ℝ) * (2 * |a| * |t|) ^ kl.1 * r ^ kl.2 := by
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j ↦ (Nat.choose d i : ℝ) * (2 * |a| * |t|) ^ i * r ^ j)]
            exact (add_pow (2 * |a| * |t|) r d).trans (Finset.sum_congr rfl fun i _ ↦ by ring)
          rw [← hbin]; ring
  have hmono := setIntegral_mono_on
    (((hF_cont d).norm.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul] at hmono
  exact hmono

/-- Laplace-Borel convolution bridge for `(resolvent a x₀) ^ α * X x₁ * g` (Section 5, Eq. 46). -/
theorem fliessFunctional_resolvent_pow_mul_X_mul [Fintype X]
    (a : ℝ) (x₀ x₁ : X) {α : ℕ} (hα : 1 ≤ α)
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (x : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = x τ) (t : ℝ) :
    fliessFunctional ((resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ * g) ξ t =
      ∫ τ in (0 : ℝ)..t, laplaceBorelKernel a α (t - τ) * x τ * fliessFunctional g ξ τ := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  subst hm
  have hx_cont : Continuous x := by
    have heq : x = deriv (ξ x₁) := (funext hx₁).symm
    rw [heq]; exact hξ x₁
  have hx_le : ∀ τ : ℝ, |x τ| ≤ M := fun τ ↦ by rw [← hx₁ τ]; exact hM x₁ τ
  set P : TauCeti.WordSeries X ℝ := (resolvent a x₀) ^ (m + 1)
  let A : ℕ → ℝ → ℝ := fun k τ ↦
    ((Nat.choose (k + m) m : ℝ) * a ^ k) * ((t - τ) ^ k / (k.factorial : ℝ))
  let B : ℕ → ℝ → ℝ := fun l τ ↦
    x τ * ∑ u ∈ TauCeti.WordSeries.wordsOfLength l,
      TauCeti.WordSeries.coeff u g * wordIteratedIntegral ξ u τ
  let F : ℕ → ℝ → ℝ := fun d τ ↦ ∑ kl ∈ Finset.antidiagonal d, A kl.1 τ * B kl.2 τ
  have hF_cont : ∀ d : ℕ, Continuous (F d) := fun d ↦
    continuous_sum_finset_real _ _ fun kl _ ↦
      (continuous_const.mul (((continuous_const.sub continuous_id).pow kl.1).div_const _)).mul
        (hx_cont.mul (continuous_sum_finset_real _ _ fun u _ ↦
          continuous_const.mul (continuous_wordIteratedIntegral ξ hξ u)))
  have hXP_exp : ∀ w : FreeMonoid X,
      |TauCeti.WordSeries.coeff w (P * (TauCeti.WordSeries.X x₁ * g))| ≤
        ((2 : ℝ) ^ (m + 1) * (1 * C)) *
          (2 * max (2 * |a|) (2 * max 1 K)) ^ w.toList.length := fun w ↦
    exp_bound_mul (pow_nonneg zero_le_two _) (mul_nonneg zero_le_two (abs_nonneg a))
      (mul_nonneg zero_le_one hC0) (mul_nonneg zero_le_two (le_max_of_le_left zero_le_one))
      (exp_bound_resolvent_pow a x₀ (m + 1))
      (exp_bound_mul zero_le_one zero_le_one hC0 hK0 (exp_bound_X x₁) hg) w
  have hs_XP := summable_fliessFunctional (P * (TauCeti.WordSeries.X x₁ * g)) ξ hξ hM0 hM
    (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg zero_le_one hC0))
    (mul_nonneg zero_le_two (le_max_of_le_left (mul_nonneg zero_le_two (abs_nonneg a))))
    hXP_exp t
  have hF_sum := resolvent_pow_mul_X_summable_norm a m g ξ x hξ hM0 hM hx_le hC0 hK0 hg t F rfl
    hF_cont
  have htsum_int : (∑' d : ℕ, ∫ τ in (0 : ℝ)..t, F d τ) = ∫ τ in (0 : ℝ)..t, ∑' d : ℕ, F d τ :=
    (intervalIntegral_tsum_of_summable_norm 0 t hF_cont hF_sum).symm
  have hpoint : ∀ τ : ℝ, (∑' d : ℕ, F d τ) =
      laplaceBorelKernel a (m + 1) (t - τ) * x τ * fliessFunctional g ξ τ := by
    intro τ
    have hsA : Summable (fun k : ℕ ↦ A k τ) := by
      have hAb : ∀ k : ℕ, ‖A k τ‖ ≤ (2 : ℝ) ^ m * ((2 * |a| * |t - τ|) ^ k / (k.factorial : ℝ)) :=
        fun k ↦ by
        dsimp only [A]
        have hkf : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        have hchf : |(Nat.choose (k + m) m : ℝ)| = (Nat.choose (k + m) m : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, hchf, abs_pow, abs_pow, hkf]
        calc (Nat.choose (k + m) m : ℝ) * |a| ^ k * (|t - τ| ^ k / (k.factorial : ℝ))
            ≤ ((2 : ℝ) ^ m * (2 : ℝ) ^ k) * |a| ^ k * (|t - τ| ^ k / (k.factorial : ℝ)) := by
              gcongr; exact choose_add_le_two_pow_mul k m
          _ = (2 : ℝ) ^ m * ((2 * |a| * |t - τ|) ^ k / (k.factorial : ℝ)) := by
              rw [mul_pow, mul_pow]; ring
      exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _) hAb
    have hsB : Summable (fun l : ℕ ↦ B l τ) := by
      simpa only [B] using (summable_fliessFunctional g ξ hξ hM0 hM hC0 hK0 hg τ).mul_left (x τ)
    have hsAB : Summable (fun p : ℕ × ℕ ↦ A p.1 τ * B p.2 τ) := by
      refine Summable.of_norm_bounded (hsA.abs.mul_of_nonneg hsB.abs (fun _ ↦ abs_nonneg _)
        (fun _ ↦ abs_nonneg _)) fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
    rw [← hsA.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsB hsAB]
    have hA_eq : (∑' k : ℕ, A k τ) = laplaceBorelKernel a (m + 1) (t - τ) := by
      simpa only [A, mul_assoc] using tsum_resolvent_pow_eq_laplaceBorelKernel a m (t - τ)
    have hB_eq : (∑' l : ℕ, B l τ) = x τ * fliessFunctional g ξ τ := by
      simp only [B, fliessFunctional_def, tsum_mul_left]
    rw [hA_eq, hB_eq, mul_assoc]
  rw [mul_assoc, fliessFunctional_def, hs_XP.tsum_eq_zero_add,
    resolvent_pow_mul_X_slice_zero a x₀ x₁ m g ξ t, zero_add,
    tsum_congr (resolvent_pow_mul_X_slice_succ a x₀ x₁ m g ξ x hξ hx_cont hx₀ hx₁ t), htsum_int]
  exact intervalIntegral.integral_congr fun τ _ ↦ hpoint τ

end ResolventPowersAndConvolution

end Papers.arxiv_2209_05169
