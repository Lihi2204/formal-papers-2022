module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.BuildingSequence
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Cesàro Window Asymptotics and Generalized Harmonic Sums

This module formalizes the Cesàro window estimates and generalized harmonic number asymptotics
used in Sections 4.1, 5.2, and 5.3 of Bhutani, Kalpathy, and Mahmoud, *Random multi-hooking
networks* (`arXiv:2205.01148v1`):

* uniform windowed Cesàro `IsLittleO` asymptotics over moving intervals `Finset.Ico (j n) n` and
  prefix intervals `Finset.range n` / `Finset.Icc 1 n`;
* shifted harmonic numbers `genHarmonic` ($H_n(x) = \sum_{i=1}^n \frac{1}{i + x}$) with
  logarithmic equivalence $H_n(x) \sim \ln n$ for $x \ge 0$;
* exact harmonic evaluations for constant and take-all building sequences, together with the
  four phase regimes for $H_{n+1} - H_{j(n)+1} + 1$.

## Main declarations

* `isLittleO_sum_Ico_sub_mul`, `isLittleO_sum_range_sub_mul`, `isLittleO_sum_Icc_pred_sub_mul`:
  windowed and prefix Cesàro `IsLittleO` asymptotics.
* `genHarmonic`, `isEquivalent_genHarmonic_log`: shifted harmonic numbers $H_n(x)$ and
  logarithmic asymptotic equivalence.
* `sum_Icc_const_div_hookingOrder`, `sum_Icc_takeAllSeq_div_hookingOrder`: exact sums for
  constant and take-all building sequences.
* `isEquivalent_harmonic_sub_const_add_one_log`, `isEquivalent_harmonic_sub_add_one_log_div`,
  `tendsto_harmonic_sub_add_one_of_isEquivalent_mul`,
  `tendsto_harmonic_sub_add_one_of_sub_isLittleO`: harmonic difference phase asymptotics.

## Source correspondence

* Section 4.1 (`\label{Theo:deg}` Cesàro step and Remark 4.3 harmonic phases):
  `isLittleO_sum_Ico_sub_mul`, `one_add_sum_Ico_one_div_add_two`,
  `isEquivalent_harmonic_sub_const_add_one_log`, `isEquivalent_harmonic_sub_add_one_log_div`,
  `tendsto_harmonic_sub_add_one_of_isEquivalent_mul`,
  `tendsto_harmonic_sub_add_one_of_sub_isLittleO`,
  `tendsto_one_add_sum_Ico_div_add_two_of_sub_isLittleO`.
* Section 5.2 (`\label{Cor:Dn}` Cesàro step) and Section 5.3 (Generalized harmonic numbers
  $H_n(x)$ and specific building sequences): `isLittleO_sum_Icc_pred_sub_mul`, `genHarmonic`,
  `genHarmonic_zero`, `genHarmonic_natCast`, `isEquivalent_genHarmonic_log`,
  `sum_Icc_const_div_hookingOrder`, `sum_Icc_takeAllSeq_div_hookingOrder`.

## Formalization Notes

* Section 4.1, Remark 4.3 (line 470): when $j(n) \sim \rho n$ with $0 < \rho < 1$,
  $H_{n+1} - H_{j(n)+1} + 1$ converges to $\ln(1 / \rho) + 1$ rather than $\ln(1 / \rho)$
  (`tendsto_harmonic_sub_add_one_of_isEquivalent_mul`, `log_one_div_add_one_ne_log_one_div`,
  and `not_isEquivalent_harmonic_sub_add_one_log_one_div`).
* Section 5.3 (lines 864--875): for a constant sequence $k_n = k$, the order at step $i$ is
  $\tau_i = (\tau_0 - 1) k i + \tau_0$ (`hookingOrder_const`), so
  $\sum_{i=1}^n k / \tau_i = \frac{1}{\tau_0 - 1} H_n\bigl(\frac{\tau_0}{(\tau_0 - 1) k}\bigr)$
  (`sum_Icc_const_div_hookingOrder`), which agrees with the displayed formula when $k = 1$ but
  differs by a factor of $k$ for $k \ge 2$ (`sum_Icc_const_div_hookingOrder_two_ne`).
-/

public section

open Filter Finset Asymptotics
open scoped Topology

namespace Papers.arxiv_2205_01148

/-! ### Windowed Cesàro asymptotics -/

/-- Uniform windowed Cesàro `IsLittleO` lemma: if `u : ℕ → ℝ` converges to `L` and `j n ≤ n`
eventually as `n → ∞`, then `(∑ i ∈ Finset.Ico (j n) n, u i) - L * (n - j n) = o(n - j n)`. -/
theorem isLittleO_sum_Ico_sub_mul {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Ico (j n) n, u i) - L * ((n : ℝ) - (j n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  set M : ℝ := ∑ i ∈ Finset.range N, |u i - L|
  obtain ⟨K, hK⟩ := exists_nat_gt (M / (ε / 2))
  have hM_le : M ≤ (ε / 2) * (K : ℝ) := by
    have hε2 : 0 < ε / 2 := half_pos hε
    linarith [(div_le_iff₀ hε2).mp hK.le]
  filter_upwards [hj, eventually_ge_atTop (N + K)] with n hjn hnNK
  have hsub_nonneg : 0 ≤ (n : ℝ) - (j n : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hjn)
  have hcard : ((Finset.Ico (j n) n).card : ℝ) = (n : ℝ) - (j n : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hjn]
  have hsum_eq :
      (∑ i ∈ Finset.Ico (j n) n, u i) - L * ((n : ℝ) - (j n : ℝ)) =
        ∑ i ∈ Finset.Ico (j n) n, (u i - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  rw [hsum_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsub_nonneg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  by_cases hNj : N ≤ j n
  · calc
      ∑ i ∈ Finset.Ico (j n) n, |u i - L|
          ≤ ∑ _i ∈ Finset.Ico (j n) n, ε := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiN : N ≤ i := hNj.trans (Finset.mem_Ico.mp hi).1
            have hdist : |u i - L| < ε / 2 := by simpa [Real.dist_eq] using hN i hiN
            linarith
      _ = ((Finset.Ico (j n) n).card : ℝ) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ε * ((n : ℝ) - (j n : ℝ)) := by
            rw [hcard, mul_comm]
  · push Not at hNj
    have hNn : N ≤ n := by omega
    rw [← Finset.sum_Ico_consecutive (f := fun i ↦ |u i - L|) hNj.le hNn]
    have hhead : ∑ i ∈ Finset.Ico (j n) N, |u i - L| ≤ (ε / 2) * ((n : ℝ) - (j n : ℝ)) := by
      have hsub_range : Finset.Ico (j n) N ⊆ Finset.range N := fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      have hle_M : ∑ i ∈ Finset.Ico (j n) N, |u i - L| ≤ M :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ abs_nonneg _
      have hK_le : (K : ℝ) ≤ (n : ℝ) - (j n : ℝ) := by
        have hKnat : K ≤ n - j n := by omega
        rw [← Nat.cast_sub hjn]
        exact_mod_cast hKnat
      exact hle_M.trans (hM_le.trans (mul_le_mul_of_nonneg_left hK_le (half_pos hε).le))
    have htail : ∑ i ∈ Finset.Ico N n, |u i - L| ≤ (ε / 2) * ((n : ℝ) - (j n : ℝ)) := by
      calc
        ∑ i ∈ Finset.Ico N n, |u i - L|
            ≤ ∑ _i ∈ Finset.Ico N n, (ε / 2) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              exact (by simpa [Real.dist_eq] using hN i (Finset.mem_Ico.mp hi).1 : |u i - L| < _).le
        _ = ((Finset.Ico N n).card : ℝ) * (ε / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) - (j n : ℝ)) * (ε / 2) := by
              rw [Nat.card_Ico, Nat.cast_sub hNn]
              have hjN : (j n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNj.le
              exact mul_le_mul_of_nonneg_right (by linarith) (half_pos hε).le
        _ = (ε / 2) * ((n : ℝ) - (j n : ℝ)) := mul_comm _ _
    linarith

/-- Fixed-lower-endpoint Cesàro `IsLittleO` specialization over `Finset.Ico j n`. -/
theorem isLittleO_sum_Ico_const_sub_mul {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (j : ℕ) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Ico j n, u i) - L * ((n : ℝ) - (j : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) - (j : ℝ)) :=
  isLittleO_sum_Ico_sub_mul hu (eventually_ge_atTop j)

/-- Prefix-sum Cesàro `IsLittleO` specialization over `Finset.range n`. -/
theorem isLittleO_sum_range_sub_mul {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.range n, u i) - L * (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  simpa using isLittleO_sum_Ico_const_sub_mul hu 0

/-- Shifted `1`-based Cesàro `IsLittleO` specialization for `∑ i ∈ Finset.Icc 1 n, u (i - 1)`. -/
theorem isLittleO_sum_Icc_pred_sub_mul {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, u (i - 1)) - L * (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  simpa only [sum_Icc_pred_eq_sum_range] using isLittleO_sum_range_sub_mul hu

/-- `1`-based Cesàro `IsLittleO` specialization for `∑ i ∈ Finset.Icc 1 n, u i`. -/
theorem isLittleO_sum_Icc_sub_mul {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, u i) - L * (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hu1 : Tendsto (fun i ↦ u (i + 1)) atTop (𝓝 L) := hu.comp (tendsto_add_atTop_nat 1)
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, u i = ∑ i ∈ Finset.range n, u (i + 1) := by
    intro n
    rw [← sum_Icc_pred_eq_sum_range (fun i ↦ u (i + 1)) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
  simpa only [hsum] using isLittleO_sum_range_sub_mul hu1

/-- Windowed Cesàro expansion for `∑ i ∈ Finset.Ico (j n) n, k i / τ_i` under a building sequence.
-/
theorem IsBuildingSequence.isLittleO_sum_Ico_seq_div_hookingOrder
    {τ₀ : ℕ} {k : ℕ → ℕ} {a b : ℝ} (h : IsBuildingSequence τ₀ k a b)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Ico (j n) n, (k i : ℝ) / (hookingOrder τ₀ k i : ℝ)) -
        (a / ((1 - a) * ((τ₀ : ℝ) - 1) + a * b)) * ((n : ℝ) - (j n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) :=
  isLittleO_sum_Ico_sub_mul h.tendsto_seq_div_hookingOrder hj

/-- `1`-based Cesàro expansion for `∑ i ∈ Finset.Icc 1 n, k (i - 1) / τ_i` under a building
sequence. -/
theorem IsBuildingSequence.isLittleO_sum_Icc_seq_div_hookingOrder
    {τ₀ : ℕ} {k : ℕ → ℕ} {a b : ℝ} (h : IsBuildingSequence τ₀ k a b) :
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) / (hookingOrder τ₀ k i : ℝ)) -
        (a / (((τ₀ : ℝ) - 1) + a * b)) * (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have hsum : ∀ n : ℕ,
      ∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) / (hookingOrder τ₀ k i : ℝ) =
        ∑ i ∈ Finset.range n, (k i : ℝ) / (hookingOrder τ₀ k (i + 1) : ℝ) := by
    intro n
    rw [← sum_Icc_pred_eq_sum_range (fun i ↦ (k i : ℝ) / (hookingOrder τ₀ k (i + 1) : ℝ)) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
  simpa only [hsum] using isLittleO_sum_range_sub_mul h.tendsto_seq_div_hookingOrder_succ

/-! ### Generalized harmonic numbers and harmonic difference asymptotics -/

/-- The shifted harmonic number $H_n(x) = \sum_{i=1}^n \frac{1}{i + x}$. -/
noncomputable def genHarmonic (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, 1 / ((i : ℝ) + x)

/-- Unfolded sum formula for `genHarmonic`. -/
theorem genHarmonic_def (n : ℕ) (x : ℝ) :
    genHarmonic n x = ∑ i ∈ Finset.Icc 1 n, 1 / ((i : ℝ) + x) := by
  rfl

/-- At `n = 0`, the shifted harmonic sum `genHarmonic 0 x` vanishes. -/
@[simp, grind =]
theorem genHarmonic_zero_left (x : ℝ) : genHarmonic 0 x = 0 := by
  simp [genHarmonic]

/-- Stepwise recurrence for `genHarmonic` at `n + 1`. -/
@[simp, grind =]
theorem genHarmonic_succ (n : ℕ) (x : ℝ) :
    genHarmonic (n + 1) x = genHarmonic n x + 1 / (((n + 1 : ℕ) : ℝ) + x) := by
  rw [genHarmonic, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), genHarmonic]

/-- Representation of `genHarmonic` as a `0`-indexed sum over `Finset.range n`. -/
theorem genHarmonic_eq_sum_range (n : ℕ) (x : ℝ) :
    genHarmonic n x = ∑ i ∈ Finset.range n, 1 / (((i + 1 : ℕ) : ℝ) + x) := by
  rw [← sum_Icc_pred_eq_sum_range (fun i ↦ 1 / (((i + 1 : ℕ) : ℝ) + x)) n, genHarmonic]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]

/-- At shift `x = 0`, `genHarmonic n 0` coincides with `(harmonic n : ℝ)`. -/
@[simp, grind =]
theorem genHarmonic_zero (n : ℕ) : genHarmonic n 0 = (harmonic n : ℝ) := by
  rw [genHarmonic, harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [one_div]

/-- At natural-number shifts `x = (m : ℝ)`, `genHarmonic n m` telescopes to
`harmonic (n + m) - harmonic m`. -/
theorem genHarmonic_natCast (n m : ℕ) :
    genHarmonic n (m : ℝ) = (harmonic (n + m) : ℝ) - (harmonic m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genHarmonic_succ, ih, Nat.succ_add, harmonic_succ]
    push_cast
    ring

/-- Antitonicity of `genHarmonic n x` in `x` on `(-1, ∞)`. -/
theorem genHarmonic_anti_right (n : ℕ) {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y) :
    genHarmonic n y ≤ genHarmonic n x := by
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma isLittleO_one_log_nat :
    (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [isLittleO_one_left_iff]
  exact tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Asymptotic equivalence `(harmonic n : ℝ) ~[atTop] Real.log (n : ℝ)`. -/
theorem isEquivalent_harmonic_log :
    (fun n : ℕ ↦ (harmonic n : ℝ)) ~[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [IsEquivalent]
  exact (Real.tendsto_harmonic_sub_log.isBigO_one ℝ).trans_isLittleO isLittleO_one_log_nat

/-- For any nonnegative real shift `0 ≤ x`, `genHarmonic n x` is asymptotically equivalent to
`Real.log (n : ℝ)` as `n → ∞`. -/
theorem isEquivalent_genHarmonic_log {x : ℝ} (hx : 0 ≤ x) :
    (fun n : ℕ ↦ genHarmonic n x) ~[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [IsEquivalent]
  refine IsBigO.trans_isLittleO (g := fun _ : ℕ ↦ (1 : ℝ)) ?_ isLittleO_one_log_nat
  set m : ℕ := ⌈x⌉₊
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
  have hlow_lim :
      Tendsto
        (fun n : ℕ ↦ ((harmonic (n + m) : ℝ) - Real.log ((n + m : ℕ) : ℝ)) - (harmonic m : ℝ))
        atTop (𝓝 (Real.eulerMascheroniConstant - (harmonic m : ℝ))) :=
    (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat m)).sub_const _
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlow_lim 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp Real.tendsto_harmonic_sub_log 1 zero_lt_one
  set M : ℝ := max (|Real.eulerMascheroniConstant - (harmonic m : ℝ)| + 1)
    (|Real.eulerMascheroniConstant| + 1)
  rw [isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N₁, eventually_ge_atTop N₂]
    with n hn1 hnN₁ hnN₂
  have hupper : genHarmonic n x - Real.log (n : ℝ) ≤ (harmonic n : ℝ) - Real.log (n : ℝ) := by
    have h0 : genHarmonic n x ≤ genHarmonic n 0 := genHarmonic_anti_right n (by linarith) hx
    rw [genHarmonic_zero] at h0
    linarith
  have hlower :
      ((harmonic (n + m) : ℝ) - Real.log ((n + m : ℕ) : ℝ)) - (harmonic m : ℝ) ≤
        genHarmonic n x - Real.log (n : ℝ) := by
    have hm : genHarmonic n (m : ℝ) ≤ genHarmonic n x :=
      genHarmonic_anti_right n (by linarith) hxm
    rw [genHarmonic_natCast] at hm
    have hlog : Real.log (n : ℝ) ≤ Real.log ((n + m : ℕ) : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast hn1) ?_
      exact_mod_cast Nat.le_add_right n m
    linarith
  have hd₁ := hN₁ n hnN₁
  have hd₂ := hN₂ n hnN₂
  rw [Real.dist_eq, abs_lt] at hd₁ hd₂
  have hm₁ : |Real.eulerMascheroniConstant - (harmonic m : ℝ)| + 1 ≤ M := le_max_left _ _
  have hm₂ : |Real.eulerMascheroniConstant| + 1 ≤ M := le_max_right _ _
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_one, mul_one]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.eulerMascheroniConstant - (harmonic m : ℝ))]
  · linarith [le_abs_self Real.eulerMascheroniConstant]

/-- Exact generalized-harmonic representation of `∑ i ∈ Finset.Icc 1 n, k / τ_i` for a constant
sequence `fun _ ↦ k` (`2 ≤ τ₀`, `1 ≤ k`). -/
theorem sum_Icc_const_div_hookingOrder {τ₀ k : ℕ} (hτ₀ : 2 ≤ τ₀) (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (k : ℝ) / (hookingOrder τ₀ (fun _ ↦ k) i : ℝ) =
      (1 / ((τ₀ : ℝ) - 1)) * genHarmonic n ((τ₀ : ℝ) / (((τ₀ : ℝ) - 1) * (k : ℝ))) := by
  rw [genHarmonic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hτ1 : (0 : ℝ) < (τ₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
  have hden1 : (0 : ℝ) < ((τ₀ : ℝ) - 1) * (k : ℝ) := mul_pos hτ1 hk0
  have hden2 : (0 : ℝ) < (i : ℝ) + (τ₀ : ℝ) / (((τ₀ : ℝ) - 1) * (k : ℝ)) :=
    add_pos_of_pos_of_nonneg hi0 (by positivity)
  have hcast :
      (hookingOrder τ₀ (fun _ ↦ k) i : ℝ) =
        ((τ₀ : ℝ) - 1) * (k : ℝ) * (i : ℝ) + (τ₀ : ℝ) := by
    rw [hookingOrder_const]
    push_cast [Nat.cast_sub (Nat.one_le_of_lt hτ₀)]
    ring
  rw [hcast]
  have hord : ((τ₀ : ℝ) - 1) * (k : ℝ) * (i : ℝ) + (τ₀ : ℝ) ≠ 0 := by positivity
  field_simp [hτ1.ne', hk0.ne', hden1.ne', hden2.ne', hord]

/-- Counterexample showing that for `k > 1` (here `τ₀ = 2, k = 2, n = 1`),
`∑_{i=1}^n k / τ_i` equals `1 / 2` rather than `(k / (τ₀ - 1)) * H_n(τ₀ / (τ₀ - 1)) = 2 / 3`. -/
theorem sum_Icc_const_div_hookingOrder_two_ne :
    ∑ i ∈ Finset.Icc 1 1, (2 : ℝ) / (hookingOrder 2 (fun _ ↦ 2) i : ℝ) ≠
      ((2 : ℝ) / ((2 : ℝ) - 1)) * genHarmonic 1 ((2 : ℝ) / ((2 : ℝ) - 1)) := by
  simp [genHarmonic]
  norm_num

/-- Exact evaluation `∑ i ∈ Finset.Icc 1 n, takeAllSeq τ₀ (i - 1) / τ_i = n / τ₀` for `1 ≤ τ₀`. -/
theorem sum_Icc_takeAllSeq_div_hookingOrder {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
        (takeAllSeq τ₀ (i - 1) : ℝ) / (hookingOrder τ₀ (takeAllSeq τ₀) i : ℝ) =
      (n : ℝ) / (τ₀ : ℝ) := by
  have hτ0 : (τ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (takeAllSeq τ₀ (i - 1) : ℝ) / (hookingOrder τ₀ (takeAllSeq τ₀) i : ℝ) = 1 / (τ₀ : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hookingOrder_takeAllSeq, takeAllSeq_def, Nat.sub_add_cancel hi1, Nat.cast_pow, Nat.cast_pow,
      pow_succ]
    have hpow_ne : (τ₀ : ℝ) ^ i ≠ 0 := pow_ne_zero _ hτ0
    field_simp [hτ0, hpow_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Exact harmonic representation of `1 + ∑ i ∈ Finset.Ico j n, 1 / (i + 2)` when `j ≤ n`
(arising as the expected node degree in a recursive tree grown from $K_2$). -/
theorem one_add_sum_Ico_one_div_add_two {j n : ℕ} (hjn : j ≤ n) :
    1 + ∑ i ∈ Finset.Ico j n, (1 : ℝ) / ((i : ℝ) + 2) =
      (harmonic (n + 1) : ℝ) - (harmonic (j + 1) : ℝ) + 1 := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    rw [Finset.sum_Ico_succ_top hjn, ← add_assoc, ih, harmonic_succ (n + 1)]
    push_cast
    ring

private noncomputable def harmonicSuccDiscrepancy (m : ℕ) : ℝ :=
  (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant

private lemma tendsto_harmonicSuccDiscrepancy :
    Tendsto harmonicSuccDiscrepancy atTop (𝓝 0) := by
  have h := (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub_const
    Real.eulerMascheroniConstant
  rw [sub_self] at h
  exact h

private lemma harmonic_succ_sub_harmonic_succ_add_one (n k : ℕ) :
    (harmonic (n + 1) : ℝ) - (harmonic (k + 1) : ℝ) + 1 =
      Real.log (((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1 +
        (harmonicSuccDiscrepancy n - harmonicSuccDiscrepancy k) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div hn.ne' hk.ne']
  simp only [harmonicSuccDiscrepancy]
  ring

private lemma tendsto_one_add_one_div_of_atTop {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / u n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / u n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).add h0
  rwa [add_zero] at h1

/-- Harmonic difference phase (i): for fixed `j : ℕ`,
`harmonic (n + 1) - harmonic (j + 1) + 1 ~[atTop] Real.log n`. -/
theorem isEquivalent_harmonic_sub_const_add_one_log (j : ℕ) :
    (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (j + 1) : ℝ) + 1) ~[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [IsEquivalent]
  refine IsBigO.trans_isLittleO (g := fun _ : ℕ ↦ (1 : ℝ)) ?_ isLittleO_one_log_nat
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          ((harmonic (n + 1) : ℝ) - (harmonic (j + 1) : ℝ) + 1) - Real.log (n : ℝ))
        atTop (𝓝 (Real.eulerMascheroniConstant + 1 - (harmonic (j + 1) : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 + (1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have hinv := tendsto_one_add_one_div_of_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using hinv.log one_ne_zero
    have hsum := (h1.add h2).add_const (1 - (harmonic (j + 1) : ℝ))
    have htarget :
        Real.eulerMascheroniConstant + 0 + (1 - (harmonic (j + 1) : ℝ)) =
          Real.eulerMascheroniConstant + 1 - (harmonic (j + 1) : ℝ) := by ring
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log (1 + (1 : ℝ) / (n : ℝ)) =
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [← Real.log_div hn1.ne' hn0.ne']
      congr 1
      push_cast
      field_simp
    linarith
  exact hlim.isBigO_one ℝ

/-- Harmonic difference phase (ii): if `j n → ∞` and `j n = o(n)`, then
`harmonic (n + 1) - harmonic (j n + 1) + 1 ~[atTop] Real.log (n / j n)`. -/
theorem isEquivalent_harmonic_sub_add_one_log_div {j : ℕ → ℕ}
    (hj_top : Tendsto j atTop atTop)
    (hj_little : (fun n : ℕ ↦ (j n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (j n + 1) : ℝ) + 1) ~[atTop]
      (fun n : ℕ ↦ Real.log ((n : ℝ) / (j n : ℝ))) := by
  have hj_div_zero : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hj_little.tendsto_div_nhds_zero
  have hj_pos_ev : ∀ᶠ n in atTop, 1 ≤ j n := hj_top.eventually_ge_atTop 1
  have hdiv_nhdsGT : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj_div_zero, ?_⟩
    filter_upwards [hj_pos_ev, eventually_ge_atTop 1] with n hjn hn
    exact Set.mem_Ioi.mpr (div_pos (by exact_mod_cast hjn) (by exact_mod_cast hn))
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / (j n : ℝ))) atTop atTop := by
    have hinv : Tendsto (fun n : ℕ ↦ ((j n : ℝ) / (n : ℝ))⁻¹) atTop atTop :=
      hdiv_nhdsGT.inv_tendsto_nhdsGT_zero
    have heq : (fun n : ℕ ↦ ((j n : ℝ) / (n : ℝ))⁻¹) = fun n : ℕ ↦ (n : ℝ) / (j n : ℝ) := by
      ext n
      exact inv_div (j n : ℝ) (n : ℝ)
    rw [heq] at hinv
    exact Real.tendsto_log_atTop.comp hinv
  have hone_little :
      (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log ((n : ℝ) / (j n : ℝ))) :=
    (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp hlog_top)
  rw [IsEquivalent]
  refine IsBigO.trans_isLittleO (g := fun _ : ℕ ↦ (1 : ℝ)) ?_ hone_little
  have hdiff_lim :
      Tendsto
        (fun n : ℕ ↦
          ((harmonic (n + 1) : ℝ) - (harmonic (j n + 1) : ℝ) + 1) -
            Real.log ((n : ℝ) / (j n : ℝ)))
        atTop (𝓝 1) := by
    have h1 := tendsto_one_add_one_div_of_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := tendsto_one_add_one_div_of_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hj_top)
    have hlog_corr :
        Tendsto
          (fun n : ℕ ↦ Real.log ((1 + (1 : ℝ) / (n : ℝ)) / (1 + (1 : ℝ) / (j n : ℝ))))
          atTop (𝓝 0) := by
      simpa using (h1.div h2 one_ne_zero).log (by norm_num)
    have herr :
        Tendsto (fun n : ℕ ↦ harmonicSuccDiscrepancy n - harmonicSuccDiscrepancy (j n))
          atTop (𝓝 0) := by
      simpa using tendsto_harmonicSuccDiscrepancy.sub
        (tendsto_harmonicSuccDiscrepancy.comp hj_top)
    have hcomb := (hlog_corr.add_const 1).add herr
    have hlim1 : (0 : ℝ) + 1 + 0 = 1 := by ring
    rw [hlim1] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hj_pos_ev, eventually_ge_atTop 1] with n hjn hn
    rw [harmonic_succ_sub_harmonic_succ_add_one]
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hj0 : (0 : ℝ) < (j n : ℝ) := by exact_mod_cast hjn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hj1 : (0 : ℝ) < ((j n + 1 : ℕ) : ℝ) := by positivity
    have hfrac :
        (((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)) / ((n : ℝ) / (j n : ℝ)) =
          (1 + (1 : ℝ) / (n : ℝ)) / (1 + (1 : ℝ) / (j n : ℝ)) := by
      push_cast
      field_simp
    have hlog_sub :
        Real.log (((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)) - Real.log ((n : ℝ) / (j n : ℝ)) =
          Real.log ((1 + (1 : ℝ) / (n : ℝ)) / (1 + (1 : ℝ) / (j n : ℝ))) := by
      rw [← Real.log_div (div_pos hn1 hj1).ne' (div_pos hn0 hj0).ne', hfrac]
    linarith
  exact hdiff_lim.isBigO_one ℝ

/-- Harmonic difference phase (iii): if `j n ~[atTop] ρ * n` with `0 < ρ`, then
`harmonic (n + 1) - harmonic (j n + 1) + 1` converges to `Real.log (1 / ρ) + 1`. -/
theorem tendsto_harmonic_sub_add_one_of_isEquivalent_mul {j : ℕ → ℕ} {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hj : (fun n : ℕ ↦ (j n : ℝ)) ~[atTop] (fun n : ℕ ↦ ρ * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (j n + 1) : ℝ) + 1)
      atTop (𝓝 (Real.log (1 / ρ) + 1)) := by
  have hρn_top : Tendsto (fun n : ℕ ↦ ρ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ_pos
  have hj_real_top : Tendsto (fun n : ℕ ↦ (j n : ℝ)) atTop atTop :=
    hj.symm.tendsto_atTop hρn_top
  have hj_top : Tendsto j atTop atTop :=
    tendsto_atTop.mpr fun m ↦ by
      filter_upwards [hj_real_top.eventually_ge_atTop (m : ℝ)] with n hn
      exact Nat.cast_le.mp hn
  have hρn_ne : ∀ᶠ n : ℕ in atTop, ρ * (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hρ_pos.ne' (Nat.cast_ne_zero.mpr (by omega))
  have hj_div : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) := by
    have h1 := ((isEquivalent_iff_tendsto_one hρn_ne).mp hj).const_mul ρ
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hρ0 : ρ ≠ 0 := hρ_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply]
    field_simp
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 / ρ)) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_n
    have hden :
        Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 ρ) := by
      simpa using hj_div.add hinv_n
    refine (hnum.div hden hρ_pos.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj1 : ((j n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    push_cast
    field_simp
  have hlog :
      Tendsto (fun n : ℕ ↦ Real.log (((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (Real.log (1 / ρ))) :=
    hratio.log (one_div_pos.mpr hρ_pos).ne'
  have herr :
      Tendsto (fun n : ℕ ↦ harmonicSuccDiscrepancy n - harmonicSuccDiscrepancy (j n))
        atTop (𝓝 0) := by
    simpa using tendsto_harmonicSuccDiscrepancy.sub (tendsto_harmonicSuccDiscrepancy.comp hj_top)
  have htotal :
      Tendsto
        (fun n : ℕ ↦
          Real.log (((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)) + 1 +
            (harmonicSuccDiscrepancy n - harmonicSuccDiscrepancy (j n)))
        atTop (𝓝 (Real.log (1 / ρ) + 1)) := by
    simpa using (hlog.add_const 1).add herr
  exact htotal.congr fun n ↦ (harmonic_succ_sub_harmonic_succ_add_one n (j n)).symm

/-- Non-equality `Real.log (1 / ρ) + 1 ≠ Real.log (1 / ρ)` distinguishing the true limit in
proportional-age regime `j n ~ ρ n` from `Real.log (1 / ρ)`. -/
theorem log_one_div_add_one_ne_log_one_div (ρ : ℝ) :
    Real.log (1 / ρ) + 1 ≠ Real.log (1 / ρ) := by
  linarith

/-- When `j n ~[atTop] ρ * n` with `0 < ρ < 1`, `harmonic (n + 1) - harmonic (j n + 1) + 1` is NOT
asymptotically equivalent to the constant `Real.log (1 / ρ)`. -/
theorem not_isEquivalent_harmonic_sub_add_one_log_one_div {j : ℕ → ℕ} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hj : (fun n : ℕ ↦ (j n : ℝ)) ~[atTop] (fun n : ℕ ↦ ρ * (n : ℝ))) :
    ¬ ((fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (j n + 1) : ℝ) + 1) ~[atTop]
        (fun _ : ℕ ↦ Real.log (1 / ρ))) := by
  have h1ρ : 1 < 1 / ρ := (one_lt_div hρ_pos).mpr hρ_lt
  have hlog_ne : Real.log (1 / ρ) ≠ 0 := (Real.log_pos h1ρ).ne'
  change ¬ ((fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (j n + 1) : ℝ) + 1) ~[atTop]
    Function.const ℕ (Real.log (1 / ρ)))
  rw [isEquivalent_const_iff_tendsto hlog_ne]
  intro hbad
  have htrue := tendsto_harmonic_sub_add_one_of_isEquivalent_mul hρ_pos hj
  exact log_one_div_add_one_ne_log_one_div ρ (tendsto_nhds_unique htrue hbad)

/-- Harmonic difference phase (iv): if `(n : ℝ) - (j n : ℝ) = o(n)`, then
`harmonic (n + 1) - harmonic (j n + 1) + 1` converges to `1` as `n → ∞`. -/
theorem tendsto_harmonic_sub_add_one_of_sub_isLittleO {j : ℕ → ℕ}
    (ho : (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (j n + 1) : ℝ) + 1) atTop (𝓝 1) := by
  have hsub_div : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (j n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  have hj_div : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hsub_div
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  have hj_top : Tendsto j atTop atTop := by
    rw [tendsto_atTop]
    intro m
    have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < (j n : ℝ) / (n : ℝ) :=
      hj_div.eventually_const_lt (by norm_num)
    filter_upwards [hev, eventually_ge_atTop (max 1 (2 * m))] with n hn hnm
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_of_max_le_left hnm
    have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hnm
    have hj_gt : (1 / 2 : ℝ) * (n : ℝ) < (j n : ℝ) := (lt_div_iff₀ hn1).mp hn
    have hm_real : (m : ℝ) ≤ (j n : ℝ) := by linarith
    exact Nat.cast_le.mp hm_real
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_n
    have hden :
        Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using hj_div.add hinv_n
    have hquot := hnum.div hden one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj1 : ((j n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    push_cast
    field_simp
  have hlog :
      Tendsto (fun n : ℕ ↦ Real.log (((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using hratio.log one_ne_zero
  have herr :
      Tendsto (fun n : ℕ ↦ harmonicSuccDiscrepancy n - harmonicSuccDiscrepancy (j n))
        atTop (𝓝 0) := by
    simpa using tendsto_harmonicSuccDiscrepancy.sub (tendsto_harmonicSuccDiscrepancy.comp hj_top)
  have htotal :
      Tendsto
        (fun n : ℕ ↦
          Real.log (((n + 1 : ℕ) : ℝ) / ((j n + 1 : ℕ) : ℝ)) + 1 +
            (harmonicSuccDiscrepancy n - harmonicSuccDiscrepancy (j n)))
        atTop (𝓝 1) := by
    simpa using (hlog.add_const 1).add herr
  exact htotal.congr fun n ↦ (harmonic_succ_sub_harmonic_succ_add_one n (j n)).symm

/-- Harmonic difference phase (iv) for the recursive-tree degree sum
`1 + ∑ i ∈ Finset.Ico (j n) n, 1 / (i + 2)` when `j n ≤ n` eventually and `n - j n = o(n)`. -/
theorem tendsto_one_add_sum_Ico_div_add_two_of_sub_isLittleO {j : ℕ → ℕ}
    (hj : ∀ᶠ n in atTop, j n ≤ n)
    (ho : (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ 1 + ∑ i ∈ Finset.Ico (j n) n, (1 : ℝ) / ((i : ℝ) + 2)) atTop (𝓝 1) := by
  refine (tendsto_harmonic_sub_add_one_of_sub_isLittleO ho).congr' ?_
  filter_upwards [hj] with n hjn
  exact (one_add_sum_Ico_one_div_add_two hjn).symm

end Papers.arxiv_2205_01148
