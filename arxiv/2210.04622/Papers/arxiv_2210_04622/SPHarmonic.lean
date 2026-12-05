module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2210_04622.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# The SP Harmonic Series and Its Asymptotic Growth

This module formalizes Section 4 and the $X = 100$ benchmark of Section 5 of
`main.tex` (arXiv:2210.04622) under standard Lean axioms:

- `spHarmonicSum`: the partial sum $\mathrm{SPHarmonic}(x) = \sum_{sp \le x} \frac{1}{sp}$
  of reciprocals of Square-Prime (SP) numbers up to $x$, proved equal to
  $\sum_{i=0}^{SP_\le(x)-1} \frac{1}{sp_i}$.
- **Section 4, Theorem 2.1** (`tendsto_sum_inv_spNth_atTop`, `not_summable_inv_spNth`):
  divergence of the SP harmonic series $\sum_{i=1}^\infty 1/sp_i$ by comparison with
  $\frac{1}{4}\sum_p 1/p$.
- **Exact double sum** (`spHarmonicSum_eq_sum_mertensSecondSum`):
  $\mathrm{SPHarmonic}(x) = \sum_{2 \le a \le \sqrt{x/2}} \frac{1}{a^2} M_2(x/a^2)$.
- **Sharpened asymptotic & Section 4, Eq. (2)**
  (`spHarmonicSum_sub_asymptotic_isBigO_inv_log`, `spHarmonicSum_sub_asymptotic_isBigO_paper`):
  $\mathrm{SPHarmonic}(x) = (\pi^2/6 - 1)(\log\log x + M) + O(1/\log x)$, implying the paper's
  error terms $O(\log((\log x)^\beta)/\log x) + O(\log\log x/(\log x)^\beta)$ for every
  $\beta \in \mathbb{N}$.
- **Section 4, Theorem 2.2** (`spHarmonicSum_isBigO_log_log`,
  `tendsto_spHarmonicSum_div_log_log`): $\mathrm{SPHarmonic}(x) = O(\log\log x)$ and
  $\mathrm{SPHarmonic}(x) / \log\log x \to \pi^2/6 - 1$.
- **Section 5 benchmark** (`spHarmonicSum_100_bounds`): $0.6375 < \mathrm{SPHarmonic}(100) <
  0.6376$.

## Main declarations

- `spHarmonicSum`, `spHarmonicSum_eq_sum_spNth`
- `one_fourth_sum_primesLE_le_spHarmonicSum`, `tendsto_sum_inv_spNth_atTop`,
  `not_summable_inv_spNth`
- `spHarmonicSum_eq_sum_mertensSecondSum`
- `spHarmonicSum_sub_asymptotic_isBigO_inv_log`, `spHarmonicSum_sub_asymptotic_isBigO_paper`
- `spHarmonicSum_isBigO_log_log`, `tendsto_spHarmonicSum_div_log_log`
- `spHarmonicSum_100_bounds`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 4 (`Theorem 2.1`,
  `Theorem 2.2`, Eq. `(1)`–`(2)`) and Section 5 (`X = 100` row of comparison table).

## Formalization Notes

Informal proof-body slips in Section 4 (omitting the $1/a^2$ factor in the first double-sum
display of Theorem 2.2, writing `$4p^2$` for `$4p$` in Theorem 2.1, and omitting explicit error
terms in Eq. `(1)`) do not affect the theorem statements.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace Papers.arxiv_2210_04622

/-! ### 1. Definition and Basic Properties of `spHarmonicSum` -/

/-- The partial sum `SPHarmonic(x) = ∑_{sp ≤ x} 1 / sp` of reciprocals of SP numbers up to `x`. -/
noncomputable def spHarmonicSum (x : ℝ) : ℝ :=
  ∑ s ∈ spLEFinset ⌊x⌋₊, (1 : ℝ) / (s : ℝ)

lemma spHarmonicSum_def (x : ℝ) :
    spHarmonicSum x = ∑ s ∈ spLEFinset ⌊x⌋₊, (1 : ℝ) / (s : ℝ) :=
  rfl

theorem spHarmonicSum_eq_of_lt_eight {x : ℝ} (hx : x < 8) : spHarmonicSum x = 0 := by
  rw [spHarmonicSum_def]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [mem_spLEFinset] at hs
  exfalso
  have hs8 : (8 : ℝ) ≤ s := by exact_mod_cast hs.2.eight_le
  rcases le_or_gt 0 x with hx0 | hx0
  · have hsx : (s : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hs.1
    linarith
  · rw [Nat.floor_of_nonpos hx0.le] at hs
    have := hs.2.eight_le
    omega

theorem spHarmonicSum_nonneg (x : ℝ) : 0 ≤ spHarmonicSum x := by
  rw [spHarmonicSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem spHarmonicSum_mono : Monotone spHarmonicSum := fun _ _ hxy ↦ by
  rw [spHarmonicSum_def, spHarmonicSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (spLEFinset_mono (Nat.floor_mono hxy)) fun _ _ _ ↦ by positivity

/-- Equivalence between `spHarmonicSum x` and the indexed sum `∑ i < SP_≤(x), 1 / sp_i`. -/
theorem spHarmonicSum_eq_sum_spNth (x : ℝ) :
    spHarmonicSum x = ∑ i ∈ Finset.range (spCountLE x), (1 : ℝ) / (spNth i : ℝ) := by
  rw [spHarmonicSum_def, spCountLE_def]
  conv_lhs => rw [spLEFinset_eq_image_spNth]
  rw [Finset.sum_image fun i _ j _ hij ↦ spNth_injective hij]

/-! ### 2. Divergence of the SP Harmonic Series (Section 4, Theorem 2.1) -/

/-- Lower comparison with one-fourth of the prime harmonic sum:
`(1 / 4) * ∑_{p ≤ n} 1 / p ≤ spHarmonicSum (4 * n)`. -/
theorem one_fourth_sum_primesLE_le_spHarmonicSum (n : ℕ) :
    (1 / 4 : ℝ) * (∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹) ≤ spHarmonicSum ((4 * n : ℕ) : ℝ) := by
  rw [spHarmonicSum_def, Nat.floor_natCast]
  let S : Finset ℕ := (Nat.primesLE n).image (fun p : ℕ ↦ 4 * p)
  have hsub : S ⊆ spLEFinset (4 * n) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨p, hp, rfl⟩
    rw [Nat.mem_primesLE] at hp
    rw [mem_spLEFinset]
    exact ⟨Nat.mul_le_mul_left 4 hp.1, four_mul_prime_isSquarePrime hp.2⟩
  have hsum : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ ∑ s ∈ spLEFinset (4 * n), (1 : ℝ) / (s : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hinj : Function.Injective (fun p : ℕ ↦ 4 * p) :=
    fun a b h ↦ mul_left_cancel₀ (by decide) h
  rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)] at hsum
  refine le_trans ?_ hsum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ le_of_eq ?_
  push_cast
  ring

/-- The partial sums of the SP harmonic series diverge to `∞`. -/
theorem tendsto_sum_inv_spNth_atTop :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (1 : ℝ) / (spNth i : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hdiv := Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop ∅
  rw [tendsto_atTop_atTop] at hdiv
  obtain ⟨N, hN⟩ := hdiv (4 * B)
  have hB : B ≤ spHarmonicSum ((4 * N : ℕ) : ℝ) := by
    have h1 : (4 : ℝ) * B ≤ ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
      simpa using hN N le_rfl
    linarith [one_fourth_sum_primesLE_le_spHarmonicSum N]
  refine ⟨spCountLE ((4 * N : ℕ) : ℝ), fun k hk ↦ ?_⟩
  have hmono : ∑ i ∈ Finset.range (spCountLE ((4 * N : ℕ) : ℝ)), (1 : ℝ) / (spNth i : ℝ) ≤
      ∑ i ∈ Finset.range k, (1 : ℝ) / (spNth i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ by positivity
  rw [← spHarmonicSum_eq_sum_spNth] at hmono
  exact hB.trans hmono

/-- The SP Harmonic series is not summable. -/
theorem not_summable_inv_spNth : ¬ Summable (fun i : ℕ ↦ (1 : ℝ) / (spNth i : ℝ)) := by
  intro hs
  exact not_tendsto_atTop_of_tendsto_nhds hs.hasSum.tendsto_sum_nat tendsto_sum_inv_spNth_atTop

/-! ### 3. Double-Sum Identity and Tail Lemmas -/

/-- Exact double-sum representation of `spHarmonicSum x`:
`spHarmonicSum x = ∑ a ∈ Icc 2 ⌊√(x / 2)⌋₊, (1 / a ^ 2) * mertensSecondSum (x / a ^ 2)`. -/
theorem spHarmonicSum_eq_sum_mertensSecondSum (x : ℝ) :
    spHarmonicSum x =
      ∑ a ∈ Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊,
        (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [spHarmonicSum_eq_of_lt_eight (by linarith)]
    have hsq : Real.sqrt (x / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp [hsq]
  · rw [spHarmonicSum_def, spLEFinset_eq_biUnion]
    have hsqrt_eq : Nat.sqrt (⌊x⌋₊ / 2) = ⌊Real.sqrt (x / 2)⌋₊ := by
      have hdiv : ⌊x⌋₊ / 2 = ⌊x / 2⌋₊ := by
        simpa using (Nat.floor_div_natCast x 2).symm
      rw [hdiv]
      refine Nat.eq_iff_le_and_ge.mpr ⟨?_, ?_⟩
      · rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) (by positivity)]
        exact (by exact_mod_cast Nat.sqrt_le' ⌊x / 2⌋₊ :
          ((Nat.sqrt ⌊x / 2⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊x / 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      · rw [Nat.le_sqrt]
        have h1 : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ≤ Real.sqrt (x / 2) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have h2 : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ^ 2 ≤ x / 2 := by
          calc (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ^ 2
              ≤ (Real.sqrt (x / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
            _ = x / 2 := Real.sq_sqrt (by linarith)
        exact Nat.le_floor (by simpa [sq] using h2)
    rw [Finset.sum_biUnion]
    · rw [hsqrt_eq]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_pos : 0 < a := by rw [Finset.mem_Icc] at ha; omega
      have hdiv : ⌊x⌋₊ / a ^ 2 = ⌊x / (a : ℝ) ^ 2⌋₊ := by
        have h := Nat.floor_div_natCast x (a ^ 2)
        push_cast at h
        exact h.symm
      rw [Finset.sum_image (fun p _ q _ h ↦ mul_right_cancel₀ (pow_ne_zero 2 ha_pos.ne') h),
        EulerProduct.mertensSecondSum_eq, ← hdiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      push_cast
      ring
    · intro a₁ ha₁ a₂ ha₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      rw [Finset.mem_image] at hm₁ hm₂
      rcases hm₁ with ⟨p₁, hp₁, rfl⟩
      rcases hm₂ with ⟨p₂, hp₂, heq⟩
      rw [Nat.mem_primesLE] at hp₁ hp₂
      rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
      have huniq := IsSquarePrime.eq_of_prime_mul_sq hp₂.2 hp₁.2 (by omega) (by omega) heq
      exact hne huniq.2.symm

private lemma tsum_one_div_sq_from_two :
    (∑' a : ℕ, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = Real.pi ^ 2 / 6 - 1 := by
  have hs := hasSum_zeta_two.summable
  have hs_if : Summable (fun a : ℕ ↦ if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) :=
    hs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at hsplit
  have h01 : ∑ a ∈ Finset.range 2, (1 : ℝ) / (a : ℝ) ^ 2 = 1 := by
    simp [Finset.sum_range_succ]
  have hsplit_if := hs_if.sum_add_tsum_nat_add 2
  have h01_if : (∑ a ∈ Finset.range 2, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = 0 := by
    simp [Finset.sum_range_succ]
  have htail_eq :
      (∑' k : ℕ, if 2 ≤ k + 2 then (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 else 0) =
        ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 :=
    tsum_congr fun k ↦ by simp
  rw [h01_if, zero_add, htail_eq] at hsplit_if
  linarith

private lemma sum_Icc_tail_one_div_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ a ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (a : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMN : N < M + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hle : M + 1 ≤ N := by omega
    have hstep : ∀ a ∈ Finset.Icc (M + 1) N,
        (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha2 : 2 ≤ a := by omega
      have ha0 : (0 : ℝ) < (a : ℝ) := by positivity
      have ha1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < a - 1)
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      rw [hcast] at ha1
      rw [hcast, div_sub_div _ _ ha1.ne' ha0.ne', one_mul, mul_one, sub_sub_cancel]
      exact one_div_le_one_div_of_le (mul_pos ha1 ha0) (by nlinarith)
    calc ∑ a ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (a : ℝ) ^ 2
        ≤ ∑ a ∈ Finset.Icc (M + 1) N, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = ∑ k ∈ Finset.range (N - M),
            (1 / ((M + k : ℕ) : ℝ) - 1 / ((M + (k + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun a _ ↦ a - (M + 1)) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨M + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro a ha; rw [Finset.mem_Icc] at ha
            congr 2 <;> [congr 1; congr 1] <;> omega
      _ = 1 / (M : ℝ) - 1 / ((M + (N - M) : ℕ) : ℝ) := by
          simpa using Finset.sum_range_sub' (fun k ↦ 1 / ((M + k : ℕ) : ℝ)) (N - M)
      _ ≤ 1 / (M : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((M + (N - M) : ℕ) : ℝ) := by positivity
          linarith

private lemma sum_Icc_one_div_sq_sub_le (M : ℕ) (hM : 1 ≤ M) :
    |(∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2) - (Real.pi ^ 2 / 6 - 1)| ≤ 1 / (M : ℝ) := by
  have hs : Summable (fun a : ℕ ↦ if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) :=
    hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hle_tsum : ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [← tsum_one_div_sq_from_two]
    have hsum_eq : ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 =
        ∑ a ∈ Finset.Icc 2 M, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0 :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
    rw [hsum_eq]
    exact hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
  have hdiff : (Real.pi ^ 2 / 6 - 1) - ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 ≤
      1 / (M : ℝ) := by
    rw [← tsum_one_div_sq_from_two]
    have hge : ∀ K : ℕ, M + 1 ≤ K →
        (∑ a ∈ Finset.range (K + 1), if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) -
          (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
      intro K hK
      have hsplit :
          Finset.range (K + 1) = Finset.range 2 ∪ Finset.Icc 2 M ∪ Finset.Icc (M + 1) K := by
        ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      have hd1 : Disjoint (Finset.range 2) (Finset.Icc 2 M) :=
        Finset.disjoint_left.mpr fun a h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
      have hd2 : Disjoint (Finset.range 2 ∪ Finset.Icc 2 M) (Finset.Icc (M + 1) K) :=
        Finset.disjoint_left.mpr fun a h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
      have hz : (∑ a ∈ Finset.range 2, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          rw [Finset.mem_range] at ha; simp [show ¬ 2 ≤ a by omega]
      have hmid : (∑ a ∈ Finset.Icc 2 M, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
          ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
      have htail : (∑ a ∈ Finset.Icc (M + 1) K, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
          ∑ a ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (a : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
      rw [hz, zero_add, hmid, htail]
      linarith [sum_Icc_tail_one_div_sq_le (M := M) (N := K) hM]
    have ht := hs.hasSum.tendsto_sum_nat
    have ht' := (ht.sub_const (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2)).comp
      (tendsto_add_atTop_nat 1)
    refine le_of_tendsto ht' ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with K hK
    simpa [Function.comp_apply] using hge K hK
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tsum)]
  exact hdiff

private lemma summable_log_div_sq :
    Summable (fun a : ℕ ↦ Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
  have hs := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine hs.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_)
  · by_cases ha : a = 0
    · simp [ha]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (by positivity)
  · by_cases ha : a = 0
    · simp [ha]
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
      have hlog : Real.log (a : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
        have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha_pos)
        rw [Real.log_sqrt ha_pos.le] at hsq
        linarith
      have hrpow : Real.sqrt (a : ℝ) * (a : ℝ) ^ (3 / 2 : ℝ) = (a : ℝ) ^ (2 : ℕ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha_pos]
        norm_num
      calc Real.log (a : ℝ) / (a : ℝ) ^ (2 : ℕ)
          ≤ (2 * Real.sqrt (a : ℝ)) / (a : ℝ) ^ (2 : ℕ) := by
            gcongr
        _ = 2 * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hrpow]
            have hne1 : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
            have hne2 : (a : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
            field_simp

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have h1u : 0 < 1 - u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [inv_eq_one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]
    nlinarith
  linarith

/-! ### 4. Asymptotic Growth of `spHarmonicSum` (Section 4, Eq. (2) & Theorem 2.2) -/

/-- **Sharpened SP Harmonic asymptotic**:
`spHarmonicSum x = (π^2 / 6 - 1) * (log (log x) + B) + O(1 / log x)`,
where `B = EulerProduct.meisselMertensConstant` is the Meissel–Mertens constant. -/
theorem spHarmonicSum_sub_asymptotic_isBigO_inv_log :
    (fun x : ℝ ↦
      spHarmonicSum x -
        (Real.pi ^ 2 / 6 - 1) * (Real.log (Real.log x) + EulerProduct.meisselMertensConstant))
      =O[atTop] fun x : ℝ ↦ 1 / Real.log x := by
  set L : ℝ := Real.pi ^ 2 / 6 - 1
  set B : ℝ := EulerProduct.meisselMertensConstant
  set Klog : ℝ := ∑' a : ℕ, Real.log (a : ℝ) / (a : ℝ) ^ 2
  have hL_pos : 0 < L := by
    have := Real.pi_gt_three
    dsimp only [L]
    nlinarith
  have hKlog_nn : 0 ≤ Klog := tsum_nonneg fun a ↦ by
    by_cases ha : a = 0
    · simp [ha]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (by positivity)
  have hlog_decay :
      Tendsto (fun x : ℝ ↦ (Real.log (Real.log x) + |B| + 15) * Real.log x / x ^ (1 / 4 : ℝ))
        atTop (𝓝 0) := by
    have hl : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (1 / 8 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hl2 : (fun x : ℝ ↦ Real.log (Real.log x)) =o[atTop] fun x : ℝ ↦ x ^ (1 / 8 : ℝ) :=
      (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).trans hl
    have hconst : (fun _ : ℝ ↦ |B| + 15) =o[atTop] fun x : ℝ ↦ x ^ (1 / 8 : ℝ) :=
      isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8))))
    have hsum : (fun x : ℝ ↦ Real.log (Real.log x) + (|B| + 15)) =o[atTop]
        fun x : ℝ ↦ x ^ (1 / 8 : ℝ) := hl2.add hconst
    have hmul : (fun x : ℝ ↦ (Real.log (Real.log x) + |B| + 15) * Real.log x) =o[atTop]
        fun x : ℝ ↦ x ^ (1 / 4 : ℝ) := by
      refine (hsum.mul hl).congr' ?_ ?_
      · filter_upwards with x; ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_add hx]; norm_num
    exact hmul.tendsto_div_nhds_zero
  have hev_decay : ∀ᶠ x : ℝ in atTop,
      (Real.log (Real.log x) + |B| + 15) * Real.log x / x ^ (1 / 4 : ℝ) ≤ 1 := by
    filter_upwards [(tendsto_order.1 hlog_decay).2 1 zero_lt_one] with x hx
    exact hx.le
  refine IsBigO.of_bound (30 * L + 4 * Klog + 4) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16), hev_decay] with x hx hdec
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hlogx_ge : 16 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp 16]
  have hx4 : 4 ≤ x := by linarith [Real.add_one_le_exp 16]
  have hq_ge2 : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h1 : (4 : ℝ) ≤ Real.log x := by linarith
    have h2 : Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_le_exp 1]
  have hq_pos : 0 < x ^ (1 / 4 : ℝ) := by positivity
  set M : ℕ := ⌊x ^ (1 / 4 : ℝ)⌋₊
  set N : ℕ := ⌊Real.sqrt (x / 2)⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hq_ge2
  have hM1 : 1 ≤ M := by omega
  have hM_ge_half : (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (1 / 4 : ℝ))
    linarith
  have hM_inv : 1 / (M : ℝ) ≤ 2 / x ^ (1 / 4 : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < M)) hq_pos]
    nlinarith
  have hMN : M ≤ N := by
    refine Nat.floor_mono ?_
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    rw [hsq]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hsplit_sum : spHarmonicSum x =
      (∑ a ∈ Finset.Icc 2 M,
        (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2)) +
      (∑ a ∈ Finset.Icc (M + 1) N,
        (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2)) := by
    rw [spHarmonicSum_eq_sum_mertensSecondSum]
    have hIcc : Finset.Icc 2 N = Finset.Icc 2 M ∪ Finset.Icc (M + 1) N := by
      ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) N) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj]
  have hA : |(∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 - L) * (Real.log (Real.log x) + B)| ≤
      2 * (Real.log (Real.log x) + |B| + 15) / x ^ (1 / 4 : ℝ) := by
    rw [abs_mul]
    have h1 := (sum_Icc_one_div_sq_sub_le M hM1).trans hM_inv
    have h2 : |Real.log (Real.log x) + B| ≤ Real.log (Real.log x) + |B| + 15 := by
      have := abs_add_le (Real.log (Real.log x)) B
      rw [abs_of_pos hloglogx_pos] at this
      linarith
    calc |∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 - L| * |Real.log (Real.log x) + B|
        ≤ (2 / x ^ (1 / 4 : ℝ)) * (Real.log (Real.log x) + |B| + 15) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * (Real.log (Real.log x) + |B| + 15) / x ^ (1 / 4 : ℝ) := by ring
  have hB : |∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
      (EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) -
        Real.log (Real.log (x / (a : ℝ) ^ 2)) - B)| ≤ 30 * L / Real.log x := by
    have hle_sum : ∀ a ∈ Finset.Icc 2 M,
        |(1 : ℝ) / (a : ℝ) ^ 2 * (EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) -
          Real.log (Real.log (x / (a : ℝ) ^ 2)) - B)| ≤
          (30 / Real.log x) * ((1 : ℝ) / (a : ℝ) ^ 2) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_le : (a : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        (Nat.cast_le.mpr ha.2).trans (Nat.floor_le (by positivity))
      have ha_sq_le : (a : ℝ) ^ 2 ≤ Real.sqrt x := by
        calc (a : ℝ) ^ 2 ≤ (x ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 2
          _ = Real.sqrt x := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
              congr 1; norm_num
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hxa_ge_sqrt : Real.sqrt x ≤ x / (a : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]
        calc Real.sqrt x * (a : ℝ) ^ 2 ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_left ha_sq_le (Real.sqrt_nonneg _)
          _ = x := Real.mul_self_sqrt hx_pos.le
      have hlog_xa_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (a : ℝ) ^ 2) := by
        have h1 : Real.log (Real.sqrt x) ≤ Real.log (x / (a : ℝ) ^ 2) :=
          Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hxa_ge_sqrt
        rwa [Real.log_sqrt hx_pos.le, ← one_div_mul_eq_div] at h1
      have hlog_xa_pos : 0 < Real.log (x / (a : ℝ) ^ 2) := by linarith
      have hxa_ge2 : 2 ≤ x / (a : ℝ) ^ 2 := by
        have h1 : Real.exp 8 ≤ x / (a : ℝ) ^ 2 := by
          rw [← Real.log_le_log_iff (Real.exp_pos 8) (div_pos hx_pos (sq_pos_of_pos ha_pos)),
            Real.log_exp]
          linarith
        linarith [Real.add_one_le_exp 8]
      have hmert :=
        EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hxa_ge2
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ) ^ 2)]
      calc (1 : ℝ) / (a : ℝ) ^ 2 * |EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) -
              Real.log (Real.log (x / (a : ℝ) ^ 2)) - B|
          ≤ (1 : ℝ) / (a : ℝ) ^ 2 * (15 / Real.log (x / (a : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hmert (by positivity)
        _ ≤ (1 : ℝ) / (a : ℝ) ^ 2 * (30 / Real.log x) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hlog_xa_pos hlogx_pos]
            linarith
        _ = (30 / Real.log x) * ((1 : ℝ) / (a : ℝ) ^ 2) := by ring
    have hL_bd : ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ L := by
      have hs : Summable (fun a : ℕ ↦ if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) :=
        hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      rw [show L = ∑' a : ℕ, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0 from
        tsum_one_div_sq_from_two.symm]
      calc ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2
          = ∑ a ∈ Finset.Icc 2 M, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0 :=
            Finset.sum_congr rfl fun a ha ↦ by
              rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
        _ ≤ _ := hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
    calc |∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 * _|
        ≤ ∑ a ∈ Finset.Icc 2 M, |(1 : ℝ) / (a : ℝ) ^ 2 * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 2 M, (30 / Real.log x) * ((1 : ℝ) / (a : ℝ) ^ 2) :=
          Finset.sum_le_sum hle_sum
      _ = (30 / Real.log x) * ∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (30 / Real.log x) * L := mul_le_mul_of_nonneg_left hL_bd (by positivity)
      _ = 30 * L / Real.log x := by ring
  have hC : |∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
      (Real.log (Real.log (x / (a : ℝ) ^ 2)) - Real.log (Real.log x))| ≤
      4 * Klog / Real.log x := by
    have hle_sum : ∀ a ∈ Finset.Icc 2 M,
        |(1 : ℝ) / (a : ℝ) ^ 2 *
            (Real.log (Real.log (x / (a : ℝ) ^ 2)) - Real.log (Real.log x))| ≤
          (4 / Real.log x) * (Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_le : (a : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        (Nat.cast_le.mpr ha.2).trans (Nat.floor_le (by positivity))
      have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha1
      have h2loga : 2 * Real.log (a : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
        have h1 : Real.log (a : ℝ) ≤ (1 / 4 : ℝ) * Real.log x := by
          calc Real.log (a : ℝ) ≤ Real.log (x ^ (1 / 4 : ℝ)) := Real.log_le_log ha_pos ha_le
            _ = (1 / 4 : ℝ) * Real.log x := Real.log_rpow hx_pos _
        linarith
      set u : ℝ := 2 * Real.log (a : ℝ) / Real.log x
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 2 := (div_le_iff₀ hlogx_pos).mpr (by linarith)
      have h1u_pos : 0 < 1 - u := by linarith
      have hlog_xa : Real.log (x / (a : ℝ) ^ 2) = Real.log x * (1 - u) := by
        rw [Real.log_div hx_pos.ne' (sq_pos_of_pos ha_pos).ne', Real.log_pow]
        dsimp only [u]; push_cast; field_simp [hlogx_pos.ne']
      have hdiff_eq : Real.log (Real.log (x / (a : ℝ) ^ 2)) - Real.log (Real.log x) =
          Real.log (1 - u) := by
        rw [hlog_xa, Real.log_mul hlogx_pos.ne' h1u_pos.ne']
        ring
      have hneg : |Real.log (1 - u)| ≤ 2 * u := by
        have hnonpos : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u_pos.le (by linarith)
        rw [abs_of_nonpos hnonpos]
        exact neg_log_one_sub_le_two_mul hu0 hu1
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ) ^ 2)]
      calc (1 : ℝ) / (a : ℝ) ^ 2 * |Real.log (1 - u)|
          ≤ (1 : ℝ) / (a : ℝ) ^ 2 * (2 * u) := mul_le_mul_of_nonneg_left hneg (by positivity)
        _ = (4 / Real.log x) * (Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
            dsimp only [u]; ring
    have hK_bd : ∑ a ∈ Finset.Icc 2 M, Real.log (a : ℝ) / (a : ℝ) ^ 2 ≤ Klog :=
      summable_log_div_sq.sum_le_tsum _ fun a _ ↦ by
        by_cases ha : a = 0
        · simp [ha]
        · exact div_nonneg
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (by positivity)
    calc |∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 * _|
        ≤ ∑ a ∈ Finset.Icc 2 M, |(1 : ℝ) / (a : ℝ) ^ 2 * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 2 M, (4 / Real.log x) * (Real.log (a : ℝ) / (a : ℝ) ^ 2) :=
          Finset.sum_le_sum hle_sum
      _ = (4 / Real.log x) * ∑ a ∈ Finset.Icc 2 M, Real.log (a : ℝ) / (a : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / Real.log x) * Klog := mul_le_mul_of_nonneg_left hK_bd (by positivity)
      _ = 4 * Klog / Real.log x := by ring
  have hD : |∑ a ∈ Finset.Icc (M + 1) N,
      (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2)| ≤
      2 * (Real.log (Real.log x) + |B| + 15) / x ^ (1 / 4 : ℝ) := by
    have hmert_x : EulerProduct.mertensSecondSum x ≤ Real.log (Real.log x) + |B| + 15 := by
      have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2
      have h1 := (abs_le.mp hm).2
      have h2 : 15 / Real.log x ≤ 15 := div_le_self (by norm_num) (by linarith)
      linarith [le_abs_self B]
    have hnonneg : 0 ≤ ∑ a ∈ Finset.Icc (M + 1) N,
        (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (EulerProduct.mertensSecondSum_nonneg _)
    rw [abs_of_nonneg hnonneg]
    calc ∑ a ∈ Finset.Icc (M + 1) N,
            (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2)
        ≤ ∑ a ∈ Finset.Icc (M + 1) N,
            (1 : ℝ) / (a : ℝ) ^ 2 * (Real.log (Real.log x) + |B| + 15) := by
          refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have ha0 : 0 < a := by rw [Finset.mem_Icc] at ha; omega
          have ha_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
          have ha_one : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
            rw [Finset.mem_Icc] at ha
            have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
            nlinarith
          exact (EulerProduct.mertensSecondSum_mono (div_le_self hx_pos.le ha_one)).trans hmert_x
      _ = (∑ a ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (a : ℝ) ^ 2) *
            (Real.log (Real.log x) + |B| + 15) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 / x ^ (1 / 4 : ℝ)) * (Real.log (Real.log x) + |B| + 15) :=
          mul_le_mul_of_nonneg_right ((sum_Icc_tail_one_div_sq_le hM1).trans hM_inv)
            (by positivity)
      _ = 2 * (Real.log (Real.log x) + |B| + 15) / x ^ (1 / 4 : ℝ) := by ring
  have hmain_id :
      spHarmonicSum x - L * (Real.log (Real.log x) + B) =
        (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 - L) * (Real.log (Real.log x) + B) +
        (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
          (EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) -
            Real.log (Real.log (x / (a : ℝ) ^ 2)) - B)) +
        (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
          (Real.log (Real.log (x / (a : ℝ) ^ 2)) - Real.log (Real.log x))) +
        (∑ a ∈ Finset.Icc (M + 1) N,
          (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2)) := by
    rw [hsplit_sum]
    have hrew : ∑ a ∈ Finset.Icc 2 M,
          (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) =
        (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2) * (Real.log (Real.log x) + B) +
        (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
          (EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) -
            Real.log (Real.log (x / (a : ℝ) ^ 2)) - B)) +
        (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
          (Real.log (Real.log (x / (a : ℝ) ^ 2)) - Real.log (Real.log x))) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    linarith
  have hdec' : (Real.log (Real.log x) + |B| + 15) / x ^ (1 / 4 : ℝ) ≤ 1 / Real.log x := by
    rw [div_le_div_iff₀ hq_pos hlogx_pos, one_mul]
    exact (div_le_one hq_pos).mp hdec
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.log x)]
  have htri := ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans
    (add_le_add (add_le_add (add_le_add hA hB) hC) hD)
  calc |spHarmonicSum x - L * (Real.log (Real.log x) + B)|
      = |(∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 - L) * (Real.log (Real.log x) + B) +
          (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
            (EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2) -
              Real.log (Real.log (x / (a : ℝ) ^ 2)) - B)) +
          (∑ a ∈ Finset.Icc 2 M, (1 : ℝ) / (a : ℝ) ^ 2 *
            (Real.log (Real.log (x / (a : ℝ) ^ 2)) - Real.log (Real.log x))) +
          (∑ a ∈ Finset.Icc (M + 1) N,
            (1 : ℝ) / (a : ℝ) ^ 2 * EulerProduct.mertensSecondSum (x / (a : ℝ) ^ 2))| := by
        rw [hmain_id]
    _ ≤ 4 * ((Real.log (Real.log x) + |B| + 15) / x ^ (1 / 4 : ℝ)) +
          30 * L / Real.log x + 4 * Klog / Real.log x :=
        htri.trans_eq (by ring)
    _ ≤ 4 * (1 / Real.log x) + 30 * L / Real.log x + 4 * Klog / Real.log x := by
        gcongr
    _ = (30 * L + 4 * Klog + 4) * (1 / Real.log x) := by ring

/-- Asymptotic expansion of `spHarmonicSum x` with parameterized error bound:
for every natural number `β`, `spHarmonicSum x - (π^2 / 6 - 1) * (log (log x) + B)` is
`O(log ((log x)^β) / log x + log (log x) / (log x)^β)`. -/
theorem spHarmonicSum_sub_asymptotic_isBigO_paper (β : ℕ) :
    (fun x : ℝ ↦
      spHarmonicSum x -
        (Real.pi ^ 2 / 6 - 1) * (Real.log (Real.log x) + EulerProduct.meisselMertensConstant))
      =O[atTop]
        fun x : ℝ ↦
          Real.log ((Real.log x) ^ β) / Real.log x +
            Real.log (Real.log x) / (Real.log x) ^ β := by
  refine spHarmonicSum_sub_asymptotic_isBigO_inv_log.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
  have hlogx : Real.exp 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx
  have hloglogx : 1 ≤ Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogx
  have hlogx1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp 1]) hlogx
  have h1_nn : 0 ≤ Real.log ((Real.log x) ^ β) / Real.log x := by
    rw [Real.log_pow]
    positivity
  have h2_nn : 0 ≤ Real.log (Real.log x) / (Real.log x) ^ β := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.log x),
    abs_of_nonneg (add_nonneg h1_nn h2_nn)]
  rcases eq_or_ne β 0 with rfl | hβ
  · simp only [pow_zero, Real.log_one, zero_div, zero_add, div_one]
    have hle1 : 1 / Real.log x ≤ 1 := div_le_self zero_le_one hlogx1
    linarith
  · have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hβ
    have hpow_ge : 1 ≤ Real.log ((Real.log x) ^ β) := by
      rw [Real.log_pow]
      nlinarith
    have h1 : 1 / Real.log x ≤ Real.log ((Real.log x) ^ β) / Real.log x :=
      div_le_div_of_nonneg_right hpow_ge hlogx_pos.le
    linarith

/-- Big-O growth bound: `spHarmonicSum x = O(log (log x))`. -/
theorem spHarmonicSum_isBigO_log_log :
    spHarmonicSum =O[atTop] fun x : ℝ ↦ Real.log (Real.log x) := by
  have herr : (fun x : ℝ ↦
      spHarmonicSum x -
        (Real.pi ^ 2 / 6 - 1) * (Real.log (Real.log x) + EulerProduct.meisselMertensConstant))
      =O[atTop] fun x : ℝ ↦ Real.log (Real.log x) := by
    refine spHarmonicSum_sub_asymptotic_isBigO_inv_log.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
    have hlogx : Real.exp 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    have hlogx1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp 1]) hlogx
    have hloglogx : 1 ≤ Real.log (Real.log x) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / Real.log x),
      abs_of_nonneg (by linarith : 0 ≤ Real.log (Real.log x))]
    exact (div_le_self zero_le_one hlogx1).trans hloglogx
  have hmain : (fun x : ℝ ↦
      (Real.pi ^ 2 / 6 - 1) * (Real.log (Real.log x) + EulerProduct.meisselMertensConstant))
      =O[atTop] fun x : ℝ ↦ Real.log (Real.log x) := by
    have hconst : (fun _ : ℝ ↦ EulerProduct.meisselMertensConstant) =O[atTop]
        fun x : ℝ ↦ Real.log (Real.log x) :=
      IsBigO.of_bound |EulerProduct.meisselMertensConstant| (by
        filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
        have hlogx : Real.exp 1 ≤ Real.log x := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
        have hloglogx : 1 ≤ Real.log (Real.log x) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogx
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ Real.log (Real.log x))]
        exact le_mul_of_one_le_right (abs_nonneg _) hloglogx)
    exact ((isBigO_refl _ _).add hconst).const_mul_left _
  exact (herr.add hmain).congr_left fun x ↦ by ring

/-- Limit form of the SP harmonic growth rate: `spHarmonicSum x / log (log x) → π^2 / 6 - 1`. -/
theorem tendsto_spHarmonicSum_div_log_log :
    Tendsto (fun x : ℝ ↦ spHarmonicSum x / Real.log (Real.log x)) atTop
      (𝓝 (Real.pi ^ 2 / 6 - 1)) := by
  have herr_lim : Tendsto (fun x : ℝ ↦
      (spHarmonicSum x -
        (Real.pi ^ 2 / 6 - 1) * (Real.log (Real.log x) + EulerProduct.meisselMertensConstant)) /
        Real.log (Real.log x)) atTop (𝓝 0) := by
    have hinv :
        Tendsto (fun x : ℝ ↦ (1 / Real.log x) * (Real.log (Real.log x))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have h2 : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x))⁻¹) atTop (𝓝 0) :=
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).inv_tendsto_atTop
      simpa using h1.mul h2
    have hmul := (spHarmonicSum_sub_asymptotic_isBigO_inv_log.mul
      (isBigO_refl (fun x : ℝ ↦ (Real.log (Real.log x))⁻¹) atTop)).trans_tendsto hinv
    simpa [div_eq_mul_inv] using hmul
  have hmain_lim : Tendsto (fun x : ℝ ↦
      (Real.pi ^ 2 / 6 - 1) * (Real.log (Real.log x) + EulerProduct.meisselMertensConstant) /
        Real.log (Real.log x)) atTop (𝓝 (Real.pi ^ 2 / 6 - 1)) := by
    have hdiv : Tendsto (fun x : ℝ ↦
        1 + EulerProduct.meisselMertensConstant / Real.log (Real.log x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    have hmul := hdiv.const_mul (Real.pi ^ 2 / 6 - 1)
    rw [add_zero, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
    have hlogx : Real.exp 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    have hloglogx : 1 ≤ Real.log (Real.log x) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogx
    have hne : Real.log (Real.log x) ≠ 0 := by linarith
    field_simp
  have hsum := herr_lim.add hmain_lim
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards with x
  ring

/-! ### 5. Section 5 Comparison Table Check at `X = 100` -/

private theorem spLEFinset_100_eq :
    spLEFinset 100 =
      {8, 12, 18, 20, 27, 28, 32, 44, 45, 48, 50, 52, 63, 68, 72, 75, 76, 80, 92, 98, 99} := by
  decide

/-- Numerical evaluation bounds at `X = 100`: `0.6375 < spHarmonicSum 100 < 0.6376`. -/
theorem spHarmonicSum_100_bounds :
    (0.6375 : ℝ) < spHarmonicSum 100 ∧ spHarmonicSum 100 < (0.6376 : ℝ) := by
  rw [spHarmonicSum_def, show ⌊(100 : ℝ)⌋₊ = 100 by norm_num, spLEFinset_100_eq]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

end Papers.arxiv_2210_04622
