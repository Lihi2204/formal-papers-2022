module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Bedhouche and Bakir Farhi,
"On some products taken over the prime numbers", arXiv:2207.07957 (v1),
https://arxiv.org/abs/2207.07957v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2207_07957.AnalyticRho

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Analytic Estimates for $\log \sigma_n$ and Prime-Floor Set Cardinality

This file establishes the analytic estimates for the upper and lower prime-floor sums
$\mathcal{S}_2(n)$ and $\mathcal{S}_1(n)$, the injectivity of $k \mapsto \lfloor n / k + 1 \rfloor$
on $1 \le k \le \sqrt{n}$ and resulting cardinality formula for $\mathscr{A}_n$, the two-remainder
asymptotic decomposition of $\log \sigma_n$, the conditional deduction of the $O(\sqrt{n})$ error
conjecture from the prime-counting conjecture on $\mathscr{A}_n$, the unconditional bound
$\mathrm{Card}\,\mathscr{A}_n = O\left(\sqrt{n / \log n}\right)$, and the main asymptotic formula
$\log \sigma_n = n \log n - n + O\left(\sqrt{n \log n}\right)$.

## Main declarations

* `Papers.arxiv_2207_07957.primeFloorUpperSum_eq_sum_primes`,
  `Papers.arxiv_2207_07957.isBigO_primeFloorUpperSum_sub_Ici`,
  `Papers.arxiv_2207_07957.isBigO_primeFloorUpperSum_sub_atTop`: prime-indexed representation of
  $\mathcal{S}_2(n)$ and uniform / asymptotic $\mathrm{c} \, n + O(\sqrt{n})$ estimates.
* `Papers.arxiv_2207_07957.injOn_natFloor_div_add_one`,
  `Papers.arxiv_2207_07957.card_primeFloorSet_eq_card_filter`: pairwise distinctness of
  $\lfloor n / k + 1 \rfloor$ for $1 \le k \le \sqrt{n}$ and exact cardinality identity for
  $\mathscr{A}_n$.
* `Papers.arxiv_2207_07957.half_log_mul_card_le_primeFloorLowerSum`,
  `Papers.arxiv_2207_07957.primeFloorLowerSum_le_log_succ_mul_card`,
  `Papers.arxiv_2207_07957.isBigO_primeFloorLowerSum_atTop`: sharp two-sided logarithmic bounds on
  $\mathcal{S}_1(n)$ for $n \ge 1$ and the asymptotic bound
  $\mathcal{S}_1(n) = O((\mathrm{Card}\,\mathscr{A}_n) \log n)$.
* `Papers.arxiv_2207_07957.exists_log_sigma_eq_add_bigO`,
  `Papers.arxiv_2207_07957.isBigO_log_sigma_sub_sqrt_add_card_mul_log`: asymptotic decomposition
  $\log \sigma_n = n \log n - n + O(\sqrt{n}) + (\mathrm{Card}\,\mathscr{A}_n) \cdot O(\log n)$.
* `Papers.arxiv_2207_07957.isBigO_card_primeFloorSet_of_primeFloorCountConjecture`,
  `Papers.arxiv_2207_07957.sigmaSqrtErrorConjecture_of_primeFloorCountConjecture`,
  `Papers.arxiv_2207_07957.isBigO_log_sigma_sub_sqrt_mul_log`: conditional deduction of
  `SigmaSqrtErrorConjecture` from `PrimeFloorCountConjecture` and unconditional
  $O(\sqrt{n} \log n)$ intermediate error bound.
* `Papers.arxiv_2207_07957.isBigO_card_primeFloorSet_atTop`,
  `Papers.arxiv_2207_07957.isBigO_log_sigma_sub_atTop`: unconditional upper bound
  $\mathrm{Card}\,\mathscr{A}_n = O\left(\sqrt{n / \log n}\right)$ and main asymptotic expansion
  $\log \sigma_n = n \log n - n + O\left(\sqrt{n \log n}\right)$.

## Source correspondence

* `arXiv:2207.07957v1`, Section 4 (`\label{p5}`, `\eqref{eq17}`, pp. 13–14): prime-indexed formula
  and $\mathrm{c} \, n + O(\sqrt{n})$ estimate for $\mathcal{S}_2(n)$.
* `arXiv:2207.07957v1`, Section 4 (`\eqref{eq18}`, pp. 14–15): injectivity on
  $1 \le k \le \sqrt{n}$, cardinality identity for $\mathscr{A}_n$, and estimate for
  $\mathcal{S}_1(n)$.
* `arXiv:2207.07957v1`, Section 4 (`\label{p7}`, p. 15):
  combined remainder formula for $\log \sigma_n$, conditional proof of `\label{conj1}` from
  `\label{conj2}`, and $O(\sqrt{n} \log n)$ remark.
* `arXiv:2207.07957v1`, Section 4 (`\label{p8}`, pp. 10, 15–16):
  $O(\sqrt{n / \log n})$ estimate for $\mathrm{Card}\,\mathscr{A}_n$ and proof of
  $\log \sigma_n = n \log n - n + O(\sqrt{n \log n})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07957

open scoped Asymptotics

/-! ### Asymptotics of the Upper Prime-Floor Sum $\mathcal{S}_2(n)$ -/

/-- Prime-indexed representation of $\mathcal{S}_2(n)$ grouping integers $\sqrt{n} < k \le n$ by
the prime value $p = \lfloor n / k + 1 \rfloor < \sqrt{n} + 1$. -/
theorem primeFloorUpperSum_eq_sum_primes (n : ℕ) :
    primeFloorUpperSum n =
      ∑ p ∈ (Nat.primesLE ⌊Real.sqrt n + 1⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < Real.sqrt n + 1),
        (((Finset.Ioc (max ⌊Real.sqrt n⌋₊ (n / p)) (n / (p - 1))).card : ℝ) * Real.log p) := by
  classical
  rw [primeFloorUpperSum_def]
  let S₂ : Finset ℕ :=
    (Finset.Icc 1 n).filter fun k : ℕ ↦ Real.sqrt n < (k : ℝ) ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime
  let P : Finset ℕ :=
    (Nat.primesLE ⌊Real.sqrt n + 1⌋₊).filter fun p : ℕ ↦ (p : ℝ) < Real.sqrt n + 1
  have hf_mem : ∀ k ∈ S₂, ⌊(n : ℝ) / k + 1⌋₊ ∈ P := by
    intro k hk
    simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, hksqrt, hprime⟩ := hk
    have hn1 : 1 ≤ n := hk1.trans hkn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hdiv_lt : (n : ℝ) / k < Real.sqrt n := by
      have h1 : (n : ℝ) / k < (n : ℝ) / Real.sqrt n :=
        div_lt_div_of_pos_left hn_pos hsqrt_pos hksqrt
      have h2 : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
      linarith
    have hp_lt : (⌊(n : ℝ) / k + 1⌋₊ : ℝ) < Real.sqrt n + 1 := by
      have hfl : (⌊(n : ℝ) / k + 1⌋₊ : ℝ) ≤ (n : ℝ) / k + 1 := Nat.floor_le (by positivity)
      linarith
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hp_lt.le, hprime⟩, hp_lt⟩
  have hpoint : ∀ k ∈ S₂,
      Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) =
        ∑ p ∈ P, if ⌊(n : ℝ) / k + 1⌋₊ = p then Real.log p else 0 := by
    intro k hk
    rw [Finset.sum_ite_eq]
    simp only [hf_mem k hk, ↓reduceIte]
  change (∑ k ∈ S₂, Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ)) =
    ∑ p ∈ P, (((Finset.Ioc (max ⌊Real.sqrt n⌋₊ (n / p)) (n / (p - 1))).card : ℝ) * Real.log p)
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_mem : p ∈ P := hp
  simp only [P, Finset.mem_filter, Nat.mem_primesLE] at hp_mem
  have hpp : p.Prime := hp_mem.1.2
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
  rw [← Finset.sum_filter]
  have hfiber : S₂.filter (fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊ = p) =
      Finset.Ioc (max ⌊Real.sqrt n⌋₊ (n / p)) (n / (p - 1)) := by
    ext k
    simp only [S₂, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff,
      natFloor_div_add_one]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨hk1, _⟩, hksqrt, _⟩, hkp⟩
      have hk_pos : 0 < k := hk1
      have hfl_lt : ⌊Real.sqrt n⌋₊ < k := (Nat.floor_lt (Real.sqrt_nonneg n)).mpr hksqrt
      have hdiv_eq : n / k = p - 1 := by omega
      have hnp_lt : n / p < k := by
        rw [Nat.div_lt_iff_lt_mul hpp.pos]
        have hnk_lt : n / k < p := by omega
        have hlt := (Nat.div_lt_iff_lt_mul hk_pos).mp hnk_lt
        linarith
      have hk_le_div : k ≤ n / (p - 1) := by
        rw [Nat.le_div_iff_mul_le hp1_pos]
        have hp_le : p - 1 ≤ n / k := by omega
        have hle := (Nat.le_div_iff_mul_le hk_pos).mp hp_le
        linarith
      exact ⟨⟨hfl_lt, hnp_lt⟩, hk_le_div⟩
    · rintro ⟨⟨hfl_lt, hnp_lt⟩, hk_le_div⟩
      have hk1 : 1 ≤ k := by omega
      have hk_pos : 0 < k := hk1
      have hkn : k ≤ n := hk_le_div.trans (Nat.div_le_self n (p - 1))
      have hksqrt : Real.sqrt n < (k : ℝ) := (Nat.floor_lt (Real.sqrt_nonneg n)).mp hfl_lt
      have hnk_lt : n / k < p := by
        rw [Nat.div_lt_iff_lt_mul hk_pos]
        have hlt := (Nat.div_lt_iff_lt_mul hpp.pos).mp hnp_lt
        linarith
      have hp_le : p - 1 ≤ n / k := by
        rw [Nat.le_div_iff_mul_le hk_pos]
        have hle := (Nat.le_div_iff_mul_le hp1_pos).mp hk_le_div
        linarith
      have hkp : n / k + 1 = p := by omega
      exact ⟨⟨⟨hk1, hkn⟩, hksqrt, hkp.symm ▸ hpp⟩, hkp⟩
  rw [hfiber, Finset.sum_const, nsmul_eq_mul]

private lemma abs_card_Ioc_sub_div_le_two {n p : ℕ} (hpp : p.Prime)
    (hp_lt : (p : ℝ) < Real.sqrt n + 1) :
    |((Finset.Ioc (max ⌊Real.sqrt n⌋₊ (n / p)) (n / (p - 1))).card : ℝ) -
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))| ≤ 2 := by
  let M : ℕ := max ⌊Real.sqrt n⌋₊ (n / p)
  let U : ℕ := n / (p - 1)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hp_pos_real : (0 : ℝ) < p := by linarith
  have hp1_pos_real : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
  have hU_le : (U : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1_pos_real, ← hp1_cast]
    exact_mod_cast Nat.div_mul_le_self n (p - 1)
  have hU_gt : (n : ℝ) / ((p : ℝ) - 1) - 1 < (U : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp1_pos_real, ← hp1_cast]
    have hlt : n < (U + 1) * (p - 1) := by
      have hmod := Nat.mod_lt n hp1_pos
      have hdiv := Nat.div_add_mod n (p - 1)
      have hmul : (p - 1) * U + (p - 1) = (U + 1) * (p - 1) := by ring
      change n < (U + 1) * (p - 1)
      have hUdef : n / (p - 1) = U := rfl
      rw [hUdef] at hdiv
      omega
    exact_mod_cast hlt
  have hnp_gt : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos_real]
    have hlt : n < (n / p + 1) * p := by
      have hmod := Nat.mod_lt n hpp.pos
      have hdiv := Nat.div_add_mod n p
      have hmul : p * (n / p) + p = (n / p + 1) * p := by ring
      omega
    exact_mod_cast hlt
  have hnp_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := by
    rw [le_div_iff₀ hp_pos_real]
    exact_mod_cast Nat.div_mul_le_self n p
  have hfl_le_np : ⌊Real.sqrt n⌋₊ ≤ n / p + 1 := by
    by_contra! hgt
    have hge2 : ((n / p : ℕ) : ℝ) + 2 ≤ (⌊Real.sqrt n⌋₊ : ℝ) := by exact_mod_cast hgt
    have hfl_le : (⌊Real.sqrt n⌋₊ : ℝ) ≤ Real.sqrt n := Nat.floor_le (Real.sqrt_nonneg n)
    have hsub : ((n / p : ℕ) : ℝ) + 1 ≤ Real.sqrt n - 1 := by linarith
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hmul_le : (((n / p : ℕ) : ℝ) + 1) * p ≤ (Real.sqrt n - 1) * (Real.sqrt n + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n / p)]
    have hlt_n : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * p := by
      have := (div_lt_iff₀ hp_pos_real).mp (sub_lt_iff_lt_add.mp hnp_gt)
      linarith
    nlinarith
  have hM_ge : ((n / p : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right ⌊Real.sqrt n⌋₊ (n / p)
  have hM_le : (M : ℝ) ≤ (n : ℝ) / p + 1 := by
    have hM_nat : M ≤ n / p + 1 := max_le hfl_le_np (Nat.le_succ _)
    have hM_cast : (M : ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 := by exact_mod_cast hM_nat
    linarith
  have hpf : (n : ℝ) / ((p : ℝ) - 1) - (n : ℝ) / p = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hp_pos_real.ne', hp1_pos_real.ne']
    ring
  change |((Finset.Ioc M U).card : ℝ) - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))| ≤ 2
  rw [Nat.card_Ioc, abs_le]
  rcases le_or_gt M U with hMU | hUM
  · rw [Nat.cast_sub hMU]
    constructor <;> linarith
  · have hzero : U - M = 0 := Nat.sub_eq_zero_of_le hUM.le
    have hUM1 : (U : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show U + 1 ≤ M by omega)
    have hfrac_nn : 0 ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
    rw [hzero, Nat.cast_zero]
    constructor <;> linarith

private lemma primeSeriesConst_sub_sum_lt_sqrt_add_one (n : ℕ) :
    primeSeriesConst -
        ∑ p ∈ (Nat.primesLE ⌊Real.sqrt n + 1⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < Real.sqrt n + 1),
          primeSeriesTerm p =
      ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0 := by
  let P : Finset ℕ :=
    (Nat.primesLE ⌊Real.sqrt n + 1⌋₊).filter fun p : ℕ ↦ (p : ℝ) < Real.sqrt n + 1
  have hfin : Summable (fun p : ℕ ↦ if p ∈ P then primeSeriesTerm p else 0) :=
    summable_of_ne_finset_zero (s := P) fun p hp ↦ by simp [hp]
  have hsum_eq : (∑' p : ℕ, if p ∈ P then primeSeriesTerm p else 0) =
      ∑ p ∈ P, primeSeriesTerm p := by
    rw [tsum_eq_sum (s := P) fun p hp ↦ by simp [hp]]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
  have hsplit : primeSeriesConst =
      (∑ p ∈ P, primeSeriesTerm p) +
        ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0 := by
    rw [primeSeriesConst_def, ← hsum_eq,
      ← hfin.tsum_add (summable_primeSeriesTerm_ge (Real.sqrt n + 1))]
    congr 1 with p
    by_cases hp : p.Prime
    · have hiff : p ∈ P ↔ (p : ℝ) < Real.sqrt n + 1 := by
        simp only [P, Finset.mem_filter, Nat.mem_primesLE]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.le_floor h.le, hp⟩, h⟩⟩
      by_cases hlt : (p : ℝ) < Real.sqrt n + 1
      · have h1 : p ∈ P := hiff.mpr hlt
        have h2 : ¬Real.sqrt n + 1 ≤ (p : ℝ) := not_le.mpr hlt
        simp [h1, h2]
      · have h1 : p ∉ P := mt hiff.mp hlt
        have h2 : Real.sqrt n + 1 ≤ (p : ℝ) := le_of_not_gt hlt
        simp [h1, h2]
    · have hnotmem : p ∉ P := fun hm ↦
        hp (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hm).1)
      simp [hnotmem, hp]
  linarith

/-- Uniform $O(\sqrt{n})$ estimate for $n \ge 1$ approximating $\mathcal{S}_2(n)$ by
$\mathrm{c} \cdot n$, where $\mathrm{c}$ is `primeSeriesConst`. -/
theorem isBigO_primeFloorUpperSum_sub_Ici :
    (fun n : ℕ ↦ primeFloorUpperSum n - primeSeriesConst * n) =O[Filter.principal (Set.Ici 1)]
      (fun n : ℕ ↦ Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound (20 * Real.log 4) ?_
  rw [Filter.eventually_principal]
  intro n hn
  rw [Set.mem_Ici] at hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt zero_le_one hn_pos.le]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let P : Finset ℕ :=
    (Nat.primesLE ⌊Real.sqrt n + 1⌋₊).filter fun p : ℕ ↦ (p : ℝ) < Real.sqrt n + 1
  let c : ℕ → ℝ := fun p ↦
    ((Finset.Ioc (max ⌊Real.sqrt n⌋₊ (n / p)) (n / (p - 1))).card : ℝ)
  have hsum_p : ∑ p ∈ P, primeSeriesTerm p * (n : ℝ) =
      ∑ p ∈ P, ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    rw [primeSeriesTerm_of_prime hpp]
    ring
  have hdecomp : primeFloorUpperSum n - primeSeriesConst * n =
      (∑ p ∈ P, (c p - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p) -
        (n : ℝ) * ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0 := by
    have htail := primeSeriesConst_sub_sum_lt_sqrt_add_one n
    have hc_eq : primeSeriesConst * n =
        (∑ p ∈ P, primeSeriesTerm p * (n : ℝ)) +
          (n : ℝ) * ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0 := by
      rw [← Finset.sum_mul]
      nlinarith
    rw [primeFloorUpperSum_eq_sum_primes n, hc_eq, hsum_p]
    change (∑ p ∈ P, c p * Real.log p) -
        ((∑ p ∈ P, ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p) +
          (n : ℝ) * ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0) = _
    rw [← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have herr1 : |∑ p ∈ P, (c p - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p| ≤
      4 * Real.log 4 * Real.sqrt n := by
    have hsub : P ⊆ Nat.primesLE ⌊Real.sqrt n + 1⌋₊ := Finset.filter_subset _ _
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      |∑ p ∈ P, (c p - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p|
        ≤ ∑ p ∈ P, |(c p - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, 2 * Real.log p := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hmem := Finset.mem_filter.mp hp
          have hpp : p.Prime := Nat.prime_of_mem_primesLE hmem.1
          have hlog_nn : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          rw [abs_mul, abs_of_nonneg hlog_nn]
          exact mul_le_mul_of_nonneg_right (abs_card_Ioc_sub_div_le_two hpp hmem.2) hlog_nn
      _ ≤ ∑ p ∈ Nat.primesLE ⌊Real.sqrt n + 1⌋₊, 2 * Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
            mul_nonneg zero_le_two (Real.log_natCast_nonneg p)
      _ = 2 * Chebyshev.theta (Real.sqrt n + 1) := by
          rw [← Finset.mul_sum, Chebyshev.theta_eq_sum_primesLE]
      _ ≤ 2 * (Real.log 4 * (Real.sqrt n + 1)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) zero_le_two
      _ ≤ 4 * Real.log 4 * Real.sqrt n := by nlinarith
  have herr2_nn : 0 ≤ (n : ℝ) *
      ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0 :=
    mul_nonneg hn_pos.le
      (tsum_nonneg fun p ↦ by split_ifs <;> [exact primeSeriesTerm_nonneg p; exact le_rfl])
  have herr2 : (n : ℝ) *
      (∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0) ≤
      16 * Real.log 4 * Real.sqrt n := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      (n : ℝ) * (∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0)
        ≤ (n : ℝ) * (16 * Real.log 4 / (Real.sqrt n + 1)) :=
          mul_le_mul_of_nonneg_left (tsum_primeSeriesTerm_ge_le (by linarith)) hn_pos.le
      _ ≤ (n : ℝ) * (16 * Real.log 4 / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) le_rfl hsqrt_pos (by linarith)) hn_pos.le
      _ = 16 * Real.log 4 * Real.sqrt n := by
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          field_simp [hsqrt_pos.ne']
          nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg n), hdecomp]
  have habs : |(∑ p ∈ P, (c p - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p) -
        (n : ℝ) * ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0| ≤
      |∑ p ∈ P, (c p - (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p| +
        (n : ℝ) * ∑' p : ℕ, if Real.sqrt n + 1 ≤ (p : ℝ) then primeSeriesTerm p else 0 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg herr2_nn]
  linarith

/-- Asymptotic $O(\sqrt{n})$ estimate as $n \to \infty$ approximating $\mathcal{S}_2(n)$ by
$\mathrm{c} \cdot n$, where $\mathrm{c}$ is `primeSeriesConst`. -/
theorem isBigO_primeFloorUpperSum_sub_atTop :
    (fun n : ℕ ↦ primeFloorUpperSum n - primeSeriesConst * n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) :=
  isBigO_primeFloorUpperSum_sub_Ici.mono
    (Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop 1))

/-! ### Injectivity on $1 \le k \le \sqrt{n}$, $\mathscr{A}_n$, and $\mathcal{S}_1(n)$ -/

private lemma natFloor_div_add_one_ne_of_lt {n k l : ℕ} (hk1 : 1 ≤ k) (hkl : k < l)
    (hl_sqrt : (l : ℝ) ≤ Real.sqrt n) :
    ⌊(n : ℝ) / k + 1⌋₊ ≠ ⌊(n : ℝ) / l + 1⌋₊ := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (Nat.zero_lt_of_lt hkl)
  have hk_sqrt : (k : ℝ) ≤ Real.sqrt n := (Nat.cast_le.mpr hkl.le).trans hl_sqrt
  have hkl_prod : (k : ℝ) * l ≤ n := by
    have hmul : (k : ℝ) * l ≤ Real.sqrt n * Real.sqrt n :=
      mul_le_mul hk_sqrt hl_sqrt hl_pos.le (Real.sqrt_nonneg n)
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hmul
  have hsub_ge1 : (1 : ℝ) ≤ (l : ℝ) - k := by
    have hle : k + 1 ≤ l := hkl
    have hcast : (k : ℝ) + 1 ≤ l := by exact_mod_cast hle
    linarith
  have hgap : ((n : ℝ) / l + 1) + 1 ≤ (n : ℝ) / k + 1 := by
    have h1 : (k : ℝ) * l ≤ (n : ℝ) * ((l : ℝ) - k) :=
      hkl_prod.trans (le_mul_of_one_le_right (Nat.cast_nonneg n) hsub_ge1)
    have h2 : (1 : ℝ) ≤ (n : ℝ) / k - (n : ℝ) / l := by
      rw [div_sub_div _ _ hk_pos.ne' hl_pos.ne', one_le_div (mul_pos hk_pos hl_pos)]
      linarith
    linarith
  have hfl_lt : ⌊(n : ℝ) / l + 1⌋₊ + 1 ≤ ⌊(n : ℝ) / k + 1⌋₊ := by
    rw [← Nat.floor_add_one (by positivity)]
    exact Nat.floor_mono hgap
  omega

/-- For every natural number $n$, the map $k \mapsto \lfloor n / k + 1 \rfloor$ is injective on
$\{k \in \mathbb{N} : 1 \le k \le \sqrt{n}\}$. -/
theorem injOn_natFloor_div_add_one (n : ℕ) :
    Set.InjOn (fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊) {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ Real.sqrt n} := by
  intro k hk l hl heq
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · exact absurd heq (natFloor_div_add_one_ne_of_lt hk.1 hlt hl.2)
  · rfl
  · exact absurd heq.symm (natFloor_div_add_one_ne_of_lt hl.1 hgt hk.2)

/-- Exact cardinality identity for $\mathscr{A}_n$: the number of primes in `primeFloorSet n`
equals the number of integers $1 \le k \le \lfloor \sqrt{n} \rfloor$ for which
$\lfloor n / k + 1 \rfloor$ is prime. -/
theorem card_primeFloorSet_eq_card_filter (n : ℕ) :
    (primeFloorSet n).card =
      ((Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime).card := by
  rw [primeFloorSet_def]
  let f : ℕ → ℕ := fun k ↦ ⌊(n : ℝ) / k + 1⌋₊
  let T : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter fun k : ℕ ↦ (f k).Prime
  have himg : ((Finset.Icc 1 ⌊Real.sqrt n⌋₊).image f).filter Nat.Prime = T.image f := by
    ext p
    simp only [T, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hp⟩
      exact ⟨k, ⟨hk, hp⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hp⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hp⟩
  have hinj : Set.InjOn f (↑T : Set ℕ) := by
    refine (injOn_natFloor_div_add_one n).mono fun k hk ↦ ?_
    rw [Finset.mem_coe] at hk
    have hk_icc := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg n)] at hk_icc
    exact hk_icc
  rw [himg, Finset.card_image_of_injOn hinj]

private lemma filter_primeFloorLowerSum_eq (n : ℕ) :
    (Finset.Icc 1 n).filter
        (fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime) =
      (Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter (fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg n)]
  refine ⟨fun ⟨⟨hk1, _⟩, hks, hp⟩ ↦ ⟨⟨hk1, hks⟩, hp⟩, fun ⟨⟨hk1, hks⟩, hp⟩ ↦ ?_⟩
  have hn1 : 1 ≤ n := by
    by_contra! hn0
    have h0 : n = 0 := by omega
    subst h0
    simp only [CharP.cast_eq_zero, Real.sqrt_zero] at hks
    have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hsqrt_le : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_iff]
    have hn_cast : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact ⟨by positivity, by nlinarith⟩
  have hkn : k ≤ n := Nat.cast_le.mp (hks.trans hsqrt_le)
  exact ⟨⟨hk1, hkn⟩, hks, hp⟩

private lemma sqrt_lt_and_le_succ_of_le_sqrt {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hks : (k : ℝ) ≤ Real.sqrt n) :
    Real.sqrt n < (⌊(n : ℝ) / k + 1⌋₊ : ℝ) ∧ (⌊(n : ℝ) / k + 1⌋₊ : ℝ) ≤ (n : ℝ) + 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_le_div : Real.sqrt n ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    have hmul : Real.sqrt n * k ≤ Real.sqrt n * Real.sqrt n :=
      mul_le_mul_of_nonneg_left hks hsqrt_pos.le
    rwa [Real.mul_self_sqrt hn_pos.le] at hmul
  have hdiv_lt_fl : (n : ℝ) / k < (⌊(n : ℝ) / k + 1⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / k)
    rwa [Nat.floor_add_one (by positivity), Nat.cast_add, Nat.cast_one]
  have hfl_le : (⌊(n : ℝ) / k + 1⌋₊ : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : (⌊(n : ℝ) / k + 1⌋₊ : ℝ) ≤ (n : ℝ) / k + 1 := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / k ≤ n := div_le_self hn_pos.le (by exact_mod_cast hk1)
    linarith
  exact ⟨hsqrt_le_div.trans_lt hdiv_lt_fl, hfl_le⟩

/-- For every integer $n \ge 1$, the lower prime-floor sum $\mathcal{S}_1(n)$ is bounded below by
$\frac{1}{2} (\log n) \, \mathrm{Card}\,\mathscr{A}_n$. -/
theorem half_log_mul_card_le_primeFloorLowerSum {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.log n * (primeFloorSet n).card ≤ primeFloorLowerSum n := by
  rw [primeFloorLowerSum_def, filter_primeFloorLowerSum_eq, card_primeFloorSet_eq_card_filter]
  let T : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hterm : ∀ k ∈ T, (1 / 2 : ℝ) * Real.log n ≤ Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) := by
    intro k hk
    have hk_icc := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg n)] at hk_icc
    have hbounds := sqrt_lt_and_le_succ_of_le_sqrt hn hk_icc.1 hk_icc.2
    have hlog_sqrt : (1 / 2 : ℝ) * Real.log n = Real.log (Real.sqrt n) := by
      rw [Real.log_sqrt hn_pos.le]
      ring
    rw [hlog_sqrt]
    exact Real.log_le_log hsqrt_pos hbounds.1.le
  calc
    (1 / 2 : ℝ) * Real.log n * (T.card : ℝ)
      = ∑ _k ∈ T, (1 / 2 : ℝ) * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ k ∈ T, Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) := Finset.sum_le_sum hterm

/-- For every integer $n \ge 1$, the lower prime-floor sum $\mathcal{S}_1(n)$ is bounded above by
$\log(n + 1) \, \mathrm{Card}\,\mathscr{A}_n$. -/
theorem primeFloorLowerSum_le_log_succ_mul_card {n : ℕ} (hn : 1 ≤ n) :
    primeFloorLowerSum n ≤ Real.log ((n : ℝ) + 1) * (primeFloorSet n).card := by
  rw [primeFloorLowerSum_def, filter_primeFloorLowerSum_eq, card_primeFloorSet_eq_card_filter]
  let T : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hterm : ∀ k ∈ T, Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    intro k hk
    have hk_icc := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg n)] at hk_icc
    have hbounds := sqrt_lt_and_le_succ_of_le_sqrt hn hk_icc.1 hk_icc.2
    exact Real.log_le_log (hsqrt_pos.trans hbounds.1) hbounds.2
  calc
    ∑ k ∈ T, Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ)
      ≤ ∑ _k ∈ T, Real.log ((n : ℝ) + 1) := Finset.sum_le_sum hterm
    _ = Real.log ((n : ℝ) + 1) * (T.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Asymptotic bound $\mathcal{S}_1(n) = O((\mathrm{Card}\,\mathscr{A}_n) \log n)$ as
$n \to \infty$. -/
theorem isBigO_primeFloorLowerSum_atTop :
    primeFloorLowerSum =O[Filter.atTop]
      (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ) * Real.log n) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlow_nn : 0 ≤ primeFloorLowerSum n := by
    refine le_trans ?_ (half_log_mul_card_le_primeFloorLowerSum hn1)
    positivity
  have hlog_succ : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hupp := primeFloorLowerSum_le_log_succ_mul_card hn1
  have hrhs_nn : 0 ≤ ((primeFloorSet n).card : ℝ) * Real.log n := by positivity
  rw [Real.norm_of_nonneg hlow_nn, Real.norm_of_nonneg hrhs_nn]
  have hmul : Real.log ((n : ℝ) + 1) * (primeFloorSet n).card ≤
      2 * (((primeFloorSet n).card : ℝ) * Real.log n) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (primeFloorSet n).card]
  exact hupp.trans hmul

/-! ### Two-Remainder Formula for $\log \sigma_n$ and Conditional Conjecture Deduction -/

/-- Two-remainder asymptotic decomposition
$\log \sigma_n = n \log n - n + r_1(n) + r_2(n)$ with $r_1(n) = O(\sqrt{n})$ and
$r_2(n) = O((\mathrm{Card}\,\mathscr{A}_n) \log n)$. -/
theorem exists_log_sigma_eq_add_bigO :
    ∃ r₁ r₂ : ℕ → ℝ,
      r₁ =O[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n) ∧
        r₂ =O[Filter.atTop] (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ) * Real.log n) ∧
        ∀ n : ℕ, Real.log (sigma n) = (n : ℝ) * Real.log n - n + r₁ n + r₂ n := by
  refine ⟨fun n : ℕ ↦
      (Real.log (rho n) - ((n : ℝ) * Real.log n - (primeSeriesConst + 1) * n)) +
        (primeFloorUpperSum n - primeSeriesConst * n),
    primeFloorLowerSum,
    isBigO_log_rho_sub_atTop.add isBigO_primeFloorUpperSum_sub_atTop,
    isBigO_primeFloorLowerSum_atTop, fun n ↦ ?_⟩
  have hgap := log_sigma_sub_log_rho_eq_primeFloorSum n
  have hsplit := primeFloorSum_eq_add n
  linarith

/-- Combined asymptotic remainder bound
$\log \sigma_n - (n \log n - n) = O(\sqrt{n} + (\mathrm{Card}\,\mathscr{A}_n) \log n)$ as
$n \to \infty$. -/
theorem isBigO_log_sigma_sub_sqrt_add_card_mul_log :
    (fun n : ℕ ↦ Real.log (sigma n) - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n + (primeFloorSet n).card * Real.log n) := by
  obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := exists_log_sigma_eq_add_bigO
  have h1 : (fun n : ℕ ↦ Real.sqrt n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n + (primeFloorSet n).card * Real.log n) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hterm_nn : 0 ≤ ((primeFloorSet n).card : ℝ) * Real.log n := by positivity
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg n),
      Real.norm_of_nonneg (add_nonneg (Real.sqrt_nonneg n) hterm_nn)]
    linarith
  have h2 : (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ) * Real.log n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n + (primeFloorSet n).card * Real.log n) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hterm_nn : 0 ≤ ((primeFloorSet n).card : ℝ) * Real.log n := by positivity
    rw [Real.norm_of_nonneg hterm_nn,
      Real.norm_of_nonneg (add_nonneg (Real.sqrt_nonneg n) hterm_nn)]
    linarith [Real.sqrt_nonneg n]
  refine ((hr₁.trans h1).add (hr₂.trans h2)).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_) Filter.EventuallyEq.rfl
  specialize heq n
  linarith

/-- Under `PrimeFloorCountConjecture`, the cardinality of $\mathscr{A}_n$ satisfies
$\mathrm{Card}\,\mathscr{A}_n = O(\sqrt{n} / \log n)$ as $n \to \infty$. -/
theorem isBigO_card_primeFloorSet_of_primeFloorCountConjecture (h : PrimeFloorCountConjecture) :
    (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n / Real.log n) := by
  obtain ⟨_, β, _, hβ_pos, _, hev⟩ := primeFloorCountConjecture_iff.mp h
  refine Asymptotics.IsBigO.of_bound β ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn_conj hn2
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hrhs_nn : 0 ≤ Real.sqrt n / Real.log n := div_nonneg (Real.sqrt_nonneg n) hlog_pos.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hn_conj.2

/-- Conditional deduction of `SigmaSqrtErrorConjecture` from `PrimeFloorCountConjecture`: if
$\mathrm{Card}\,\mathscr{A}_n \asymp \sqrt{n} / \log n$, then
$\log \sigma_n = n \log n - n + O(\sqrt{n})$. -/
theorem sigmaSqrtErrorConjecture_of_primeFloorCountConjecture (h : PrimeFloorCountConjecture) :
    SigmaSqrtErrorConjecture := by
  rw [sigmaSqrtErrorConjecture_iff]
  have hcard := isBigO_card_primeFloorSet_of_primeFloorCountConjecture h
  have hmul : (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ) * Real.log n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) := by
    refine (hcard.mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log n) Filter.atTop)).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hcancel : (Real.sqrt n / Real.log n) * Real.log n = Real.sqrt n :=
      div_mul_cancel₀ (Real.sqrt n) hlog_pos.ne'
    rw [hcancel, one_mul]
  have hsum : (fun n : ℕ ↦ Real.sqrt n + (primeFloorSet n).card * Real.log n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.sqrt n) Filter.atTop).add hmul
  exact isBigO_log_sigma_sub_sqrt_add_card_mul_log.trans hsum

/-- Unconditional intermediate asymptotic estimate
$\log \sigma_n = n \log n - n + O(\sqrt{n} \log n)$ obtained from the trivial bound
$\mathrm{Card}\,\mathscr{A}_n \le \sqrt{n}$. -/
theorem isBigO_log_sigma_sub_sqrt_mul_log :
    (fun n : ℕ ↦ Real.log (sigma n) - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n * Real.log n) := by
  have hdom : (fun n : ℕ ↦ Real.sqrt n + (primeFloorSet n).card * Real.log n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n * Real.log n) := by
    refine Asymptotics.IsBigO.of_bound (1 / Real.log 2 + 1) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hlog_pos : 0 < Real.log n := hlog2_pos.trans_le hlog_ge
    have hcard_le : ((primeFloorSet n).card : ℝ) ≤ Real.sqrt n := by
      rw [card_primeFloorSet_eq_card_filter]
      have hsub : ((Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime).card
          ≤ ⌊Real.sqrt n⌋₊ := by
        refine (Finset.card_filter_le _ _).trans ?_
        simp
      have hcast : (((Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter
          fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime).card : ℝ) ≤ (⌊Real.sqrt n⌋₊ : ℝ) := by
        exact_mod_cast hsub
      exact hcast.trans (Nat.floor_le (Real.sqrt_nonneg n))
    have h1 : Real.sqrt n ≤ (1 / Real.log 2) * (Real.sqrt n * Real.log n) := by
      have hone_le : 1 ≤ (1 / Real.log 2) * Real.log n := by
        rw [one_div_mul_eq_div, one_le_div hlog2_pos]
        exact hlog_ge
      nlinarith [Real.sqrt_nonneg n]
    have h2 : ((primeFloorSet n).card : ℝ) * Real.log n ≤ Real.sqrt n * Real.log n :=
      mul_le_mul_of_nonneg_right hcard_le hlog_pos.le
    have hlhs_nn : 0 ≤ Real.sqrt n + ((primeFloorSet n).card : ℝ) * Real.log n := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt n * Real.log n := by positivity
    rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
    linarith
  exact isBigO_log_sigma_sub_sqrt_add_card_mul_log.trans hdom

/-! ### Unconditional Estimate of $\mathrm{Card}\,\mathscr{A}_n$ and Main $\log \sigma_n$ Formula -/

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have hinv : Real.log (2⁻¹ : ℝ) ≤ 2⁻¹ - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_inv] at hinv
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma card_primeFloorSet_le_of_param {C : ℝ} (hC_pos : 0 < C)
    (hpi : ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x))
    {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht1 : 1 ≤ t) :
    ((primeFloorSet n).card : ℝ) ≤
      Real.sqrt n / t + 4 * C * (Real.sqrt n * t / Real.log n) := by
  classical
  rw [card_primeFloorSet_eq_card_filter]
  let f : ℕ → ℕ := fun k ↦ ⌊(n : ℝ) / k + 1⌋₊
  let T : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt n⌋₊).filter fun k : ℕ ↦ (f k).Prime
  let T₁ : Finset ℕ := T.filter fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n / t
  let T₂ : Finset ℕ := T.filter fun k : ℕ ↦ ¬(k : ℝ) ≤ Real.sqrt n / t
  have hsplit_card : T.card = T₁.card + T₂.card :=
    (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n / t)).symm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_two : 2 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    linarith
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have ht_pos : 0 < t := by linarith
  have hlog_ge1 : 1 ≤ Real.log n :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) hn4)
  have hlog_pos : 0 < Real.log n := by linarith
  -- Bound on T₁: `1 ≤ k ≤ √n / t`
  have hT₁_le : (T₁.card : ℝ) ≤ Real.sqrt n / t := by
    have hsub : T₁ ⊆ Finset.Icc 1 ⌊Real.sqrt n / t⌋₊ := by
      intro k hk
      simp only [T₁, T, Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨hk.1.1.1, (Nat.le_floor_iff (by positivity)).mpr hk.2⟩
    have hcard_nat : T₁.card ≤ ⌊Real.sqrt n / t⌋₊ := by
      refine (Finset.card_le_card hsub).trans ?_
      simp
    have hcast : (T₁.card : ℝ) ≤ (⌊Real.sqrt n / t⌋₊ : ℝ) := by exact_mod_cast hcard_nat
    exact hcast.trans (Nat.floor_le (by positivity))
  -- Bound on T₂: `√n / t < k ≤ √n`, injected into primes `≤ √n * t + 1`
  have hT₂_le : (T₂.card : ℝ) ≤ 4 * C * (Real.sqrt n * t / Real.log n) := by
    have hinj : Set.InjOn f (↑T₂ : Set ℕ) := by
      refine (injOn_natFloor_div_add_one n).mono fun k hk ↦ ?_
      rw [Finset.mem_coe] at hk
      have hk_icc := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      rw [Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg n)] at hk_icc
      exact hk_icc
    have himg_sub : T₂.image f ⊆ Nat.primesLE ⌊Real.sqrt n * t + 1⌋₊ := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      simp only [T₂, T, Finset.mem_filter, Finset.mem_Icc, not_le] at hk
      obtain ⟨⟨⟨hk1, _⟩, hprime⟩, hk_gt⟩ := hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hdiv_lt : (n : ℝ) / k < Real.sqrt n * t := by
        rw [div_lt_iff₀ hk_pos]
        have hmul := (div_lt_iff₀ ht_pos).mp hk_gt
        have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
        nlinarith
      have hfk_le : (f k : ℝ) ≤ Real.sqrt n * t + 1 := by
        have hfl : (f k : ℝ) ≤ (n : ℝ) / k + 1 := Nat.floor_le (by positivity)
        linarith
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hfk_le, hprime⟩
    have hT₂_pi_nat : T₂.card ≤ Nat.primeCounting ⌊Real.sqrt n * t + 1⌋₊ := by
      rw [← Finset.card_image_of_injOn hinj, ← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card himg_sub
    have hT₂_pi : (T₂.card : ℝ) ≤ (Nat.primeCounting ⌊Real.sqrt n * t + 1⌋₊ : ℝ) := by
      exact_mod_cast hT₂_pi_nat
    let x : ℝ := Real.sqrt n * t + 1
    have hst_ge2 : 2 ≤ Real.sqrt n * t := by nlinarith
    have hx_ge2 : 2 ≤ x := by change 2 ≤ Real.sqrt n * t + 1; linarith
    have hx_le : x ≤ 2 * (Real.sqrt n * t) := by change Real.sqrt n * t + 1 ≤ _; linarith
    have hlog_x_ge : (1 / 2 : ℝ) * Real.log n ≤ Real.log x := by
      have hls : (1 / 2 : ℝ) * Real.log n = Real.log (Real.sqrt n) := by
        rw [Real.log_sqrt hn_pos.le]
        ring
      rw [hls]
      exact Real.log_le_log hsqrt_pos (by change Real.sqrt n ≤ Real.sqrt n * t + 1; nlinarith)
    calc
      (T₂.card : ℝ)
        ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := hT₂_pi
      _ ≤ C * (x / Real.log x) := hpi x hx_ge2
      _ ≤ C * ((2 * (Real.sqrt n * t)) / ((1 / 2 : ℝ) * Real.log n)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hx_le (by positivity) hlog_x_ge) hC_pos.le
      _ = 4 * C * (Real.sqrt n * t / Real.log n) := by
          field_simp [hlog_pos.ne']
          ring
  change (T.card : ℝ) ≤ _
  rw [hsplit_card, Nat.cast_add]
  linarith

/-- Unconditional upper bound $\mathrm{Card}\,\mathscr{A}_n = O\left(\sqrt{n / \log n}\right)$ as
$n \to \infty$. -/
theorem isBigO_card_primeFloorSet_atTop :
    (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log n)) := by
  obtain ⟨C, hC_pos, hpi⟩ := exists_primeCounting_le_mul_div_log
  refine Asymptotics.IsBigO.of_bound (1 + 4 * C) ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_ge1 : 1 ≤ Real.log n :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) hn4)
  have hlog_pos : 0 < Real.log n := by linarith
  let t : ℝ := Real.sqrt (Real.log n)
  have ht1 : 1 ≤ t := by
    rw [Real.le_sqrt zero_le_one hlog_pos.le]
    linarith
  have ht_pos : 0 < t := by linarith
  have hparam := card_primeFloorSet_le_of_param hC_pos hpi hn ht1
  have hterm1 : Real.sqrt n / t = Real.sqrt ((n : ℝ) / Real.log n) :=
    (Real.sqrt_div (Nat.cast_nonneg n) (Real.log n)).symm
  have hterm2 : Real.sqrt n * t / Real.log n = Real.sqrt ((n : ℝ) / Real.log n) := by
    have hsq : t * t = Real.log n := Real.mul_self_sqrt hlog_pos.le
    rw [← hterm1, ← hsq]
    field_simp [ht_pos.ne']
  rw [hterm1, hterm2] at hparam
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sqrt_nonneg ((n : ℝ) / Real.log n)]

/-- Asymptotic expansion $\log \sigma_n = n \log n - n + O\left(\sqrt{n \log n}\right)$ as
$n \to \infty$. -/
theorem isBigO_log_sigma_sub_atTop :
    (fun n : ℕ ↦ Real.log (sigma n) - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log n)) := by
  have hsqrt_dom : (fun n : ℕ ↦ Real.sqrt n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log n)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_ge1 : 1 ≤ Real.log n :=
      one_le_log_four.trans (Real.log_le_log (by norm_num) hn4)
    have hle : Real.sqrt n ≤ Real.sqrt ((n : ℝ) * Real.log n) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg n) hlog_ge1)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact hle
  have hcard_mul_dom : (fun n : ℕ ↦ ((primeFloorSet n).card : ℝ) * Real.log n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log n)) := by
    refine (isBigO_card_primeFloorSet_atTop.mul
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log n) Filter.atTop)).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hsqrt_log_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
    have hid : Real.sqrt ((n : ℝ) / Real.log n) * Real.log n =
        Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [Real.sqrt_div (Nat.cast_nonneg n) (Real.log n),
        Real.sqrt_mul (Nat.cast_nonneg n) (Real.log n)]
      have hsq : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
        Real.mul_self_sqrt hlog_pos.le
      field_simp [hsqrt_log_pos.ne']
      linarith
    rw [hid, one_mul]
  exact isBigO_log_sigma_sub_sqrt_add_card_mul_log.trans (hsqrt_dom.add hcard_mul_dom)

end Papers.arxiv_2207_07957

end
