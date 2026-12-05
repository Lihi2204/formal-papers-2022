module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_06486.Defs
public import Papers.arxiv_2207_06486.ThreeHooks

import PaperLib.Combinatorics.Partition.ColoredAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.NatDivisors

/-!
# Three-Divisible Hook-Length Meinardus Asymptotics and Multi-Curve PMF Approximation

This module formalizes Lemma 2.11, the remarks in Sections 1 and 2.2, and Theorem 1.4 of
Lang–Wan–Xu (`arXiv:2207.06486v2`, `hooklengthdistributionsv2.tex`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers, using only standard Lean axioms.

## Main declarations

- Meinardus asymptotic along the $3$-hook support:
  `meinardusT3MainTerm`, `threeHookSupportFilter`, `neBot_threeHookSupportFilter`,
  `lem_meinardus_t3`.
- Character-sum parity, even asymptotic density, and divisor-count split:
  `odd_threeCoreCharSum_iff`, `tendsto_odd_threeCoreCharSum_density`,
  `tendsto_even_threeCoreCharSum_density`,
  `threeCoreCharSum_eq_card_divisors_of_mod_three_split`,
  `exists_mod_three_split_and_threeCoreCharSum_eq_card_divisors`.
- Continuous multi-curve approximation for $f_{3; n}$:
  `h3Approx`, `threeCoreScalar`, `intro_thm_pmf_converge_t3_a_charSum`,
  `intro_thm_pmf_converge_t3_a`, `intro_thm_pmf_converge_t3_a_bounded`,
  `intro_thm_pmf_converge_t3_b_exp`, `intro_thm_pmf_converge_t3_b`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex` (`arXiv:2207.06486v2`):
- `\label{lem:meinardus_t3}` (line 565): `meinardusT3MainTerm`, `threeHookSupportFilter`,
  `neBot_threeHookSupportFilter`, `lem_meinardus_t3`.
- Remark (line 573): `odd_threeCoreCharSum_iff`, `tendsto_odd_threeCoreCharSum_density`,
  `tendsto_even_threeCoreCharSum_density`,
  `threeCoreCharSum_eq_card_divisors_of_mod_three_split`,
  `exists_mod_three_split_and_threeCoreCharSum_eq_card_divisors`.
- `\label{intro_thm:pmf_converge_t3}` (lines 343–353) and Remark (line 362):
  `h3Approx`, `threeCoreScalar`, `intro_thm_pmf_converge_t3_a_charSum`,
  `intro_thm_pmf_converge_t3_a`, `intro_thm_pmf_converge_t3_a_bounded`,
  `intro_thm_pmf_converge_t3_b_exp`, `intro_thm_pmf_converge_t3_b`.
-/

public section

open Filter Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2207_06486

/-! ### Meinardus asymptotic along the $3$-hook support -/

/-- Meinardus–Hardy–Ramanujan scalar main term approximating $p_3(m, n) / (c(n - 3m)\, p(n))$:
$$\frac{n\sqrt{3}\exp(\pi\sqrt{2/3}\,(\sqrt{3m} - \sqrt{n}))}{2^{3/2} m^{3/2}}.$$ -/
noncomputable def meinardusT3MainTerm (m n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt 3 *
      Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
        (Real.sqrt (3 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
    ((2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ))

theorem meinardusT3MainTerm_def :
    meinardusT3MainTerm = fun m n : ℕ ↦
      (n : ℝ) * Real.sqrt 3 *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (3 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
        ((2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) := by rfl

@[simp, grind =] theorem meinardusT3MainTerm_apply (m n : ℕ) :
    meinardusT3MainTerm m n =
      (n : ℝ) * Real.sqrt 3 *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (3 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
        ((2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) := by rfl

/-- Filter on $n \in \mathbb{N}$ tending to $+\infty$ along integers satisfying $3m \le n$ and
$c(n - 3m) \ne 0$. -/
def threeHookSupportFilter (m : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | 3 * m ≤ n ∧ threeCoreCharSum (n - 3 * m) ≠ 0}

theorem threeHookSupportFilter_def :
    threeHookSupportFilter = fun m : ℕ ↦
      Filter.atTop ⊓
        Filter.principal {n : ℕ | 3 * m ≤ n ∧ threeCoreCharSum (n - 3 * m) ≠ 0} := by rfl

@[simp, grind =] theorem threeHookSupportFilter_apply (m : ℕ) :
    threeHookSupportFilter m =
      Filter.atTop ⊓
        Filter.principal {n : ℕ | 3 * m ≤ n ∧ threeCoreCharSum (n - 3 * m) ≠ 0} := by rfl

/-- For every $m \in \mathbb{N}$, `threeHookSupportFilter m` is nontrivial (`NeBot`). -/
theorem neBot_threeHookSupportFilter (m : ℕ) : Filter.NeBot (threeHookSupportFilter m) := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hemp : ∅ ∈ threeHookSupportFilter m := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
  rw [threeHookSupportFilter_apply, Filter.mem_inf_principal] at hemp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hemp
  let k : ℕ := 3 * N ^ 2 + 2 * N
  have hodd : Odd (Nat.Partition.numPCorePartitions 3 k) :=
    (Nat.Partition.odd_numPCorePartitions_three_iff k).mpr ⟨3 * N + 1, by dsimp [k]; ring⟩
  have hchar_ne : threeCoreCharSum (3 * m + k - 3 * m) ≠ 0 := by
    rw [show 3 * m + k - 3 * m = k by omega, ne_eq, threeCoreCharSum_eq_zero_iff]
    exact fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
  exact hN (3 * m + k) (by dsimp [k]; nlinarith) ⟨by omega, hchar_ne⟩

private lemma coloredPartitionMainTerm_three_div_hardyRamanujan {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    Combinatorics.coloredPartitionMainTerm 3 m / Nat.Partition.hardyRamanujanMainTerm n =
      meinardusT3MainTerm m n := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Combinatorics.coloredPartitionMainTerm_three, Nat.Partition.hardyRamanujanMainTerm_def,
    meinardusT3MainTerm_apply]
  have hexp :
      Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ))) /
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) =
        Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
          (Real.sqrt (3 * (m : ℝ)) - Real.sqrt (n : ℝ))) := by
    rw [← Real.exp_sub, mul_sub, mul_assoc Real.pi, mul_assoc Real.pi,
      ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num),
      show (2 / 3 : ℝ) * (3 * (m : ℝ)) = 2 * (m : ℝ) by ring,
      show (2 / 3 : ℝ) * (n : ℝ) = 2 * (n : ℝ) / 3 by ring]
  have h2pow : (2 : ℝ) ^ (7 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * 4 := by
    rw [show (7 / 2 : ℝ) = 3 / 2 + 2 by norm_num, Real.rpow_add two_pos]; norm_num
  have hfac :
      (1 / ((2 : ℝ) ^ (7 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ))) * (4 * Real.sqrt 3 * (n : ℝ)) =
        (n : ℝ) * Real.sqrt 3 / ((2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [h2pow]
    field_simp [show (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 by positivity,
      show (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 by positivity]
  rw [div_div_eq_mul_div, mul_right_comm _ (Real.exp _) _,
    mul_div_assoc (1 / _ * _), hfac, hexp]; ring

/-- Asymptotic formula for $p_3(m, n) / p(n)$ along `threeHookSupportFilter m` with relative
error $\widetilde{\beta}_3(m) = O_\varepsilon(m^{-1/4 + \varepsilon})$. -/
theorem lem_meinardus_t3 :
    ∃ βTilde₃ : ℕ → ℝ,
      (∀ ε : ℝ, 0 < ε →
        βTilde₃ =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 4 : ℝ) + ε))) ∧
      ∀ m : ℕ, 1 ≤ m →
        (fun n : ℕ ↦
          (Nat.Partition.numPartitionsWithHookDivCount 3 m n : ℝ) /
            (Fintype.card n.Partition : ℝ)) ~[threeHookSupportFilter m]
          (fun n : ℕ ↦
            meinardusT3MainTerm m n * (threeCoreCharSum (n - 3 * m) : ℝ) *
              (1 + βTilde₃ m)) := by
  obtain ⟨β, hβ_eq, hβ_O⟩ :=
    Combinatorics.exists_relError_weightedPartitionCount_const (by decide : 1 ≤ 3)
  refine ⟨β, fun ε hε ↦ Combinatorics.isBigO_relError_rpow_neg_quarter_add hβ_O hε.le,
    fun m hm ↦ ?_⟩
  let c : ℝ := Combinatorics.coloredPartitionMainTerm 3 m * (1 + β m)
  have hc_eq : (threeColoredCount m : ℝ) = c := by rw [threeColoredCount_apply]; exact hβ_eq m hm
  have hinv := (Nat.Partition.isEquivalent_card_partition.mono
    (inf_le_left : threeHookSupportFilter m ≤ Filter.atTop)).inv
  have hmul := (Asymptotics.IsEquivalent.refl (l := threeHookSupportFilter m)
    (u := fun n : ℕ ↦ c * (threeCoreCharSum (n - 3 * m) : ℝ))).mul hinv
  have hev : ∀ᶠ n in threeHookSupportFilter m, 1 ≤ n ∧ 3 * m ≤ n :=
    (Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)).and
      (Filter.Eventually.filter_mono inf_le_right
        (Filter.eventually_principal.mpr fun _ h ↦ h.1))
  refine (hmul.congr_left ?_).congr_right ?_
  · filter_upwards [hev] with n ⟨_, hmn⟩
    dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [prop_explicit_coefficients_t_3_nat, ite_eq_left hmn, Nat.cast_mul, hc_eq,
      ← Int.cast_natCast (Nat.Partition.numPCorePartitions 3 (n - 3 * m)),
      natCast_numPCorePartitions_three_eq_threeCoreCharSum, div_eq_mul_inv]
  · filter_upwards [hev] with n ⟨hn1, _⟩
    dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [← coloredPartitionMainTerm_three_div_hardyRamanujan hm hn1]; dsimp only [c]; ring

/-! ### Character-sum parity, even density, and divisor-count split -/

/-- The Legendre character sum `threeCoreCharSum k` is odd if and only if $3k + 1$ is a square. -/
theorem odd_threeCoreCharSum_iff (k : ℕ) :
    Odd (threeCoreCharSum k) ↔ IsSquare (3 * k + 1) := by
  rw [← natCast_numPCorePartitions_three_eq_threeCoreCharSum, Int.odd_natCast,
    Nat.Partition.odd_numPCorePartitions_three_iff]

/-- The asymptotic density of indices $k < N$ for which `threeCoreCharSum k` is odd is $0$. -/
theorem tendsto_odd_threeCoreCharSum_density :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter fun k ↦ Odd (threeCoreCharSum k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt 3 / Real.sqrt (N : ℝ) + 1 / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop hsqrt).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hinj : ((Finset.range N).filter fun k ↦ Odd (threeCoreCharSum k)).card ≤
      (Finset.range (Nat.sqrt (3 * N) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ Nat.sqrt (3 * k + 1)) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (by omega))))
    · rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      obtain ⟨a, ha⟩ := (odd_threeCoreCharSum_iff k₁).mp hk₁.2
      obtain ⟨b, hb⟩ := (odd_threeCoreCharSum_iff k₂).mp hk₂.2
      have hs1 : Nat.sqrt (3 * k₁ + 1) = a := by rw [ha, ← sq, Nat.sqrt_eq']
      have hs2 : Nat.sqrt (3 * k₂ + 1) = b := by rw [hb, ← sq, Nat.sqrt_eq']
      dsimp only at heq
      have h3k : 3 * k₁ + 1 = 3 * k₂ + 1 := by rw [ha, hb, hs1.symm.trans (heq.trans hs2)]
      omega
  have hcard_le : (((Finset.range N).filter fun k ↦ Odd (threeCoreCharSum k)).card : ℝ) ≤
      (Nat.sqrt (3 * N) : ℝ) + 1 := by rw [Finset.card_range] at hinj; exact_mod_cast hinj
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrt_le : (Nat.sqrt (3 * N) : ℝ) ≤ Real.sqrt 3 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (3 * N))
  have hnum_le : (((Finset.range N).filter fun k ↦ Odd (threeCoreCharSum k)).card : ℝ) ≤
      Real.sqrt 3 * Real.sqrt (N : ℝ) + 1 := by linarith
  refine (div_le_div_of_nonneg_right hnum_le hN_pos.le).trans_eq ?_
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
  field_simp [hN_pos.ne', hsqrtN_pos.ne']; linear_combination Real.sqrt 3 * hsq

/-- Almost all scalars $c(k)$ are even: the proportion of $k < N$ with `Even (threeCoreCharSum k)`
converges to $1$ as $N \to \infty$. -/
theorem tendsto_even_threeCoreCharSum_density :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter fun k ↦ Even (threeCoreCharSum k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto
      (fun N : ℕ ↦ 1 -
        (((Finset.range N).filter fun k ↦ Odd (threeCoreCharSum k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_odd_threeCoreCharSum_density
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range N)
    (p := fun k ↦ Odd (threeCoreCharSum k))
  have hfil : ((Finset.range N).filter fun k ↦ ¬ Odd (threeCoreCharSum k)) =
      (Finset.range N).filter fun k ↦ Even (threeCoreCharSum k) := by
    ext k; simp only [Finset.mem_filter, Int.not_odd_iff_even]
  rw [hfil, Finset.card_range] at hpart
  have hreal : (((Finset.range N).filter fun k ↦ Odd (threeCoreCharSum k)).card : ℝ) +
      (((Finset.range N).filter fun k ↦ Even (threeCoreCharSum k)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hpart
  field_simp [hN_ne]; linarith

private def legendreThreeDivSum (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, legendreSym 3 d

private lemma legendreThreeDivSum_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    legendreThreeDivSum (m * n) = legendreThreeDivSum m * legendreThreeDivSum n := by
  rw [legendreThreeDivSum, legendreThreeDivSum, legendreThreeDivSum, Nat.Coprime.divisors_mul hmn,
    Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, legendreSym 3 ↑(x.1.1 * x.1.2)) = _
  rw [Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p : ℕ × ℕ ↦ legendreSym 3 ↑(p.1 * p.2)),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by dsimp only; rw [Nat.cast_mul, legendreSym.mul]

private lemma legendreThreeDivSum_eq_one_of_mod_three_two {r : ℕ} (hr : 1 ≤ r)
    (hp : ∀ p : ℕ, p.Prime → p ∣ r → p % 3 = 2) :
    legendreThreeDivSum (r ^ 2) = 1 := by
  rw [Nat.multiplicative_factorization legendreThreeDivSum
    (fun _ _ ↦ legendreThreeDivSum_mul_of_coprime) (by simp [legendreThreeDivSum])
    (pow_ne_zero 2 (by omega : r ≠ 0)), Finsupp.prod]
  refine Finset.prod_eq_one fun p hp_mem ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hp_mem)
  have hp2 := hp p hp_prime
    (hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors (Nat.support_factorization _ ▸ hp_mem)))
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, legendreThreeDivSum,
    Nat.sum_divisors_prime_pow hp_prime]
  have hpow (i : ℕ) : legendreSym 3 ((p ^ i : ℕ) : ℤ) = (-1 : ℤ) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hpm : legendreSym 3 (p : ℤ) = (-1 : ℤ) := by
        rw [legendreSym.mod 3 (p : ℤ), ← Int.natCast_mod, hp2]; decide
      rw [pow_succ, Nat.cast_mul, legendreSym.mul, ih, hpm, pow_succ]
  simp_rw [hpow]
  induction r.factorization p with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨e, rfl⟩, Even.neg_one_pow ⟨e + 1, by omega⟩]
    norm_num

private lemma legendreThreeDivSum_eq_card_of_mod_three_one {r : ℕ} (hr : 1 ≤ r)
    (hp : ∀ p : ℕ, p.Prime → p ∣ r → p % 3 = 1) :
    legendreThreeDivSum r = (r.divisors.card : ℤ) := by
  rw [legendreThreeDivSum]
  have h1 : ∀ d ∈ r.divisors, legendreSym 3 (d : ℤ) = 1 := fun d hd ↦ by
    have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h0 ↦ (by omega : r ≠ 0) (zero_dvd_iff.mp (h0 ▸ hd_dvd))
    have hmod : d % 3 = 1 := by
      rw [Nat.prod_primeFactors_pow_factorization hd0, Finset.prod_nat_mod]
      have hprod1 : ∏ p ∈ d.primeFactors, p ^ d.factorization p % 3 = 1 :=
        Finset.prod_eq_one fun p hp_mem ↦ by
          have hp1 := hp p (Nat.prime_of_mem_primeFactors hp_mem)
            ((Nat.dvd_of_mem_primeFactors hp_mem).trans hd_dvd)
          rw [Nat.pow_mod, hp1, one_pow, Nat.one_mod]
      rw [hprod1]
    rw [legendreSym.mod 3 (d : ℤ), ← Int.natCast_mod, hmod]; decide
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- When $3k + 1 = r_1^2 r_2$ with every prime factor of $r_1$ congruent to $2 \pmod{3}$ and
every prime factor of $r_2$ congruent to $1 \pmod{3}$, `threeCoreCharSum k` equals the number of
divisors of $r_2$. -/
theorem threeCoreCharSum_eq_card_divisors_of_mod_three_split {k r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hfac : 3 * k + 1 = r₁ ^ 2 * r₂)
    (hp₁ : ∀ p : ℕ, p.Prime → p ∣ r₁ → p % 3 = 2)
    (hp₂ : ∀ p : ℕ, p.Prime → p ∣ r₂ → p % 3 = 1) :
    threeCoreCharSum k = (r₂.divisors.card : ℤ) := by
  have hcop : Nat.Coprime (r₁ ^ 2) r₂ := Nat.coprime_of_dvd fun p hp_prime hp_r1 hp_r2 ↦ by
    have h1 := hp₁ p hp_prime (hp_prime.dvd_of_dvd_pow hp_r1)
    have h2 := hp₂ p hp_prime hp_r2
    omega
  rw [threeCoreCharSum_apply]
  change legendreThreeDivSum (3 * k + 1) = (r₂.divisors.card : ℤ)
  rw [hfac, legendreThreeDivSum_mul_of_coprime hcop,
    legendreThreeDivSum_eq_one_of_mod_three_two hr₁ hp₁,
    legendreThreeDivSum_eq_card_of_mod_three_one hr₂ hp₂, one_mul]

/-- Every $k \in \mathbb{N}$ with `threeCoreCharSum k ≠ 0` admits a factorization
$3k + 1 = r_1^2 r_2$ into prime factors congruent to $2$ and $1 \pmod{3}$ such that
`threeCoreCharSum k = (r₂.divisors.card : ℤ)`. -/
theorem exists_mod_three_split_and_threeCoreCharSum_eq_card_divisors {k : ℕ}
    (hk : threeCoreCharSum k ≠ 0) :
    ∃ r₁ r₂ : ℕ, 1 ≤ r₁ ∧ 1 ≤ r₂ ∧ 3 * k + 1 = r₁ ^ 2 * r₂ ∧
      (∀ p : ℕ, p.Prime → p ∣ r₁ → p % 3 = 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ r₂ → p % 3 = 1) ∧
      threeCoreCharSum k = (r₂.divisors.card : ℤ) := by
  have hev2 : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even ((3 * k + 1).factorization p) := fun p hp hp2 ↦ by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    exact hk ((threeCoreCharSum_eq_zero_iff k).mpr
      ((Nat.Partition.numPCorePartitions_three_eq_zero_iff k).mpr ⟨p, hp, hp2, hodd⟩))
  let P₂ := (3 * k + 1).primeFactors.filter fun p ↦ p % 3 = 2
  let P₁ := (3 * k + 1).primeFactors.filter fun p ↦ ¬ p % 3 = 2
  let r₁ : ℕ := ∏ p ∈ P₂, p ^ ((3 * k + 1).factorization p / 2)
  let r₂ : ℕ := ∏ p ∈ P₁, p ^ ((3 * k + 1).factorization p)
  have hr₁_pos : 1 ≤ r₁ := Finset.prod_pos fun p hp ↦ pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hr₂_pos : 1 ≤ r₂ := Finset.prod_pos fun p hp ↦ pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hr₁_sq : r₁ ^ 2 = ∏ p ∈ P₂, p ^ ((3 * k + 1).factorization p) := by
    dsimp [r₁]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp2⟩
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp
      (hev2 p (Nat.prime_of_mem_primeFactors hp_pf) hp2))]
  have hfac : 3 * k + 1 = r₁ ^ 2 * r₂ := by
    rw [hr₁_sq]; dsimp [r₂, P₂, P₁]
    rw [Finset.prod_filter_mul_prod_filter_not (3 * k + 1).primeFactors (fun p ↦ p % 3 = 2)
      (fun p ↦ p ^ (3 * k + 1).factorization p)]
    exact Nat.prod_primeFactors_pow_factorization (n := 3 * k + 1) (by omega)
  have hp₁ : ∀ p : ℕ, p.Prime → p ∣ r₁ → p % 3 = 2 := fun p hp_prime hp_dvd ↦ by
    rcases (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd with ⟨q, hq_mem, hpq⟩
    rcases Finset.mem_filter.mp hq_mem with ⟨hq_pf, hq2⟩
    have hp_eq := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq_pf)).mp
      (hp_prime.dvd_of_dvd_pow hpq)).resolve_left hp_prime.ne_one
    exact hp_eq ▸ hq2
  have hp₂ : ∀ p : ℕ, p.Prime → p ∣ r₂ → p % 3 = 1 := fun p hp_prime hp_dvd ↦ by
    rcases (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd with ⟨q, hq_mem, hpq⟩
    rcases Finset.mem_filter.mp hq_mem with ⟨hq_pf, hq_ne2⟩
    have hp_eq := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq_pf)).mp
      (hp_prime.dvd_of_dvd_pow hpq)).resolve_left hp_prime.ne_one
    have hp_dvd_3k1 : p ∣ 3 * k + 1 := hp_eq ▸ Nat.dvd_of_mem_primeFactors hq_pf
    have hp_ne3 : p ≠ 3 := fun h3 ↦ by subst h3; omega
    have hp_ne0 : p % 3 ≠ 0 := fun h0 ↦ hp_ne3
      (((Nat.dvd_prime hp_prime).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
    have hp_ne2 : p % 3 ≠ 2 := hp_eq ▸ hq_ne2
    omega
  exact ⟨r₁, r₂, hr₁_pos, hr₂_pos, hfac, hp₁, hp₂,
    threeCoreCharSum_eq_card_divisors_of_mod_three_split hr₁_pos hr₂_pos hfac hp₁ hp₂⟩

/-! ### Continuous multi-curve approximation $h_{3; n}(x)$ and limits -/

/-- Continuous curve $h_{3; n}(x)$ approximating the scalar-normalized nonzero values of
`scaledHookDivPMF 3 n x`. -/
noncomputable def h3Approx (n : ℕ) (x : ℝ) : ℝ :=
  3 * Real.sqrt 3 * (n : ℝ) ^ (3 / 2 : ℝ) *
      Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
        (Real.sqrt ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) - Real.sqrt (n : ℝ))) /
    (2 * Real.pi * ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) ^ (3 / 2 : ℝ))

theorem h3Approx_def :
    h3Approx = fun (n : ℕ) (x : ℝ) ↦
      3 * Real.sqrt 3 * (n : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) - Real.sqrt (n : ℝ))) /
        (2 * Real.pi * ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) ^ (3 / 2 : ℝ)) := by
  rfl

@[simp, grind =] theorem h3Approx_apply (n : ℕ) (x : ℝ) :
    h3Approx n x =
      3 * Real.sqrt 3 * (n : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) - Real.sqrt (n : ℝ))) /
        (2 * Real.pi * ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) ^ (3 / 2 : ℝ)) := by
  rfl

/-- Integer-valued $3$-core multiplicity scalar $\alpha(x, n) = c(n - 3 m)$ at lattice index
$m = \mathrm{scaledSupportIndex}(3, n, x)$. -/
noncomputable def threeCoreScalar (x : ℝ) (n : ℕ) : ℕ :=
  (threeCoreCharSum (n - 3 * scaledSupportIndex 3 n x)).toNat

theorem threeCoreScalar_def :
    threeCoreScalar = fun (x : ℝ) (n : ℕ) ↦
      (threeCoreCharSum (n - 3 * scaledSupportIndex 3 n x)).toNat := by rfl

@[simp, grind =] theorem threeCoreScalar_apply (x : ℝ) (n : ℕ) :
    threeCoreScalar x n = (threeCoreCharSum (n - 3 * scaledSupportIndex 3 n x)).toNat := by rfl

private lemma mul_sqrt_le_half_of_ceil_le {K : ℝ} {n : ℕ} (hn : Nat.ceil (4 * K ^ 2) ≤ n) :
    K * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
  have hceil : 4 * K ^ 2 ≤ (Nat.ceil (4 * K ^ 2) : ℝ) := Nat.le_ceil _
  have hn_ge : (Nat.ceil (4 * K ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2K_le : 2 * K ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]

private lemma h3Approx_eq_mul_meinardusT3MainTerm {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ scaledSupportDomain 3 n) (hm : 1 ≤ scaledSupportIndex 3 n x) :
    (Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n : ℝ)) / (((3 : ℕ) : ℝ) * Real.pi)) *
        meinardusT3MainTerm (scaledSupportIndex 3 n x) n =
      h3Approx n x := by
  let m := scaledSupportIndex 3 n x
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h3m_eq : 3 * (m : ℝ) = (n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x := by
    have hs := (scaledSupportIndex_spec hx).2
    rw [show (3 : ℝ) * (((3 : ℕ) : ℝ) - 1) * (n : ℝ) = 6 * (n : ℝ) by norm_num,
      Nat.cast_ofNat] at hs
    dsimp only [m]; rw [hs]; ring
  have h3m_pow : (3 * (m : ℝ)) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 * (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hm0.le,
      show (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]]
  have hsqrt_6n : Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n : ℝ)) =
      Real.sqrt 2 * Real.sqrt 3 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 3 * (((3 : ℕ) : ℝ) - 1) * (n : ℝ) = 2 * 3 * (n : ℝ) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (n : ℝ)]
  have h2_pow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hn_pow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn0]; norm_num
  have h3cast : (((3 : ℕ) : ℝ) * Real.pi) = 3 * Real.pi := by norm_num
  rw [meinardusT3MainTerm_apply, h3Approx_apply, ← h3m_eq, h3cast, hsqrt_6n, h2_pow, h3m_pow]
  change (Real.sqrt 2 * Real.sqrt 3 * (n : ℝ) ^ (1 / 2 : ℝ) / (3 * Real.pi)) *
      ((n : ℝ) * Real.sqrt 3 * Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
        (Real.sqrt (3 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
        (2 * Real.sqrt 2 * (m : ℝ) ^ (3 / 2 : ℝ))) =
    3 * Real.sqrt 3 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
      (Real.sqrt (3 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
      (2 * Real.pi * (3 * Real.sqrt 3 * (m : ℝ) ^ (3 / 2 : ℝ)))
  field_simp [show Real.sqrt 2 ≠ 0 by positivity, show Real.sqrt 3 ≠ 0 by positivity,
    Real.pi_pos.ne', show (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 by positivity]
  rw [Real.sq_sqrt (by norm_num), mul_assoc, hn_pow]

private lemma exists_bound_forall_ge_one {g f : ℕ → ℝ} (hf_pos : ∀ k : ℕ, 1 ≤ k → 0 < f k)
    (hO : g =O[Filter.atTop] f) : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → |g k| ≤ C * f k := by
  obtain ⟨C₀, _, hC₀⟩ := hO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC₀.bound
  let C : ℝ := C₀ + ∑ j ∈ Finset.Ico 1 (max N 1), |g j| / f j
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 (max N 1), |g j| / f j :=
    Finset.sum_nonneg fun j hj ↦ div_nonneg (abs_nonneg _) (hf_pos j (Finset.mem_Ico.mp hj).1).le
  refine ⟨C, by linarith, fun k hk1 ↦ ?_⟩
  by_cases hkN : N ≤ k
  · have hb := hN k hkN
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hf_pos k hk1).le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) (hf_pos k hk1).le)
  · have hk_mem : k ∈ Finset.Ico 1 (max N 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    have hs := Finset.single_le_sum (f := fun j ↦ |g j| / f j)
      (fun j hj ↦ div_nonneg (abs_nonneg _) (hf_pos j (Finset.mem_Ico.mp hj).1).le) hk_mem
    have hdiv : |g k| / f k ≤ C := by dsimp [C]; linarith
    exact (div_le_iff₀ (hf_pos k hk1)).mp hdiv

private lemma exists_pos_le_one_add_of_isBigO {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < 1 + β n)
    (hO : β =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c ≤ 1 + β n := by
  have htend : Filter.Tendsto β Filter.atTop (nhds 0) := hO.trans_tendsto
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num))
  let M := max N 2
  have hne : (Finset.Ico 1 M).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨min (1 / 2) ((Finset.Ico 1 M).inf' hne fun n ↦ 1 + β n),
    lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr fun n hn ↦
      hpos n (Finset.mem_Ico.mp hn).1), fun n hn1 ↦ ?_⟩
  by_cases hnM : M ≤ n
  · have hdist := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans
      (Finset.inf'_le (fun n ↦ 1 + β n) (Finset.mem_Ico.mpr ⟨hn1, by omega⟩))

private lemma exists_relError_h3Approx :
    ∃ β₃ : ℝ → ℕ → ℝ, ∃ C₀ > 0,
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, scaledHookDivPMF 3 n x ≠ 0 →
        1 ≤ scaledSupportIndex 3 n x →
        1 ≤ threeCoreScalar x n ∧
          scaledHookDivPMF 3 n x = (threeCoreScalar x n : ℝ) * h3Approx n x * (1 + β₃ x n) ∧
          |β₃ x n| ≤ C₀ * (3 * (scaledSupportIndex 3 n x : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨β_b, hβb_eq, hβb_O⟩ :=
    Combinatorics.exists_relError_weightedPartitionCount_const (by decide : 1 ≤ 3)
  obtain ⟨β_p, hβp_eq, hβp_O⟩ := Nat.Partition.exists_relError_card_partition
  have hrpow_pos : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < (k : ℝ) ^ (-(1 / 2 : ℝ)) := fun k hk ↦
    Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  obtain ⟨Cb, hCb_pos, hCb⟩ := exists_bound_forall_ge_one hrpow_pos hβb_O
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_bound_forall_ge_one hrpow_pos hβp_O
  have h1p_pos : ∀ n : ℕ, 1 ≤ n → 0 < 1 + β_p n := fun n hn ↦ by
    have hcard_pos : (0 : ℝ) < (Fintype.card n.Partition : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hβp_eq n hn] at hcard_pos
    exact pos_of_mul_pos_right hcard_pos (Nat.Partition.hardyRamanujanMainTerm_pos hn).le
  obtain ⟨cp, hcp_pos, hcp⟩ := exists_pos_le_one_add_of_isBigO h1p_pos hβp_O
  let β₃ : ℝ → ℕ → ℝ := fun x n ↦ (1 + β_b (scaledSupportIndex 3 n x)) / (1 + β_p n) - 1
  refine ⟨β₃, (Cb * Real.sqrt 3 + Cp) / cp, by positivity, fun n hn x hx_ne hm ↦ ?_⟩
  obtain ⟨hx_mem, hp_ne⟩ := (scaledHookDivPMF_ne_zero_iff (by decide : 2 ≤ 3) hn).mp hx_ne
  let m := scaledSupportIndex 3 n x
  have h3m_le : 3 * m ≤ n := by have := (scaledSupportIndex_spec hx_mem).1; omega
  have h1p_ne : 1 + β_p n ≠ 0 := (h1p_pos n hn).ne'
  have hp_eq : Nat.Partition.numPartitionsWithHookDivCount 3 m n =
      threeColoredCount m * Nat.Partition.numPCorePartitions 3 (n - 3 * m) := by
    rw [prop_explicit_coefficients_t_3_nat, ite_eq_left h3m_le]
  have hcore_ne : Nat.Partition.numPCorePartitions 3 (n - 3 * m) ≠ 0 := by
    rw [hp_eq, mul_ne_zero_iff] at hp_ne; exact hp_ne.2
  have hα_eq : threeCoreScalar x n = Nat.Partition.numPCorePartitions 3 (n - 3 * m) := by
    rw [threeCoreScalar_apply, ← natCast_numPCorePartitions_three_eq_threeCoreCharSum,
      Int.toNat_natCast]
  have hpmf_eq : scaledHookDivPMF 3 n x =
      (threeCoreScalar x n : ℝ) * h3Approx n x * (1 + β₃ x n) := by
    rw [scaledHookDivPMF_of_mem_scaledSupportDomain (by decide : 2 ≤ 3) hn hx_mem,
      hp_eq, Nat.cast_mul, ← hα_eq, threeColoredCount_apply, hβb_eq m hm, hβp_eq n hn,
      ← h3Approx_eq_mul_meinardusT3MainTerm hn hx_mem hm,
      ← coloredPartitionMainTerm_three_div_hardyRamanujan hm hn]
    have hM3 := (Combinatorics.coloredPartitionMainTerm_pos (by decide : 1 ≤ 3) hm).ne'
    have hHR := (Nat.Partition.hardyRamanujanMainTerm_pos hn).ne'
    dsimp only [β₃, m]; field_simp [h1p_ne, hM3, hHR]; ring
  refine ⟨by omega, hpmf_eq, ?_⟩
  have hβ_sub : β₃ x n = (β_b m - β_p n) / (1 + β_p n) := by
    dsimp only [β₃, m]; field_simp [h1p_ne]; ring
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h3m0 : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hn_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h3m0 (by exact_mod_cast h3m_le) (by norm_num)
  have hm_eq : (m : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 * (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hm0.le, ← mul_assoc,
      show Real.sqrt 3 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num, one_mul]
  have hnum_le : |β_b m - β_p n| ≤ (Cb * Real.sqrt 3 + Cp) * (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have h1 : Cp * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Cp * (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hn_le hCp_pos.le
    calc |β_b m - β_p n| ≤ |β_b m| + |β_p n| := abs_sub _ _
      _ ≤ Cb * (m : ℝ) ^ (-(1 / 2 : ℝ)) + Cp * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (hCb m hm) (hCp n hn)
      _ ≤ (Cb * Real.sqrt 3 + Cp) * (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [hm_eq]; linarith
  rw [hβ_sub, abs_div, abs_of_pos (h1p_pos n hn)]
  exact (div_le_div₀ (by positivity) hnum_le hcp_pos (hcp n hn)).trans_eq (by ring)

/-- Explicit character-sum form of the $t = 3$ multi-curve approximation on the interior support:
$f_{3; n}(x) = \mathrm{threeCoreScalar}(x, n) \cdot h_{3; n}(x) (1 + \beta_3(x, n))$ with
$1 \le \mathrm{threeCoreScalar}(x, n)$ and
$|\beta_3(x, n)| \le C (n - \frac{\sqrt{6n}}{\pi} x)^{-1/4 + \varepsilon}$. -/
theorem intro_thm_pmf_converge_t3_a_charSum :
    ∃ β₃ : ℝ → ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, scaledHookDivPMF 3 n x ≠ 0 →
        1 ≤ scaledSupportIndex 3 n x →
        1 ≤ threeCoreScalar x n ∧
          scaledHookDivPMF 3 n x = (threeCoreScalar x n : ℝ) * h3Approx n x * (1 + β₃ x n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        scaledHookDivPMF 3 n x ≠ 0 → 1 ≤ scaledSupportIndex 3 n x →
        |β₃ x n| ≤ C * ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨β₃, C₀, hC₀_pos, hspec⟩ := exists_relError_h3Approx
  refine ⟨β₃, fun n hn x hx_ne hm ↦ ⟨(hspec n hn x hx_ne hm).1, (hspec n hn x hx_ne hm).2.1⟩,
    fun ε hε ↦ ⟨C₀, hC₀_pos, fun n hn x hx_ne hm ↦ ?_⟩⟩
  obtain ⟨hx_mem, _⟩ := (scaledHookDivPMF_ne_zero_iff (by decide : 2 ≤ 3) hn).mp hx_ne
  have h3m_eq : 3 * (scaledSupportIndex 3 n x : ℝ) =
      (n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x := by
    have hs := (scaledSupportIndex_spec hx_mem).2
    rw [show (3 : ℝ) * (((3 : ℕ) : ℝ) - 1) * (n : ℝ) = 6 * (n : ℝ) by norm_num,
      Nat.cast_ofNat] at hs
    rw [hs]; ring
  have h1_le_3m : (1 : ℝ) ≤ 3 * (scaledSupportIndex 3 n x : ℝ) := by
    have : (1 : ℝ) ≤ (scaledSupportIndex 3 n x : ℝ) := by exact_mod_cast hm
    linarith
  calc |β₃ x n| ≤ C₀ * (3 * (scaledSupportIndex 3 n x : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        (hspec n hn x hx_ne hm).2.2
    _ ≤ C₀ * (3 * (scaledSupportIndex 3 n x : ℝ)) ^ (-(1 / 4 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1_le_3m (by linarith))
          hC₀_pos.le
    _ = C₀ * ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) ^ (-(1 / 4 : ℝ) + ε) := by
        rw [h3m_eq]

/-- Multi-curve approximation for $f_{3; n}$ on the interior support: there exist $\alpha(x, n)
\ge 1$ and $\beta_3(x, n)$ such that $f_{3; n}(x) = \alpha(x, n)\, h_{3; n}(x)(1 + \beta_3(x, n))$
with $|\beta_3(x, n)| \le C (n - \frac{\sqrt{6n}}{\pi} x)^{-1/4 + \varepsilon}$. -/
theorem intro_thm_pmf_converge_t3_a :
    ∃ α : ℝ → ℕ → ℕ, ∃ β₃ : ℝ → ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, scaledHookDivPMF 3 n x ≠ 0 →
        1 ≤ scaledSupportIndex 3 n x →
        1 ≤ α x n ∧
          scaledHookDivPMF 3 n x = (α x n : ℝ) * h3Approx n x * (1 + β₃ x n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        scaledHookDivPMF 3 n x ≠ 0 → 1 ≤ scaledSupportIndex 3 n x →
        |β₃ x n| ≤ C * ((n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x) ^ (-(1 / 4 : ℝ) + ε) :=
  ⟨threeCoreScalar, intro_thm_pmf_converge_t3_a_charSum⟩

/-- Bounded-$x$ form of the $t = 3$ multi-curve approximation matching $(n - x\sqrt{n})^{-1/4 +
\varepsilon}$ for all $n \ge N_0(B, \varepsilon)$ and $|x| \le B$ with $f_{3; n}(x) \ne 0$. -/
theorem intro_thm_pmf_converge_t3_a_bounded :
    ∃ α : ℝ → ℕ → ℕ, ∃ β₃ : ℝ → ℕ → ℝ,
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∃ N₀ : ℕ,
        ∀ n : ℕ, N₀ ≤ n → ∀ x : ℝ, |x| ≤ B → scaledHookDivPMF 3 n x ≠ 0 →
          1 ≤ α x n ∧
            scaledHookDivPMF 3 n x = (α x n : ℝ) * h3Approx n x * (1 + β₃ x n) ∧
            |β₃ x n| ≤ C * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨β₃, C₀, hC₀_pos, hspec⟩ := exists_relError_h3Approx
  refine ⟨threeCoreScalar, β₃, fun B hB ε hε ↦ ?_⟩
  let γ : ℝ := -(1 / 4 : ℝ) + ε
  let C : ℝ := C₀ * max ((4 : ℝ) ^ (-γ)) 1
  let K : ℝ := max B (Real.sqrt 6 / Real.pi * B)
  refine ⟨C, by positivity, Nat.ceil (4 * K ^ 2) + 6, fun n hnN x hxB hx_ne ↦ ?_⟩
  have hn6 : 6 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hK_sqrt := mul_sqrt_le_half_of_ceil_le (K := K) (by omega : Nat.ceil (4 * K ^ 2) ≤ n)
  have hB_sqrt : B * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hK_sqrt
  have h6B_sqrt : Real.sqrt (6 * (n : ℝ)) / Real.pi * B ≤ (n : ℝ) / 2 := by
    rw [show Real.sqrt (6 * (n : ℝ)) / Real.pi * B = (Real.sqrt 6 / Real.pi * B) *
      Real.sqrt (n : ℝ) by rw [Real.sqrt_mul (by norm_num)]; ring]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hK_sqrt
  obtain ⟨hx_mem, _⟩ := (scaledHookDivPMF_ne_zero_iff (by decide : 2 ≤ 3) hn1).mp hx_ne
  let m := scaledSupportIndex 3 n x
  have h3m_eq : 3 * (m : ℝ) = (n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x := by
    have hs := (scaledSupportIndex_spec hx_mem).2
    rw [show (3 : ℝ) * (((3 : ℕ) : ℝ) - 1) * (n : ℝ) = 6 * (n : ℝ) by norm_num,
      Nat.cast_ofNat] at hs
    dsimp only [m]; rw [hs]; ring
  have hx_mul_le : Real.sqrt (6 * (n : ℝ)) / Real.pi * x ≤ Real.sqrt (6 * (n : ℝ)) / Real.pi * B :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self x) hxB) (by positivity)
  have h3m_ge : (n : ℝ) / 2 ≤ 3 * (m : ℝ) := by linarith
  have hn_half_ge : (3 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  obtain ⟨hα_pos, hpmf_eq, hbeta_le⟩ := hspec n hn1 x hx_ne hm1
  refine ⟨hα_pos, hpmf_eq, ?_⟩
  have hx_sqrt_abs : |x * Real.sqrt (n : ℝ)| ≤ B * Real.sqrt (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hxB (Real.sqrt_nonneg _)
  have hnx_lo : (n : ℝ) / 2 ≤ (n : ℝ) - x * Real.sqrt (n : ℝ) := by
    linarith [(abs_le.mp hx_sqrt_abs).2]
  have hnx_hi : (n : ℝ) - x * Real.sqrt (n : ℝ) ≤ 4 * ((n : ℝ) / 2) := by
    linarith [(abs_le.mp hx_sqrt_abs).1]
  have hnx_pos : 0 < (n : ℝ) - x * Real.sqrt (n : ℝ) := by linarith
  have h3m_rpow : (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) / 2) ^ γ :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) h3m_ge (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [γ]; linarith))
  have hhalf_rpow : ((n : ℝ) / 2) ^ γ ≤ max ((4 : ℝ) ^ (-γ)) 1 *
      ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ γ := by
    by_cases hγ : γ ≤ 0
    · have h4 : (4 : ℝ) ^ γ * ((n : ℝ) / 2) ^ γ ≤ ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ γ := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith)]
        exact Real.rpow_le_rpow_of_nonpos hnx_pos hnx_hi hγ
      have hdiv4 : ((n : ℝ) / 2) ^ γ ≤ (4 : ℝ) ^ (-γ) * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ γ := by
        have h1 := mul_le_mul_of_nonneg_left h4
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (-γ)).le
        rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel,
          Real.rpow_zero, one_mul] at h1
      exact hdiv4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hnx_pos.le _))
    · exact (Real.rpow_le_rpow (by linarith) hnx_lo (le_of_not_ge hγ)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hnx_pos.le _) (le_max_right _ _))
  calc |β₃ x n| ≤ C₀ * (3 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := hbeta_le
    _ ≤ C₀ * ((n : ℝ) / 2) ^ γ := mul_le_mul_of_nonneg_left h3m_rpow hC₀_pos.le
    _ ≤ C₀ * (max ((4 : ℝ) ^ (-γ)) 1 * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ γ) :=
        mul_le_mul_of_nonneg_left hhalf_rpow hC₀_pos.le
    _ = C * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ (-(1 / 4 : ℝ) + ε) := by
        dsimp only [C, γ]; ring

/-- For every $x \in \mathbb{R}$, $h_{3; n}(x)$ converges to $\frac{3\sqrt{3}}{2\pi} e^{-x}$
as $n \to \infty$. -/
theorem intro_thm_pmf_converge_t3_b_exp (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ h3Approx n x) Filter.atTop
      (nhds (3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp (-x))) := by
  let ratio : ℕ → ℝ := fun n ↦ 1 - Real.sqrt 6 / Real.pi * x / Real.sqrt (n : ℝ)
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Filter.Tendsto ratio Filter.atTop (nhds 1) := by
    simpa only [ratio, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Real.sqrt 6 / Real.pi * x)).div_atTop hsqrt_atTop)
  have hpow_lim : Filter.Tendsto (fun n : ℕ ↦ (ratio n) ^ (-(3 / 2 : ℝ)))
      Filter.atTop (nhds 1) := by
    have hcont := Real.continuousAt_rpow_const 1 (-(3 / 2 : ℝ)) (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hratio
  have hden_lim : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (ratio n) + 1) Filter.atTop (nhds 2) := by
    have hlim :=
      ((Real.continuous_sqrt.tendsto 1).comp hratio).add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Function.comp_def, Real.sqrt_one, one_add_one_eq_two] using hlim
  have hexp_arg : Filter.Tendsto (fun n : ℕ ↦ -(2 * x) / (Real.sqrt (ratio n) + 1))
      Filter.atTop (nhds (-x)) := by
    have hlim := (tendsto_const_nhds (x := -(2 * x))).div hden_lim (by norm_num : (2 : ℝ) ≠ 0)
    change Filter.Tendsto (fun n ↦ -(2 * x) / (Real.sqrt (ratio n) + 1))
      Filter.atTop (nhds (-(2 * x) / 2)) at hlim
    simpa only [show -(2 * x) / 2 = -x by ring] using hlim
  have hprod_lim : Filter.Tendsto
      (fun n : ℕ ↦
        (3 * Real.sqrt 3 / (2 * Real.pi)) *
          ((ratio n) ^ (-(3 / 2 : ℝ)) * Real.exp (-(2 * x) / (Real.sqrt (ratio n) + 1))))
      Filter.atTop (nhds (3 * Real.sqrt 3 / (2 * Real.pi) * Real.exp (-x))) := by
    have hlim := (tendsto_const_nhds (x := 3 * Real.sqrt 3 / (2 * Real.pi))).mul
      (hpow_lim.mul ((Real.continuous_exp.tendsto (-x)).comp hexp_arg))
    simpa only [Function.comp_def, one_mul] using hlim
  refine hprod_lim.congr' ?_
  let K : ℝ := Real.sqrt 6 / Real.pi * |x|
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * K ^ 2) + 4)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hK_sqrt := mul_sqrt_le_half_of_ceil_le (K := K) (by omega : Nat.ceil (4 * K ^ 2) ≤ n)
  have hterm_abs : |Real.sqrt (6 * (n : ℝ)) / Real.pi * x| ≤ (n : ℝ) / 2 := by
    have heq : |Real.sqrt (6 * (n : ℝ)) / Real.pi * x| = K * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), abs_mul, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)),
        abs_of_pos Real.pi_pos]
      dsimp only [K]; ring
    rw [heq]; exact hK_sqrt
  let A : ℝ := (n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x
  have hA_pos : 0 < A := by dsimp [A]; linarith [(abs_le.mp hterm_abs).2]
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hratio_eq : ratio n = A / (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    dsimp only [ratio, A]; rw [Real.sqrt_mul (by norm_num)]
    field_simp [hn_pos.ne', hsqrt_n_pos.ne', Real.pi_pos.ne']
    linear_combination Real.sqrt 6 * x * hsq
  have hpow_eq : (ratio n) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (3 / 2 : ℝ) / A ^ (3 / 2 : ℝ) := by
    rw [hratio_eq, Real.rpow_neg (div_nonneg hA_pos.le hn_pos.le),
      Real.div_rpow hA_pos.le hn_pos.le, inv_div]
  have hexp_eq : -(2 * x) / (Real.sqrt (ratio n) + 1) =
      Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt A - Real.sqrt (n : ℝ)) := by
    have hsum_pos : 0 < Real.sqrt A + Real.sqrt (n : ℝ) := by positivity
    have hdiff_mul : (Real.sqrt A - Real.sqrt (n : ℝ)) * (Real.sqrt A + Real.sqrt (n : ℝ)) =
        -(Real.sqrt (6 * (n : ℝ)) / Real.pi * x) := by
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
      have hsqN : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp [A] at hsqA; linarith
    have hdiff_div := eq_div_of_mul_eq hsum_pos.ne' hdiff_mul
    have h236 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hlhs : -(2 * x) / (Real.sqrt (ratio n) + 1) =
        -(2 * x) * Real.sqrt (n : ℝ) / (Real.sqrt A + Real.sqrt (n : ℝ)) := by
      rw [hratio_eq, Real.sqrt_div hA_pos.le]; field_simp [hsqrt_n_pos.ne', hsum_pos.ne']
    have hrhs : Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt A - Real.sqrt (n : ℝ)) =
        -(2 * x) * Real.sqrt (n : ℝ) / (Real.sqrt A + Real.sqrt (n : ℝ)) := by
      rw [hdiff_div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      calc Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (-(Real.sqrt 6 * Real.sqrt (n : ℝ) / Real.pi * x) / (Real.sqrt A + Real.sqrt (n : ℝ)))
          = -((Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6) * x * Real.sqrt (n : ℝ)) /
              (Real.sqrt A + Real.sqrt (n : ℝ)) := by field_simp [Real.pi_pos.ne', hsum_pos.ne']
        _ = -(2 * x) * Real.sqrt (n : ℝ) / (Real.sqrt A + Real.sqrt (n : ℝ)) := by rw [h236]; ring
    exact hlhs.trans hrhs.symm
  rw [h3Approx_apply, show (n : ℝ) - Real.sqrt (6 * (n : ℝ)) / Real.pi * x = A from rfl,
    hpow_eq, hexp_eq]
  field_simp [Real.pi_pos.ne', show A ^ (3 / 2 : ℝ) ≠ 0 by positivity]

/-- For every $x \ge 0$, $h_{3; n}(x)$ converges to $\frac{3\sqrt{3}}{2\pi} g_3(x)$ as
$n \to \infty$. -/
theorem intro_thm_pmf_converge_t3_b (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ ↦ h3Approx n x) Filter.atTop
      (nhds (3 * Real.sqrt 3 / (2 * Real.pi) * limitingGammaPDF 3 x)) := by
  rw [limitingGammaPDF_three_of_nonneg hx]
  exact intro_thm_pmf_converge_t3_b_exp x

end Papers.arxiv_2207_06486

end
