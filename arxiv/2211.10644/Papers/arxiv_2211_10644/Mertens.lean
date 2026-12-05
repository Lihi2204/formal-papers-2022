module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Robu, "A Generalisation of Euler
   Totient Function", arXiv:2211.10644v1, https://arxiv.org/abs/2211.10644v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.EulerProduct.MertensProduct
public import Papers.arxiv_2211_10644.Defs
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Mertens Estimates, Generalized Euler Products, and Abel Summation

This module establishes the analytic number theory prerequisites used in Vlad Robu's
*A Generalisation of Euler's Totient Function* (`arXiv:2211.10644`), all proved under standard
Lean axioms:

* classical Mertens' third theorem in `Asymptotics.IsEquivalent` form;
* large-prime factor counting bounds and the classical lower bound for Euler's totient function
  $\varphi(n)$;
* convergence of the generalized Euler product
  $\mathcal{G}_d = \prod_{p > d} (1 - d / p)(1 - 1 / p)^{-d}$, positivity of $\mathcal{G}_d$, and
  the generalized Mertens third theorem for $\prod_{d < p \le x} (1 - d / p)$;
* Abel summation from natural density of rational prime sets to the prime reciprocal summatory
  function $\sum_{p \le x,\, p \in A} 1 / p$;
* convergence of the restricted Euler product over a subset $A$ of primes and the uniform
  logarithmic-defect lower bound for $\prod_{d < p \le x,\, p \in A} (1 - k / p)$.

## Main declarations

- `Papers.«arxiv-2211.10644».mertens_third_theorem`
- `Papers.«arxiv-2211.10644».card_primeFactors_ge_log_le`,
  `Papers.«arxiv-2211.10644».card_primeFactors_gt_log_le`,
  `Papers.«arxiv-2211.10644».tendsto_one_sub_div_log_rpow`,
  `Papers.«arxiv-2211.10644».totient_lower_bound_asymptotic`
- `Papers.«arxiv-2211.10644».summable_mertensGenLogTerm`,
  `Papers.«arxiv-2211.10644».hasProd_mertensGenTerm`,
  `Papers.«arxiv-2211.10644».mertensGenFactor_pos`,
  `Papers.«arxiv-2211.10644».generalized_mertens_third_theorem`
- `Papers.«arxiv-2211.10644».primeReciprocalSum`,
  `Papers.«arxiv-2211.10644».tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity`,
  `Papers.«arxiv-2211.10644».tendsto_primeReciprocalSum_div_mertensSecondSum_of_hasNaturalDensity`
- `Papers.«arxiv-2211.10644».hasProd_subset_mertensGenTerm`,
  `Papers.«arxiv-2211.10644».prod_one_sub_div_ge_exp_defect`,
  `Papers.«arxiv-2211.10644».prod_filter_one_sub_div_ge_exp_defect`

## Source correspondence

`main.tex` (`arXiv:2211.10644`):
- Section 1 (`main.tex:225-229`): `mertens_third_theorem`.
- Section 1 (`main.tex:231-233`): `card_primeFactors_gt_log_le`, `tendsto_one_sub_div_log_rpow`,
  `totient_lower_bound_asymptotic`.
- Section 1 (`main.tex:235-242`): `summable_mertensGenLogTerm`, `hasProd_mertensGenTerm`,
  `mertensGenFactor_pos`, `generalized_mertens_third_theorem`.
- Section 2 (`main.tex:315`, `323`, `328-337`): `card_primeFactors_ge_log_le`,
  `primeReciprocalSum`, `tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity`,
  `tendsto_primeReciprocalSum_div_mertensSecondSum_of_hasNaturalDensity`,
  `hasProd_subset_mertensGenTerm`, `prod_one_sub_div_ge_exp_defect`.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory
open scoped NumberField Topology
open IsDedekindDomain (HeightOneSpectrum)

namespace Papers.arxiv_2211_10644

/-! ### Classical Mertens' Third Theorem -/

section ClassicalMertens

/-- Classical Mertens' third theorem: as $x \to \infty$,
$\prod_{p \le x} (1 - 1 / p) \sim e^{-\gamma} / \log x$. -/
theorem mertens_third_theorem :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)))
      (fun x : ℝ ↦ Real.exp (-Real.eulerMascheroniConstant) / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in atTop,
      Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (Real.exp_pos _).ne' (Real.log_pos hx).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hbase := EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log.congr fun x ↦ by
    rw [← Nat.primesLE_eq_filter_Icc_one]
  have hlim : Tendsto
      (fun x : ℝ ↦
        ((∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x) /
          Real.exp (-Real.eulerMascheroniConstant))
      atTop (𝓝 1) := by
    simpa [div_self (Real.exp_pos (-Real.eulerMascheroniConstant)).ne'] using
      hbase.div_const (Real.exp (-Real.eulerMascheroniConstant))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := (Real.exp_pos _).ne'
  simp only [Pi.div_apply]
  field_simp

end ClassicalMertens

/-! ### Large-Prime Tail Bounds and Classical Totient Lower Bound -/

section LargePrimeTail

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- The number of prime factors $p \mid n$ satisfying $p \ge \log n$ is at most
$\log n / \log \log n$ for every $n \ge 3$. -/
theorem card_primeFactors_ge_log_le {n : ℕ} (hn : 3 ≤ n) :
    ((n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)).card : ℝ) ≤
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  set S : Finset ℕ := n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  have hprod_dvd : (∏ p ∈ S, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hprod_le_real : ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
    have hcast : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    simpa [Nat.cast_prod] using hcast
  have hpow_le : (Real.log (n : ℝ)) ^ S.card ≤ (n : ℝ) := by
    calc (Real.log (n : ℝ)) ^ S.card
        = ∏ _p ∈ S, Real.log (n : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ hlog_pos.le)
          fun p hp ↦ (Finset.mem_filter.mp hp).2
      _ ≤ (n : ℝ) := hprod_le_real
  have hlog_pow : (S.card : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hlog_pos S.card) hpow_le
  exact (le_div_iff₀ (Real.log_pos hlog_gt1)).mpr hlog_pow

/-- The number of prime factors $p \mid n$ satisfying $p > \log n$ is at most
$\log n / \log \log n$ for every $n \ge 3$. -/
theorem card_primeFactors_gt_log_le {n : ℕ} (hn : 3 ≤ n) :
    ((n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) < (p : ℝ)).card : ℝ) ≤
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  have hsub :
      (n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) < (p : ℝ)) ⊆
        (n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.le⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_primeFactors_ge_log_le hn)

/-- For every real constant $d$, $(1 - d / \log n)^{\log n / \log \log n} \to 1$ as
$n \to \infty$. -/
theorem tendsto_one_sub_div_log_rpow (d : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 - d / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      Filter.atTop (nhds 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hinv_nhdsNE : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp hlog_top, ?_⟩
    filter_upwards [hlog_top.eventually_gt_atTop (0 : ℝ)] with n hn
    exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero hn.ne')
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - d * t)) (-d) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - d * t) (-d) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul d)
    simpa using hlin.log (by norm_num : (1 - d * (0 : ℝ)) ≠ 0)
  have hmul_lim : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) * Real.log (1 - d / Real.log (n : ℝ)))
      atTop (𝓝 (-d)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hinv_nhdsNE).congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop (0 : ℝ)] with n hn
    simp only [Function.comp_apply, slope_def_field, sub_zero, mul_zero, Real.log_one,
      div_inv_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  have hexp_arg : Tendsto
      (fun n : ℕ ↦
        Real.log (1 - d / Real.log (n : ℝ)) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 0) :=
    (hmul_lim.div_atTop hloglog_top).congr fun n ↦ by ring
  have hexp_lim : Tendsto
      (fun n : ℕ ↦
        Real.exp
          (Real.log (1 - d / Real.log (n : ℝ)) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))))
      atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hexp_arg
    rw [Real.exp_zero] at h
    exact h.congr fun _ ↦ rfl
  refine hexp_lim.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop (max 0 d)] with n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := (le_max_left 0 d).trans_lt hn
  have hbase_pos : 0 < 1 - d / Real.log (n : ℝ) := by
    rw [sub_pos, div_lt_one hlog_pos]
    exact (le_max_right 0 d).trans_lt hn
  exact (Real.rpow_def_of_pos hbase_pos _).symm

/-- Classical asymptotic lower bound for Euler's totient function: there exists a lower bound
$b(n) \le \varphi(n)$ for all $n \ge 3$ satisfying $b(n) \sim e^{-\gamma} n / \log \log n$. -/
theorem totient_lower_bound_asymptotic :
    ∃ b : ℕ → ℝ,
      (∀ n : ℕ, 3 ≤ n → b n ≤ (n.totient : ℝ)) ∧
      Asymptotics.IsEquivalent Filter.atTop b
        (fun n : ℕ ↦
          Real.exp (-Real.eulerMascheroniConstant) * (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  let b : ℕ → ℝ := fun n ↦
    (n : ℝ) *
      (∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊, (1 - 1 / (p : ℝ))) *
      (1 - 1 / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
  refine ⟨b, ?_, ?_⟩
  · intro n hn
    have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
    have htot_eq : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
      have hq := Nat.totient_eq_mul_prod_factors n
      have hr : ((n.totient : ℚ) : ℝ) =
          (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [hq]
      simpa [one_div] using hr
    rw [htot_eq]
    have hsplit :
        ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) =
          (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.log (n : ℝ)),
            (1 - 1 / (p : ℝ))) *
          (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ Real.log (n : ℝ) < (p : ℝ)),
            (1 - 1 / (p : ℝ))) := by
      simpa [not_le] using
        (Finset.prod_filter_mul_prod_filter_not n.primeFactors
          (fun p : ℕ ↦ (p : ℝ) ≤ Real.log (n : ℝ)) (fun p : ℕ ↦ 1 - 1 / (p : ℝ))).symm
    have hfactor_mem : ∀ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊,
        0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have h1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h0 : 0 ≤ 1 / (p : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hsub :
        n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.log (n : ℝ)) ⊆
          Nat.primesLE ⌊Real.log (n : ℝ)⌋₊ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hple⟩
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hple, Nat.prime_of_mem_primeFactors hpf⟩
    have hsmall :
        ∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊, (1 - 1 / (p : ℝ)) ≤
          ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.log (n : ℝ)),
            (1 - 1 / (p : ℝ)) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp ↦ (hfactor_mem p hp).1)
        (fun p hp _ ↦ (hfactor_mem p hp).2)
    have hbase_pos : 0 < 1 - 1 / Real.log (n : ℝ) := by
      rw [sub_pos, div_lt_one hlog_pos]; exact hlog_gt1
    have hbase_le1 : 1 - 1 / Real.log (n : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / Real.log (n : ℝ) := by positivity
      linarith
    have hlarge :
        (1 - 1 / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ Real.log (n : ℝ) < (p : ℝ)),
            (1 - 1 / (p : ℝ)) := by
      set S₂ := n.primeFactors.filter (fun p : ℕ ↦ Real.log (n : ℝ) < (p : ℝ))
      calc (1 - 1 / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
          ≤ (1 - 1 / Real.log (n : ℝ)) ^ (S₂.card : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 (card_primeFactors_gt_log_le hn)
        _ = (1 - 1 / Real.log (n : ℝ)) ^ S₂.card := Real.rpow_natCast _ _
        _ = ∏ _p ∈ S₂, (1 - 1 / Real.log (n : ℝ)) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S₂, (1 - 1 / (p : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun p hp ↦ ?_
            have hdiv : 1 / (p : ℝ) ≤ 1 / Real.log (n : ℝ) :=
              one_div_le_one_div_of_le hlog_pos (Finset.mem_filter.mp hp).2.le
            linarith
    have hsmall_nonneg : 0 ≤ ∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊, (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp ↦ (hfactor_mem p hp).1
    rw [hsplit]
    dsimp only [b]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hsmall hlarge (Real.rpow_nonneg hbase_pos.le _) (hsmall_nonneg.trans hsmall))
      (Nat.cast_nonneg n)
  · have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hm := mertens_third_theorem.comp_tendsto hlog_top
    have htail : Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦
          (1 - 1 / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
        (fun _ : ℕ ↦ (1 : ℝ)) :=
      (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr
        (tendsto_one_sub_div_log_rpow 1)
    have hprod := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul hm |>.mul htail
    have hleft : b =ᶠ[atTop]
        ((fun n : ℕ ↦ (n : ℝ)) *
          ((fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ∘
            fun n : ℕ ↦ Real.log (n : ℝ))) *
          fun n : ℕ ↦
            (1 - 1 / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
      Filter.Eventually.of_forall fun n ↦ by simp only [b, Pi.mul_apply, Function.comp_apply]
    have hright :
        ((fun n : ℕ ↦ (n : ℝ)) *
          ((fun x : ℝ ↦ Real.exp (-Real.eulerMascheroniConstant) / Real.log x) ∘
            fun n : ℕ ↦ Real.log (n : ℝ))) *
          (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦
          Real.exp (-Real.eulerMascheroniConstant) * (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      Filter.Eventually.of_forall fun n ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]
        ring
    exact hleft.isEquivalent.trans (hprod.trans hright.isEquivalent)

end LargePrimeTail

/-! ### Generalized Mertens' Third Theorem -/

section GeneralizedMertens

private lemma log_mertensGenTerm_eq_defect {d k p : ℕ} (hp : p.Prime) (hdp : d < p)
    (hk : k ≤ d) :
    Real.log (1 - (k : ℝ) / (p : ℝ)) - (k : ℝ) * Real.log (1 - 1 / (p : ℝ)) =
      (k : ℝ) * EulerProduct.primeLogDefect p - EulerProduct.mertensLogDefect (k : ℝ) p := by
  have hkp : (k : ℝ) < (p : ℝ) := by exact_mod_cast hk.trans_lt hdp
  rw [EulerProduct.primeLogDefect_apply_of_prime hp,
    EulerProduct.mertensLogDefect_of_prime_of_lt hp hkp]
  ring

private lemma exp_log_mertensGenTerm {d k p : ℕ} (hp : p.Prime) (hdp : d < p) (hk : k ≤ d) :
    Real.exp (Real.log (1 - (k : ℝ) / (p : ℝ)) - (k : ℝ) * Real.log (1 - 1 / (p : ℝ))) =
      (1 - (k : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(k : ℤ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hkp : (k : ℝ) < (p : ℝ) := by exact_mod_cast hk.trans_lt hdp
  have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos_k : 0 < 1 - (k : ℝ) / (p : ℝ) := by rw [sub_pos, div_lt_one hp_pos]; exact hkp
  have hpos_1 : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one hp_pos]; exact h1p
  rw [Real.exp_sub, Real.exp_log hpos_k, div_eq_mul_inv, ← Real.exp_neg]
  congr 1
  have hpow : (1 - 1 / (p : ℝ)) ^ (-(k : ℤ)) = (1 - 1 / (p : ℝ)) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_intCast]; simp
  rw [hpow, Real.rpow_def_of_pos hpos_1]
  congr 1
  ring

private lemma summable_log_mertensGenTerm_of_pred (P : ℕ → Prop) [DecidablePred P]
    {d k : ℕ} (hk : k ≤ d) :
    Summable (fun p : ℕ ↦
      if p.Prime ∧ d < p ∧ P p then
        Real.log (1 - (k : ℝ) / (p : ℝ)) - (k : ℝ) * Real.log (1 - 1 / (p : ℝ))
      else 0) := by
  have hdom : Summable (fun p : ℕ ↦
      (k : ℝ) * EulerProduct.primeLogDefect p + EulerProduct.mertensLogDefect (k : ℝ) p) :=
    (EulerProduct.summable_primeLogDefect.mul_left (k : ℝ)).add
      (EulerProduct.summable_mertensLogDefect (k : ℝ))
  refine hdom.of_norm_bounded fun p ↦ ?_
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (k : ℝ) * EulerProduct.primeLogDefect p :=
    mul_nonneg (Nat.cast_nonneg k) (EulerProduct.primeLogDefect_nonneg p)
  have h2 : 0 ≤ EulerProduct.mertensLogDefect (k : ℝ) p :=
    EulerProduct.mertensLogDefect_nonneg (k : ℝ) p
  split_ifs with hp
  · rw [log_mertensGenTerm_eq_defect hp.1 hp.2.1 hk]
    calc |(k : ℝ) * EulerProduct.primeLogDefect p - EulerProduct.mertensLogDefect (k : ℝ) p|
        ≤ |(k : ℝ) * EulerProduct.primeLogDefect p| + |EulerProduct.mertensLogDefect (k : ℝ) p| :=
          abs_sub _ _
      _ = (k : ℝ) * EulerProduct.primeLogDefect p + EulerProduct.mertensLogDefect (k : ℝ) p := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
  · rw [abs_zero]
    exact add_nonneg h1 h2

private lemma hasProd_exp_of_summable {g : ℕ → ℝ} (hg : Summable g) :
    HasProd (fun p : ℕ ↦ Real.exp (g p)) (Real.exp (∑' p : ℕ, g p)) := by
  change Tendsto (fun s : Finset ℕ ↦ ∏ p ∈ s, Real.exp (g p)) atTop (𝓝 (Real.exp (∑' p, g p)))
  refine ((Real.continuous_exp.tendsto _).comp hg.hasSum).congr fun s ↦ ?_
  simp only [Function.comp_apply, Real.exp_sum]

/-- The logarithmic series
$\sum_{p > d} \bigl(\log(1 - d / p) - d \log(1 - 1 / p)\bigr)$ is summable. -/
theorem summable_mertensGenLogTerm (d : ℕ) :
    Summable (fun p : ℕ ↦
      if p.Prime ∧ d < p then
        Real.log (1 - (d : ℝ) / (p : ℝ)) - (d : ℝ) * Real.log (1 - 1 / (p : ℝ))
      else 0) := by
  simpa using summable_log_mertensGenTerm_of_pred (fun _ ↦ True) (d := d) (k := d) le_rfl

/-- The infinite product $\prod_{p > d} (1 - d / p)(1 - 1 / p)^{-d}$ converges to
$\exp\bigl(\sum_{p > d} (\log(1 - d / p) - d \log(1 - 1 / p))\bigr)$. -/
theorem hasProd_mertensGenTerm (d : ℕ) :
    HasProd (mertensGenTerm d)
      (Real.exp (∑' p : ℕ,
        if p.Prime ∧ d < p then
          Real.log (1 - (d : ℝ) / (p : ℝ)) - (d : ℝ) * Real.log (1 - 1 / (p : ℝ))
        else 0)) := by
  have hexp :
      (fun p : ℕ ↦
        Real.exp
          (if p.Prime ∧ d < p then
            Real.log (1 - (d : ℝ) / (p : ℝ)) - (d : ℝ) * Real.log (1 - 1 / (p : ℝ))
          else 0)) = mertensGenTerm d := by
    funext p
    rw [mertensGenTerm_def]
    split_ifs with hp
    · exact exp_log_mertensGenTerm hp.1 hp.2 le_rfl
    · exact Real.exp_zero
  rw [← hexp]
  exact hasProd_exp_of_summable (summable_mertensGenLogTerm d)

/-- The generalized Mertens product constant $\mathcal{G}_d$ is strictly positive. -/
theorem mertensGenFactor_pos (d : ℕ) : 0 < mertensGenFactor d := by
  rw [mertensGenFactor_def, (hasProd_mertensGenTerm d).tprod_eq]
  exact Real.exp_pos _

private lemma mertens_third_theorem_pow {d : ℕ} (hd : 0 < d) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ d)
      (fun x : ℝ ↦ Real.exp (-((d : ℝ) * Real.eulerMascheroniConstant)) / (Real.log x) ^ d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hl : (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ 1) =ᶠ[atTop]
        fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) :=
      Filter.Eventually.of_forall fun _ ↦ pow_one _
    have hr : (fun x : ℝ ↦ Real.exp (-Real.eulerMascheroniConstant) / Real.log x) =ᶠ[atTop]
        fun x : ℝ ↦
          Real.exp (-(((1 : ℕ) : ℝ) * Real.eulerMascheroniConstant)) / (Real.log x) ^ 1 :=
      Filter.Eventually.of_forall fun _ ↦ by simp
    exact hl.isEquivalent.trans (mertens_third_theorem.trans hr.isEquivalent)
  | succ k _ ih =>
    have hl : (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ (k + 1)) =ᶠ[atTop]
        (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ k) *
          (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) :=
      Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, pow_succ]
    have hr :
        (fun x : ℝ ↦ Real.exp (-((k : ℝ) * Real.eulerMascheroniConstant)) / (Real.log x) ^ k) *
          (fun x : ℝ ↦ Real.exp (-Real.eulerMascheroniConstant) / Real.log x) =ᶠ[atTop]
        fun x : ℝ ↦
          Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant)) /
            (Real.log x) ^ (k + 1) :=
      Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.mul_apply, div_mul_div_comm, ← Real.exp_add, ← pow_succ, Nat.cast_add,
          Nat.cast_one]
        congr 2
        ring
    exact hl.isEquivalent.trans ((ih.mul mertens_third_theorem).trans hr.isEquivalent)

/-- Generalized Mertens' third theorem: for every positive integer $d$, as $x \to \infty$,
$\prod_{d < p \le x} (1 - d / p) \sim \bigl(\prod_{p \le d} (1 - 1 / p)^{-d}\bigr)
\cdot (e^{-d\gamma} / (\log x)^d) \cdot \mathcal{G}_d$. -/
theorem generalized_mertens_third_theorem {d : ℕ} (hd : 0 < d) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦
        ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p), (1 - (d : ℝ) / (p : ℝ)))
      (fun x : ℝ ↦
        (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
          (Real.exp (-((d : ℝ) * Real.eulerMascheroniConstant)) / (Real.log x) ^ d) *
          mertensGenFactor d) := by
  have hfactor : ∀ᶠ x : ℝ in atTop,
      ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p), (1 - (d : ℝ) / (p : ℝ)) =
        (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
          (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ d *
          (∏ p ∈ Finset.range (⌊x⌋₊ + 1), mertensGenTerm d p) := by
    filter_upwards [eventually_ge_atTop (d : ℝ)] with x hx
    have hsub : Nat.primesLE d ⊆ Nat.primesLE ⌊x⌋₊ := Nat.primesLE_mono (Nat.le_floor hx)
    have hsdiff :
        Nat.primesLE ⌊x⌋₊ \ Nat.primesLE d = (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨hpx, hp⟩, hnot⟩ ↦
          ⟨⟨hpx, hp⟩, by by_contra h; exact hnot ⟨Nat.le_of_not_lt h, hp⟩⟩,
        fun ⟨⟨hpx, hp⟩, hdp⟩ ↦ ⟨⟨hpx, hp⟩, fun ⟨hpd, _⟩ ↦ Nat.not_lt.mpr hpd hdp⟩⟩
    have hsplit_all :
        (∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p), (1 - 1 / (p : ℝ))) *
          (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ))) =
          ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) := by
      rw [← hsdiff, Finset.prod_sdiff hsub]
    have hprime_ne : ∀ {p : ℕ}, p.Prime → (1 - 1 / (p : ℝ)) ≠ 0 := fun {p} hp ↦ by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have : 1 / (p : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hp1)).mpr hp1
      linarith
    have hinv_small :
        (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
          (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ))) ^ d = 1 := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero d (hprime_ne (Nat.mem_primesLE.mp hp).2))]
    have hpow_gt :
        ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p), (1 - 1 / (p : ℝ)) ^ d =
          (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
            (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ d := by
      rw [Finset.prod_pow, ← hsplit_all, mul_pow, ← mul_assoc,
        mul_comm (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))), mul_assoc, hinv_small,
        mul_one]
    have hrange :
        ∏ p ∈ Finset.range (⌊x⌋₊ + 1), mertensGenTerm d p =
          ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p), mertensGenTerm d p := by
      symm
      refine Finset.prod_subset
        (fun p hp ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1))
        fun p hp hnot ↦ mertensGenTerm_of_not fun ⟨hprime, hdp⟩ ↦ hnot <| by
          rw [Finset.mem_filter, Nat.mem_primesLE]
          exact ⟨⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hp), hprime⟩, hdp⟩
    rw [hrange, ← hpow_gt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpx, hdp⟩
    have hprime : p.Prime := (Nat.mem_primesLE.mp hpx).2
    have hne := hprime_ne hprime
    rw [mertensGenTerm_of_prime_of_lt hprime hdp, zpow_neg, zpow_natCast]
    field_simp
  have hpow_equiv := mertens_third_theorem_pow hd
  have hrange_top : Tendsto (fun x : ℝ ↦ Finset.range (⌊x⌋₊ + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro s
    have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun x hx ↦ Nat.le_floor hx⟩
    filter_upwards [hfloor.eventually_ge_atTop (s.sup id)] with x hx
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) ha).trans hx))
  have hprod_lim : Tendsto (fun x : ℝ ↦ ∏ p ∈ Finset.range (⌊x⌋₊ + 1), mertensGenTerm d p)
      atTop (𝓝 (mertensGenFactor d)) := by
    have hhp : HasProd (mertensGenTerm d) (mertensGenFactor d) := by
      rw [mertensGenFactor_def, (hasProd_mertensGenTerm d).tprod_eq]
      exact hasProd_mertensGenTerm d
    exact hhp.comp hrange_top
  have hprod_equiv : Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ ∏ p ∈ Finset.range (⌊x⌋₊ + 1), mertensGenTerm d p)
      (fun _ : ℝ ↦ mertensGenFactor d) :=
    (Asymptotics.isEquivalent_const_iff_tendsto (mertensGenFactor_pos d).ne').mpr hprod_lim
  have hconst_equiv :=
    Asymptotics.IsEquivalent.refl
      (l := Filter.atTop)
      (u := fun _ : ℝ ↦ ∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ)))
  have hleft :
      (fun x : ℝ ↦ ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p), (1 - (d : ℝ) / (p : ℝ)))
        =ᶠ[atTop]
      ((fun _ : ℝ ↦ ∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
          (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ^ d)) *
        (fun x : ℝ ↦ ∏ p ∈ Finset.range (⌊x⌋₊ + 1), mertensGenTerm d p) := by
    filter_upwards [hfactor] with x hx
    simp only [Pi.mul_apply]
    exact hx
  have hright :
      ((fun _ : ℝ ↦ ∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
          (fun x : ℝ ↦ Real.exp (-((d : ℝ) * Real.eulerMascheroniConstant)) / (Real.log x) ^ d)) *
        (fun _ : ℝ ↦ mertensGenFactor d)
        =ᶠ[atTop]
      fun x : ℝ ↦
        (∏ p ∈ Nat.primesLE d, (1 - 1 / (p : ℝ)) ^ (-(d : ℤ))) *
          (Real.exp (-((d : ℝ) * Real.eulerMascheroniConstant)) / (Real.log x) ^ d) *
          mertensGenFactor d :=
    Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]
  exact hleft.isEquivalent.trans
    (((hconst_equiv.mul hpow_equiv).mul hprod_equiv).trans hright.isEquivalent)

end GeneralizedMertens

/-! ### Prime Reciprocal Sums and Abel Summation from Natural Density -/

section AbelSummationNaturalDensity

/-- The prime reciprocal summatory function $\sum_{p \le x,\, p \in A} 1 / p$ over a set
$A \subseteq \mathbb{N}$ of natural numbers. -/
noncomputable def primeReciprocalSum (A : Set ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, A.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p

/-- Function-level defining equation for `primeReciprocalSum`. -/
lemma primeReciprocalSum_def :
    primeReciprocalSum = fun (A : Set ℕ) (x : ℝ) ↦
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, A.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p := rfl

/-- Evaluation formula for `primeReciprocalSum`. -/
@[simp]
lemma primeReciprocalSum_apply (A : Set ℕ) (x : ℝ) :
    primeReciprocalSum A x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, A.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p := rfl

/-- Over `Set.univ`, `primeReciprocalSum` agrees with `EulerProduct.mertensSecondSum`. -/
theorem primeReciprocalSum_univ (x : ℝ) :
    primeReciprocalSum Set.univ x = EulerProduct.mertensSecondSum x := by
  simp [primeReciprocalSum_apply, EulerProduct.mertensSecondSum_eq]

/-- `primeReciprocalSum` is nonnegative everywhere. -/
theorem primeReciprocalSum_nonneg (A : Set ℕ) (x : ℝ) : 0 ≤ primeReciprocalSum A x := by
  rw [primeReciprocalSum_apply]
  exact Finset.sum_nonneg fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p

/-- `primeReciprocalSum A` is monotone in $x$. -/
theorem primeReciprocalSum_mono (A : Set ℕ) : Monotone (primeReciprocalSum A) := fun _ _ hxy ↦ by
  rw [primeReciprocalSum_apply, primeReciprocalSum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hxy))
    fun p _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p

/-- For a decidable predicate on `ℕ`, `primeReciprocalSum` equals the filtered prime sum. -/
theorem primeReciprocalSum_eq_sum_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (x : ℝ) :
    primeReciprocalSum A x = ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∈ A), (1 / (p : ℝ)) := by
  rw [primeReciprocalSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Set.indicator_apply]

private lemma image_natGenerator_primesLE_rat (x : ℝ) :
    (TauCeti.primesLE ℚ x).image Rat.HeightOneSpectrum.natGenerator = Nat.primesLE ⌊x⌋₊ := by
  ext p
  simp only [Finset.mem_image, TauCeti.mem_normLE, Nat.mem_primesLE]
  refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  · subst hgen
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hx0 : 0 ≤ x := by
      by_contra hneg
      rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hp_le
      omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx0),
      Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩

private lemma primeReciprocalSum_eq_primeSummatory_rat (A : Set ℕ) (x : ℝ) :
    primeReciprocalSum A x =
      TauCeti.primeSummatory ℚ
        (fun v ↦
          ({𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ A}).indicator 1 v *
            (Ideal.absNorm v.asIdeal : ℝ)⁻¹) x := by
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
    fun v w h ↦ HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  rw [primeReciprocalSum_apply, ← image_natGenerator_primesLE_rat x,
    Finset.sum_image (fun v _ w _ h ↦ hinj h), TauCeti.primeSummatory_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    Rat.HeightOneSpectrum.absNorm_asIdeal]
  split_ifs
  · rw [one_mul, one_div]
  · rw [zero_mul]

private lemma primeReciprocalSum_eq_div_add_integral (A : Set ℕ) (x : ℝ) :
    primeReciprocalSum A x =
      TauCeti.primeCount ℚ {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ A} x / x +
        ∫ t in Set.Ioc (2 : ℝ) x,
          TauCeti.primeCount ℚ {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ A} t /
            t ^ 2 := by
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ A}
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t := fun t ht ↦
    differentiableAt_inv (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have hcont_deriv : ContinuousOn (fun u : ℝ ↦ -(u ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) :=
    ((continuousOn_pow 2).inv₀ fun t ht ↦
      pow_ne_zero 2 (by linarith [ht.1] : (0 : ℝ) < t).ne').neg
  have hint : IntegrableOn (deriv fun u : ℝ ↦ u⁻¹) (Set.Icc (2 : ℝ) x) :=
    hcont_deriv.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hasDerivAt_inv (by linarith [ht.1] : (0 : ℝ) < t).ne').deriv.symm)
      measurableSet_Icc
  have habel := TauCeti.primeSummatory_mul_eq_sub_integral_mul ℚ (S.indicator 1) x hdiff hint
  have hcount : ∀ t : ℝ, TauCeti.primeSummatory ℚ (S.indicator 1) t = TauCeti.primeCount ℚ S t :=
    fun t ↦ by rw [TauCeti.primeSummatory_apply, TauCeti.primeCount_apply]
  have hI :
      ∫ t in Set.Ioc (2 : ℝ) x,
        deriv (fun u : ℝ ↦ u⁻¹) t * TauCeti.primeSummatory ℚ (S.indicator 1) t =
      -∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2 := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hcount t, (hasDerivAt_inv (by linarith [ht.1] : (0 : ℝ) < t).ne').deriv]
    ring
  rw [primeReciprocalSum_eq_primeSummatory_rat, habel, hcount x, hI]
  ring

private lemma integrableOn_primeCount_div_sq (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    {a b : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ TauCeti.primeCount ℚ S t / t ^ 2) (Set.Ioc a b) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ TauCeti.primeCount ℚ S t / t ^ 2)
      (volume.restrict (Set.Ioc a b)) :=
    ((TauCeti.primeCount_mono S).measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
  refine (integrableOn_const
      (C := TauCeti.primeCount ℚ S b / 4) (hs := measure_Ioc_lt_top.ne)).mono'
    hmeas ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
  have ht2 : (2 : ℝ) ≤ t := ha.trans ht.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (TauCeti.primeCount_nonneg S t) (sq_nonneg t))]
  exact div_le_div₀ (TauCeti.primeCount_nonneg S b) (TauCeti.primeCount_mono S ht.2)
    (by norm_num) (by nlinarith)

/-- Abel summation transfer from natural density: if the rational prime ideals with norm in $A$
have natural density $\alpha$, then $\sum_{p \le x,\, p \in A} (1 / p) / \log \log x \to \alpha$
as $x \to \infty$. -/
theorem tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity
    {A : Set ℕ} {α : ℝ}
    (hA : NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ A} α) :
    Filter.Tendsto (fun x : ℝ ↦ primeReciprocalSum A x / Real.log (Real.log x))
      Filter.atTop (nhds α) := by
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ A}
  have hdens : Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ S x / (x / Real.log x)) atTop (𝓝 α) :=
    NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp hA
  have hloglog_top : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hterm1 : Tendsto
      (fun x : ℝ ↦ (TauCeti.primeCount ℚ S x / x) / Real.log (Real.log x)) atTop (𝓝 0) := by
    refine (hdens.div_atTop (Real.tendsto_log_atTop.atTop_mul_atTop₀ hloglog_top)).congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx0 : x ≠ 0 := ((Real.exp_pos 1).trans hx).ne'
    have hlog1 : 1 < Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
    have hlog0 : Real.log x ≠ 0 := (zero_lt_one.trans hlog1).ne'
    have hll0 : Real.log (Real.log x) ≠ 0 := (Real.log_pos hlog1).ne'
    field_simp
  have hterm2 : Tendsto
      (fun x : ℝ ↦
        (∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) / Real.log (Real.log x))
      atTop (𝓝 α) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hdens) (ε / 2) (half_pos hε)
    set T : ℝ := max 3 T₀
    have hT3 : 3 ≤ T := le_max_left 3 T₀
    have hT2 : 2 ≤ T := by linarith
    have hT1 : 1 < T := by linarith
    have hlogT_gt1 : 1 < Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hloglogT_pos : 0 < Real.log (Real.log T) := Real.log_pos hlogT_gt1
    let C_T : ℝ := (∫ t in Set.Ioc (2 : ℝ) T, TauCeti.primeCount ℚ S t / t ^ 2) -
      α * Real.log (Real.log T)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_const_nhds (x := |C_T|).div_atTop hloglog_top).eventually
        (gt_mem_nhds (half_pos hε)))
    refine ⟨max T M₀, fun x hx ↦ ?_⟩
    have hTx : T ≤ x := (le_max_left T M₀).trans hx
    have hMx : M₀ ≤ x := (le_max_right T M₀).trans hx
    have hlogx_gt1 : 1 < Real.log x := hlogT_gt1.trans_le (Real.log_le_log (by linarith) hTx)
    have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    have hsplit :
        ∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2 =
          (∫ t in Set.Ioc (2 : ℝ) T, TauCeti.primeCount ℚ S t / t ^ 2) +
            ∫ t in Set.Ioc T x, TauCeti.primeCount ℚ S t / t ^ 2 := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hT2 hTx,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (integrableOn_primeCount_div_sq S le_rfl)
          (integrableOn_primeCount_div_sq S hT2)]
    have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Ioc T x) := by
      have hsub : Set.Icc T x ⊆ Set.Ioi (1 : ℝ) := fun t ht ↦ hT1.trans_le ht.1
      simpa only [pow_one] using
        ((TauCeti.Real.continuousOn_inv_div_log_pow 1).mono hsub).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hinv_val : ∫ t in Set.Ioc T x, t⁻¹ / Real.log t =
        Real.log (Real.log x) - Real.log (Real.log T) := by
      rw [← intervalIntegral.integral_of_le hTx, integral_inv_div_log hT1 (hT1.trans_le hTx)]
    have hdiff_tail :
        |(∫ t in Set.Ioc T x, TauCeti.primeCount ℚ S t / t ^ 2) -
          α * (Real.log (Real.log x) - Real.log (Real.log T))| ≤
          (ε / 2) * (Real.log (Real.log x) - Real.log (Real.log T)) := by
      rw [← hinv_val, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (integrableOn_primeCount_div_sq S hT2) (hinv_int.const_mul α),
        ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hinv_int.const_mul (ε / 2))
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      have htT : T ≤ t := ht.1.le
      have ht0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
      have hlogt0 : Real.log t ≠ 0 := (Real.log_pos (hT1.trans_le htT)).ne'
      have hw_nonneg : 0 ≤ t⁻¹ / Real.log t :=
        div_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_pos (hT1.trans_le htT)).le
      have hrew :
          TauCeti.primeCount ℚ S t / t ^ 2 - α * (t⁻¹ / Real.log t) =
            (TauCeti.primeCount ℚ S t / (t / Real.log t) - α) * (t⁻¹ / Real.log t) := by
        field_simp
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg hw_nonneg]
      have hbd : |TauCeti.primeCount ℚ S t / (t / Real.log t) - α| ≤ ε / 2 := by
        have := hT₀ t ((le_max_right 3 T₀).trans htT)
        rw [Real.dist_eq] at this
        exact this.le
      exact mul_le_mul_of_nonneg_right hbd hw_nonneg
    have hnum_bd :
        |(∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) -
          α * Real.log (Real.log x)| ≤
          |C_T| + (ε / 2) * Real.log (Real.log x) := by
      have hrew :
          (∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) -
            α * Real.log (Real.log x) =
          C_T + ((∫ t in Set.Ioc T x, TauCeti.primeCount ℚ S t / t ^ 2) -
            α * (Real.log (Real.log x) - Real.log (Real.log T))) := by
        rw [hsplit]; dsimp only [C_T]; ring
      rw [hrew]
      have htri := abs_add_le C_T
        ((∫ t in Set.Ioc T x, TauCeti.primeCount ℚ S t / t ^ 2) -
          α * (Real.log (Real.log x) - Real.log (Real.log T)))
      nlinarith
    rw [Real.dist_eq]
    have hquot :
        (∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) / Real.log (Real.log x) - α =
          ((∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) -
            α * Real.log (Real.log x)) / Real.log (Real.log x) := by
      field_simp [hllx_pos.ne']
    rw [hquot, abs_div, abs_of_pos hllx_pos]
    have hdiv_le :
        |(∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) -
            α * Real.log (Real.log x)| / Real.log (Real.log x) ≤
          |C_T| / Real.log (Real.log x) + ε / 2 := by
      calc |(∫ t in Set.Ioc (2 : ℝ) x, TauCeti.primeCount ℚ S t / t ^ 2) -
              α * Real.log (Real.log x)| / Real.log (Real.log x)
          ≤ (|C_T| + (ε / 2) * Real.log (Real.log x)) / Real.log (Real.log x) :=
            div_le_div_of_nonneg_right hnum_bd hllx_pos.le
        _ = |C_T| / Real.log (Real.log x) + ε / 2 := by
            rw [add_div, mul_div_cancel_right₀ _ hllx_pos.ne']
    linarith [hM₀ x hMx]
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr fun x ↦ ?_
  rw [primeReciprocalSum_eq_div_add_integral, add_div]

/-- Abel summation transfer relative to `EulerProduct.mertensSecondSum`: if the rational prime
ideals with norm in $A$ have natural density $\alpha$, then
$(\sum_{p \le x,\, p \in A} 1 / p) / (\sum_{p \le x} 1 / p) \to \alpha$ as $x \to \infty$. -/
theorem tendsto_primeReciprocalSum_div_mertensSecondSum_of_hasNaturalDensity
    {A : Set ℕ} {α : ℝ}
    (hA : NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ A} α) :
    Filter.Tendsto (fun x : ℝ ↦ primeReciprocalSum A x / EulerProduct.mertensSecondSum x)
      Filter.atTop (nhds α) := by
  have hnum := tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity hA
  have hden : Tendsto
      (fun x : ℝ ↦ EulerProduct.mertensSecondSum x / Real.log (Real.log x)) atTop (𝓝 1) := by
    have huniv : NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ (Set.univ : Set ℕ)} 1 := by
      simp [NumberField.Set.hasNaturalDensity_univ]
    simpa [primeReciprocalSum_univ] using
      tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity huniv
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  have hlog1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Real.log_pos hlog1).ne']

end AbelSummationNaturalDensity

/-! ### Subset Euler Product Convergence and Uniform Logarithmic Defect Lower Bound -/

section SubsetMertens

/-- For any set $A \subseteq \mathbb{N}$ and integers $k \le d$, the restricted Euler product
$\prod_{p > d,\, p \in A} (1 - k / p)(1 - 1 / p)^{-k}$ converges. -/
theorem hasProd_subset_mertensGenTerm (A : Set ℕ) [DecidablePred (· ∈ A)]
    (d k : ℕ) (hk : k ≤ d) :
    Multipliable (fun p : ℕ ↦
      if p.Prime ∧ d < p ∧ p ∈ A then
        (1 - (k : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(k : ℤ))
      else 1) := by
  have hg := summable_log_mertensGenTerm_of_pred (· ∈ A) hk
  have hexp :
      (fun p : ℕ ↦
        Real.exp
          (if p.Prime ∧ d < p ∧ p ∈ A then
            Real.log (1 - (k : ℝ) / (p : ℝ)) - (k : ℝ) * Real.log (1 - 1 / (p : ℝ))
          else 0)) =
        fun p : ℕ ↦
          if p.Prime ∧ d < p ∧ p ∈ A then
            (1 - (k : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(k : ℤ))
          else 1 := by
    funext p
    split_ifs with hp
    · exact exp_log_mertensGenTerm hp.1 hp.2.1 hk
    · exact Real.exp_zero
  rw [← hexp]
  exact ⟨_, hasProd_exp_of_summable hg⟩

/-- Uniform logarithmic-defect lower bound for a prime subset product: for every
$A \subseteq \mathbb{N}$, integers $k \le d$, and real $x$,
$\exp\bigl(-\sum_{p} d_k(p) - k \sum_{d < p \le x,\, p \in A} 1 / p\bigr)
\le \prod_{d < p \le x,\, p \in A} (1 - k / p)$. -/
theorem prod_one_sub_div_ge_exp_defect (A : Set ℕ) {d k : ℕ} (hk : k ≤ d) (x : ℝ) :
    Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p) -
        (k : ℝ) * primeReciprocalSum (A ∩ {p | d < p}) x) ≤
      ∏ p ∈ Nat.primesLE ⌊x⌋₊,
        (A ∩ {p | d < p}).mulIndicator (fun p : ℕ ↦ 1 - (k : ℝ) / (p : ℝ)) p := by
  let B : Set ℕ := A ∩ {p | d < p}
  have hprod_eq :
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, B.mulIndicator (fun p : ℕ ↦ 1 - (k : ℝ) / (p : ℝ)) p =
        Real.exp
          (-(∑ p ∈ Nat.primesLE ⌊x⌋₊, B.indicator (EulerProduct.mertensLogDefect (k : ℝ)) p) -
            (k : ℝ) * primeReciprocalSum B x) := by
    have hsum_eq :
        -(∑ p ∈ Nat.primesLE ⌊x⌋₊, B.indicator (EulerProduct.mertensLogDefect (k : ℝ)) p) -
            (k : ℝ) * primeReciprocalSum B x =
          ∑ p ∈ Nat.primesLE ⌊x⌋₊,
            B.indicator (fun p : ℕ ↦ -EulerProduct.mertensLogDefect (k : ℝ) p - (k : ℝ) / (p : ℝ))
              p := by
      rw [primeReciprocalSum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      classical
      simp only [Set.indicator_apply]
      split_ifs <;> ring
    rw [hsum_eq, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    classical
    simp only [Set.mulIndicator_apply, Set.indicator_apply]
    split_ifs with hpB
    · have hprime : p.Prime := (Nat.mem_primesLE.mp hp).2
      have hkp : (k : ℝ) < (p : ℝ) := by exact_mod_cast hk.trans_lt hpB.2
      have hpos : 0 < 1 - (k : ℝ) / (p : ℝ) := by
        rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hprime.pos)]; exact hkp
      rw [EulerProduct.mertensLogDefect_of_prime_of_lt hprime hkp]
      have harg : -(-Real.log (1 - (k : ℝ) / (p : ℝ)) - (k : ℝ) / (p : ℝ)) - (k : ℝ) / (p : ℝ) =
          Real.log (1 - (k : ℝ) / (p : ℝ)) := by ring
      rw [harg, Real.exp_log hpos]
    · exact Real.exp_zero.symm
  rw [hprod_eq]
  apply Real.exp_le_exp.mpr
  have hdef_le :
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, B.indicator (EulerProduct.mertensLogDefect (k : ℝ)) p ≤
        ∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p :=
    (Finset.sum_le_sum fun p _ ↦
      Set.indicator_le_self' (fun q _ ↦ EulerProduct.mertensLogDefect_nonneg (k : ℝ) q) p).trans
      ((EulerProduct.summable_mertensLogDefect (k : ℝ)).sum_le_tsum (Nat.primesLE ⌊x⌋₊)
        (fun p _ ↦ EulerProduct.mertensLogDefect_nonneg (k : ℝ) p))
  linarith

/-- Filtered-product form of `prod_one_sub_div_ge_exp_defect` for any decidable predicate
on `ℕ`. -/
theorem prod_filter_one_sub_div_ge_exp_defect (A : Set ℕ) [DecidablePred (· ∈ A)]
    {d k : ℕ} (hk : k ≤ d) (x : ℝ) :
    Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p) -
        (k : ℝ) * primeReciprocalSum (A ∩ {p | d < p}) x) ≤
      ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ d < p ∧ p ∈ A),
        (1 - (k : ℝ) / (p : ℝ)) := by
  refine (prod_one_sub_div_ge_exp_defect A hk x).trans_eq ?_
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  classical
  simp only [Set.mulIndicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ⟨h1.2, h1.1⟩)
  · exact False.elim (h1 ⟨h2.2, h2.1⟩)
  · rfl

end SubsetMertens

end Papers.arxiv_2211_10644
