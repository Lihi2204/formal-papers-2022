module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Combinators
public import Papers.arxiv_2207_02344.Defs

import Cslib.Probability.PMF
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Randomized `Ω(log² n)` Lower Bound for Matchings

Unconditional, self-contained Shannon-entropy formalization of the randomized non-adaptive
`Ω(log² n)` lower bound for witness finding / Matching edge-finding (Kawachi et al. 2012,
cited in Lemma `\label{lem:Lmatching}`, `main.tex:629-641`) of Ron Kupfer and Noam Nisan,
*"Finding a Hidden Edge"* (`arXiv:2207.02344`), built on `CslibFrontier.Probability.Entropy`
and `CslibFrontier.Probability.MutualInformation`.

## Main definitions

* `matchingGraphOfPairs`: embeds subsets of `m = ⌊n / 2⌋` disjoint vertex pairs as Matching graphs.
* `matchingLowerBoundDist`: Yao hard distribution over Matching graphs mixing product distributions
  at geometrically spaced densities `p_k = 2^(-k)` for `k ∈ (⌊¼ log₂ m⌋, ⌊½ log₂ m⌋]`.

## Main results

* `entropy_pi_le_sum`: subadditivity of Shannon entropy for a vector of Boolean observables.
* `sum_or_entropy_le_36`: universal constant upper bound `∑_k H₂(1 - (1 - 2^(-k))^s) ≤ 36`.
* `lemma_rand_matching_lower`: randomized part of Lemma `\label{lem:Lmatching}`
  (`main.tex:629-641`), proving `Ω(log₂² n)` queries are required for constant success probability
  on Matching graphs.
-/

public section

namespace Papers.arxiv_2207_02344

open scoped NNReal ENNReal

section EntropyTools

/-- Subadditivity of Shannon entropy for a `Fin q`-indexed vector of Boolean observables, derived
from `Cslib.Probability.PMF.mutualInfo_nonneg` and `Cslib.Probability.PMF.mutualInfo_map`. -/
theorem entropy_pi_le_sum {Ω : Type*} (ν : PMF Ω) :
    ∀ (q : ℕ) (A : Fin q → Ω → Bool),
      Cslib.Probability.PMF.entropy (ν.map fun ω => (fun j : Fin q => A j ω)) ≤
        ∑ j : Fin q, Cslib.Probability.PMF.entropy (ν.map (A j))
  | 0, A => by
    have hss : (ν.map fun ω => (fun j : Fin 0 => A j ω)).support.Subsingleton :=
      Set.subsingleton_of_subsingleton
    rw [Fin.sum_univ_zero, Cslib.Probability.PMF.entropy_eq_zero_of_subsingleton_support _ hss]
  | q + 1, A => by
    let split : (Fin (q + 1) → Bool) → Bool × (Fin q → Bool) := fun f => (f 0, fun j => f j.succ)
    have hsplit_inj : Function.Injective split := by
      intro f g hfg
      dsimp only [split] at hfg
      have h0 : f 0 = g 0 := congrArg Prod.fst hfg
      have hsucc : (fun j : Fin q => f j.succ) = (fun j : Fin q => g j.succ) :=
        congrArg Prod.snd hfg
      funext i
      refine Fin.cases h0 (fun j => congrFun hsucc j) i
    have hent_eq : Cslib.Probability.PMF.entropy (ν.map fun ω => (fun j : Fin (q + 1) => A j ω)) =
        Cslib.Probability.PMF.entropy (ν.map fun ω => (A 0 ω, fun j : Fin q => A j.succ ω)) := by
      have h1 := Cslib.Probability.PMF.entropy_map_of_injective
        (ν.map fun ω => (fun j : Fin (q + 1) => A j ω)) hsplit_inj
      rw [PMF.map_comp] at h1
      exact h1.symm
    have hmi_nn : 0 ≤ Cslib.Probability.PMF.mutualInfo
        (ν.map fun ω => (A 0 ω, fun j : Fin q => A j.succ ω)) :=
      Cslib.Probability.PMF.mutualInfo_nonneg _
    have hmi_eq := Cslib.Probability.PMF.mutualInfo_map ν (A 0)
      (fun ω => fun j : Fin q => A j.succ ω)
    have hih := entropy_pi_le_sum ν q (fun j => A j.succ)
    rw [Fin.sum_univ_succ]
    linarith

private lemma negMulLog_le_two_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x ≤ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp [Real.negMulLog]
  · have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog_eq : Real.negMulLog x = 2 * x * Real.log (1 / Real.sqrt x) := by
      rw [Real.negMulLog_def, one_div, Real.log_inv, Real.log_sqrt hx0]
      ring
    have hlog_le : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / Real.sqrt x by positivity)]
    calc Real.negMulLog x
        = 2 * x * Real.log (1 / Real.sqrt x) := hlog_eq
      _ ≤ 2 * x * (1 / Real.sqrt x) := by gcongr
      _ = 2 * Real.sqrt x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          rw [mul_one_div, div_eq_iff hsq_pos.ne']
          linarith [hsq]

private lemma negMulLog_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog (1 - x) ≤ x := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp [Real.negMulLog]
  · have h1mx_pos : 0 < 1 - x := by linarith
    have hlog_eq : Real.negMulLog (1 - x) = (1 - x) * Real.log (1 / (1 - x)) := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      ring
    have hlog_le : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    calc Real.negMulLog (1 - x)
        = (1 - x) * Real.log (1 / (1 - x)) := hlog_eq
      _ ≤ (1 - x) * (1 / (1 - x) - 1) := by gcongr
      _ = x := by field_simp [h1mx_pos.ne']; ring

/-- Elementary binary entropy bound: for any `μ : PMF Bool`,
`H₂(μ) ≤ 6 * √(μ true)` and `H₂(μ) ≤ 6 * √(μ false)`. -/
lemma bool_entropy_le_six_sqrt (μ : PMF Bool) :
    Cslib.Probability.PMF.entropy μ ≤ 6 * Real.sqrt (μ true).toReal ∧
    Cslib.Probability.PMF.entropy μ ≤ 6 * Real.sqrt (μ false).toReal := by
  have hsum_enn : μ true + μ false = 1 := by
    have h := μ.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact h
  have hsum : (μ true).toReal + (μ false).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_add (PMF.apply_ne_top μ true) (PMF.apply_ne_top μ false),
      ENNReal.toReal_one] at this
  set p := (μ true).toReal
  set q := (μ false).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hq_eq : q = 1 - p := by linarith
  have hp_eq : p = 1 - q := by linarith
  have hent_eq : Cslib.Probability.PMF.entropy μ =
      (Real.negMulLog p + Real.negMulLog q) / Real.log 2 := by
    rw [Cslib.Probability.PMF.entropy_eq_sum, Fintype.sum_bool]
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hnum_nn : 0 ≤ Real.negMulLog p + Real.negMulLog q := by
    have h1 := Real.negMulLog_nonneg hp0 hp1
    have h2 := Real.negMulLog_nonneg hq0 hq1
    linarith
  have hdiv_le : (Real.negMulLog p + Real.negMulLog q) / Real.log 2 ≤
      2 * (Real.negMulLog p + Real.negMulLog q) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hp_le_sq : p ≤ Real.sqrt p := by
    have hsq1 : Real.sqrt p ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hp1
    calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0).symm
      _ ≤ Real.sqrt p * 1 := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg p)
      _ = Real.sqrt p := mul_one _
  have hq_le_sq : q ≤ Real.sqrt q := by
    have hsq1 : Real.sqrt q ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hq1
    calc q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0).symm
      _ ≤ Real.sqrt q * 1 := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg q)
      _ = Real.sqrt q := mul_one _
  constructor
  · have h1 := negMulLog_le_two_sqrt hp0 hp1
    have h2 : Real.negMulLog q ≤ p := by rw [hq_eq]; exact negMulLog_one_sub_le hp0 hp1
    rw [hent_eq]
    linarith
  · have h1 := negMulLog_le_two_sqrt hq0 hq1
    have h2 : Real.negMulLog p ≤ q := by rw [hp_eq]; exact negMulLog_one_sub_le hq0 hq1
    rw [hent_eq]
    linarith

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have hmul : (1 - r) * ∑ j ∈ Finset.range N, r ^ j = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h1mr : 0 < 1 - r := by linarith
  have hrN : 0 ≤ r ^ N := by positivity
  rw [le_div_iff₀ h1mr, mul_comm]
  linarith

/-- Universal constant entropy-sum bound (`≤ 36`): for any `s : ℕ`, any finite set `I ⊆ ℕ`,
and any family of Boolean PMFs `μ k` with `(μ k false).toReal = (1 - (1/2)^k)^s`,
`∑ k ∈ I, H₂(μ k) ≤ 36`. -/
theorem sum_or_entropy_le_36 (s : ℕ) (I : Finset ℕ)
    (μ : ℕ → PMF Bool)
    (hμ : ∀ k ∈ I, (μ k false).toReal = (1 - ((1 : ℝ) / 2) ^ k) ^ s) :
    ∑ k ∈ I, Cslib.Probability.PMF.entropy (μ k) ≤ 36 := by
  classical
  rcases eq_or_ne s 0 with rfl | hs_ne
  · have hzero : ∀ k ∈ I, Cslib.Probability.PMF.entropy (μ k) = 0 := by
      intro k hk
      have hf1 : (μ k false).toReal = 1 := by simpa using hμ k hk
      have hsum_enn : μ k true + μ k false = 1 := by
        have h := (μ k).tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at h
        exact h
      have hsum : (μ k true).toReal + (μ k false).toReal = 1 := by
        have := congrArg ENNReal.toReal hsum_enn
        rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at this
      have ht0 : (μ k true).toReal = 0 := by linarith
      have hle := (bool_entropy_le_six_sqrt (μ k)).1
      rw [ht0, Real.sqrt_zero, mul_zero] at hle
      exact le_antisymm hle (Cslib.Probability.PMF.entropy_nonneg _)
    rw [Finset.sum_eq_zero hzero]
    norm_num
  · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
    let k₀ : ℕ := Nat.clog 2 s
    have hs_le_pow : s ≤ 2 ^ k₀ := Nat.le_pow_clog (by norm_num) s
    let Ihi := I.filter fun k => k₀ ≤ k
    let Ilo := I.filter fun k => k < k₀
    have hsplit : ∑ k ∈ I, Cslib.Probability.PMF.entropy (μ k) =
        ∑ k ∈ Ihi, Cslib.Probability.PMF.entropy (μ k) +
        ∑ k ∈ Ilo, Cslib.Probability.PMF.entropy (μ k) := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun k => k₀ ≤ k)]
      congr 2; ext k; simp [Ilo]
    rw [hsplit]
    -- High scales `k ≥ k₀`: `(μ k true).toReal ≤ (1/2)^(k - k₀)`, geometric sum `≤ 24`
    have hhi_bound : ∑ k ∈ Ihi, Cslib.Probability.PMF.entropy (μ k) ≤ 24 := by
      let r : ℝ := 1 / Real.sqrt 2
      have hr_pos : 0 < r := by positivity
      have hr_lt1 : r < 1 := by
        dsimp only [r]
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hterm : ∀ k ∈ Ihi, Cslib.Probability.PMF.entropy (μ k) ≤ 6 * r ^ (k - k₀) := by
        intro k hk
        have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
        have hkk₀ : k₀ ≤ k := (Finset.mem_filter.mp hk).2
        have hsum_enn : μ k true + μ k false = 1 := by
          have h := (μ k).tsum_coe
          rw [tsum_fintype, Fintype.sum_bool] at h
          exact h
        have hsum : (μ k true).toReal + (μ k false).toReal = 1 := by
          have := congrArg ENNReal.toReal hsum_enn
          rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
            ENNReal.toReal_one] at this
        have hprob_true : (μ k true).toReal = 1 - (1 - ((1 : ℝ) / 2) ^ k) ^ s := by
          linarith [hμ k hkI]
        have hbern : 1 - (s : ℝ) * ((1 : ℝ) / 2) ^ k ≤ (1 - ((1 : ℝ) / 2) ^ k) ^ s := by
          have h1 : (-2 : ℝ) ≤ -((1 : ℝ) / 2) ^ k := by
            have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          have h2 := one_add_mul_le_pow h1 s
          rw [sub_eq_add_neg, sub_eq_add_neg]
          simpa [mul_neg] using h2
        have hpt_le : (μ k true).toReal ≤ ((1 : ℝ) / 2) ^ (k - k₀) := by
          have hs_R : (s : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hs_le_pow
          calc (μ k true).toReal
              = 1 - (1 - ((1 : ℝ) / 2) ^ k) ^ s := hprob_true
            _ ≤ (s : ℝ) * ((1 : ℝ) / 2) ^ k := by linarith
            _ ≤ (2 : ℝ) ^ k₀ * ((1 : ℝ) / 2) ^ k := by gcongr
            _ = (2 : ℝ) ^ k₀ * (((1 : ℝ) / 2) ^ k₀ * ((1 : ℝ) / 2) ^ (k - k₀)) := by
                rw [← pow_add, Nat.add_sub_of_le hkk₀]
            _ = ((1 : ℝ) / 2) ^ (k - k₀) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
        have hsq_le : Real.sqrt (μ k true).toReal ≤ r ^ (k - k₀) := by
          calc Real.sqrt (μ k true).toReal
              ≤ Real.sqrt (((1 : ℝ) / 2) ^ (k - k₀)) := Real.sqrt_le_sqrt hpt_le
            _ = r ^ (k - k₀) := by
                rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
                  ← pow_mul, mul_comm, pow_mul]
                congr 1
                dsimp only [r]
                rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        exact (bool_entropy_le_six_sqrt (μ k)).1.trans (by gcongr)
      let N : ℕ := Ihi.sup id + 1
      have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) :=
        geom_sum_le_inv_one_sub hr_pos.le hr_lt1 N
      have hsub_img : Ihi.image (fun k => k - k₀) ⊆ Finset.range N := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        rw [Finset.mem_range]
        have hk_le : k ≤ Ihi.sup id := Finset.le_sup (f := id) hk
        omega
      have hinj : Set.InjOn (fun k => k - k₀) (Ihi : Set ℕ) := by
        intro a ha b hb hab
        have ha' : k₀ ≤ a := (Finset.mem_filter.mp ha).2
        have hb' : k₀ ≤ b := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
      have hr_le : r ≤ 3 / 4 := by
        dsimp only [r]
        rw [div_le_iff₀ (by positivity)]
        have hsq : (1 : ℝ) ^ 2 ≤ ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hinv_le : 1 / (1 - r) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc ∑ k ∈ Ihi, Cslib.Probability.PMF.entropy (μ k)
          ≤ ∑ k ∈ Ihi, (6 * r ^ (k - k₀)) := Finset.sum_le_sum hterm
        _ = 6 * ∑ k ∈ Ihi, r ^ (k - k₀) := (Finset.mul_sum _ _ _).symm
        _ = 6 * ∑ j ∈ Ihi.image (fun k => k - k₀), r ^ j := by
            rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        _ ≤ 6 * ∑ j ∈ Finset.range N, r ^ j := by
            gcongr
        _ ≤ 6 * (1 / (1 - r)) := by gcongr
        _ ≤ 24 := by linarith
    -- Low scales `k < k₀`: `(μ k false).toReal ≤ exp(-2^(k₀ - 1 - k))`, geometric sum `≤ 12`
    have hlo_bound : ∑ k ∈ Ilo, Cslib.Probability.PMF.entropy (μ k) ≤ 12 := by
      by_cases hIlo_empty : Ilo = ∅
      · rw [hIlo_empty, Finset.sum_empty]; norm_num
      · obtain ⟨k_any, hk_any⟩ := Finset.nonempty_iff_ne_empty.mpr hIlo_empty
        have hk₀_pos : 1 ≤ k₀ := by
          have hk_lt : k_any < k₀ := (Finset.mem_filter.mp hk_any).2
          omega
        have hpow_lt_s : 2 ^ (k₀ - 1) < s := by
          have hlt : k₀ - 1 < Nat.clog 2 s := by omega
          exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
        have hexp_half : ∀ j : ℕ, Real.exp (-(2 : ℝ) ^ j / 2) ≤ ((1 : ℝ) / 2) ^ j := by
          intro j
          cases j with
          | zero => simp [Real.exp_le_one_iff]; norm_num
          | succ j' =>
            have h2j : 2 * (j' + 1) ≤ 2 ^ (j' + 1) := by
              clear * -
              induction j' with
              | zero => norm_num
              | succ m ih => rw [pow_succ]; omega
            have h2jR : (2 : ℝ) * ((j' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j' + 1) := by exact_mod_cast h2j
            have hlog2_le : Real.log 2 ≤ 1 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
            have hcmp : ((j' + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (j' + 1) / 2 := by
              have h1 : ((j' + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((j' + 1 : ℕ) : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hlog2_le (by positivity)
              linarith
            calc Real.exp (-(2 : ℝ) ^ (j' + 1) / 2)
                ≤ Real.exp (-(((j' + 1 : ℕ) : ℝ) * Real.log 2)) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = ((Real.exp (Real.log 2))⁻¹) ^ (j' + 1) := by
                  rw [Real.exp_neg, Real.exp_nat_mul, inv_pow]
              _ = ((1 : ℝ) / 2) ^ (j' + 1) := by
                  rw [Real.exp_log (by norm_num), one_div]
        have hterm : ∀ k ∈ Ilo,
            Cslib.Probability.PMF.entropy (μ k) ≤ 6 * ((1 : ℝ) / 2) ^ (k₀ - 1 - k) := by
          intro k hk
          have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
          have hk_lt : k < k₀ := (Finset.mem_filter.mp hk).2
          have hfalse_le : (μ k false).toReal ≤ Real.exp (-(2 : ℝ) ^ (k₀ - 1 - k)) := by
            rw [hμ k hkI]
            have h1 := one_sub_pow_le_exp (p := ((1 : ℝ) / 2) ^ k)
              (pow_le_one₀ (by norm_num) (by norm_num)) s
            refine h1.trans (Real.exp_le_exp.mpr ?_)
            have hs_ge : (2 : ℝ) ^ (k₀ - 1) ≤ (s : ℝ) := by exact_mod_cast hpow_lt_s.le
            have hmul_eq : (2 : ℝ) ^ (k₀ - 1) * ((1 : ℝ) / 2) ^ k = (2 : ℝ) ^ (k₀ - 1 - k) := by
              have hadd : k + (k₀ - 1 - k) = k₀ - 1 := by omega
              rw [← hadd, pow_add, mul_right_comm, ← mul_pow]
              norm_num
            have hprod : (2 : ℝ) ^ (k₀ - 1 - k) ≤ (s : ℝ) * ((1 : ℝ) / 2) ^ k := by
              rw [← hmul_eq]; gcongr
            linarith
          have hsq_le : Real.sqrt (μ k false).toReal ≤ ((1 : ℝ) / 2) ^ (k₀ - 1 - k) := by
            calc Real.sqrt (μ k false).toReal
                ≤ Real.sqrt (Real.exp (-(2 : ℝ) ^ (k₀ - 1 - k))) := Real.sqrt_le_sqrt hfalse_le
              _ = Real.exp (-(2 : ℝ) ^ (k₀ - 1 - k) / 2) := by
                  rw [← Real.exp_half]
              _ ≤ ((1 : ℝ) / 2) ^ (k₀ - 1 - k) := hexp_half (k₀ - 1 - k)
          exact (bool_entropy_le_six_sqrt (μ k)).2.trans (by gcongr)
        have hsub_img : Ilo.image (fun k => k₀ - 1 - k) ⊆ Finset.range k₀ := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          rw [Finset.mem_range]
          have : k < k₀ := (Finset.mem_filter.mp hk).2
          omega
        have hinj : Set.InjOn (fun k => k₀ - 1 - k) (Ilo : Set ℕ) := by
          intro a ha b hb hab
          have ha' : a < k₀ := (Finset.mem_filter.mp ha).2
          have hb' : b < k₀ := (Finset.mem_filter.mp hb).2
          dsimp only at hab
          omega
        have hgeom : ∑ j ∈ Finset.range k₀, ((1 : ℝ) / 2) ^ j ≤ 2 := by
          have h := geom_sum_le_inv_one_sub (r := (1 : ℝ) / 2) (by norm_num) (by norm_num) k₀
          norm_num at h
          exact h
        calc ∑ k ∈ Ilo, Cslib.Probability.PMF.entropy (μ k)
            ≤ ∑ k ∈ Ilo, (6 * ((1 : ℝ) / 2) ^ (k₀ - 1 - k)) := Finset.sum_le_sum hterm
          _ = 6 * ∑ k ∈ Ilo, ((1 : ℝ) / 2) ^ (k₀ - 1 - k) := (Finset.mul_sum _ _ _).symm
          _ = 6 * ∑ j ∈ Ilo.image (fun k => k₀ - 1 - k), ((1 : ℝ) / 2) ^ j := by
              rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
          _ ≤ 6 * ∑ j ∈ Finset.range k₀, ((1 : ℝ) / 2) ^ j := by
              gcongr
          _ ≤ 6 * 2 := by gcongr
          _ = 12 := by norm_num
    linarith

end EntropyTools

section MatchingLowerBound

/-- Disjoint vertex pairs `pair V i = (v_{2i}, v_{2i+1})` for `i : Fin (|V| / 2)`. -/
noncomputable def matchingPair (V : Type*) [Fintype V] (i : Fin (Fintype.card V / 2)) : V × V :=
  let e := (Fintype.equivFin V).symm
  (e ⟨2 * i.1, by omega⟩, e ⟨2 * i.1 + 1, by omega⟩)

lemma matchingPair_fst_ne_snd (V : Type*) [Fintype V] (i : Fin (Fintype.card V / 2)) :
    (matchingPair V i).1 ≠ (matchingPair V i).2 := by
  intro h
  have h1 := (Fintype.equivFin V).symm.injective h
  have h2 : 2 * i.1 = 2 * i.1 + 1 := congrArg Fin.val h1
  omega

lemma matchingPair_disjoint (V : Type*) [Fintype V] {i j : Fin (Fintype.card V / 2)}
    (hij : i ≠ j) :
    (matchingPair V i).1 ≠ (matchingPair V j).1 ∧
    (matchingPair V i).1 ≠ (matchingPair V j).2 ∧
    (matchingPair V i).2 ≠ (matchingPair V j).1 ∧
    (matchingPair V i).2 ≠ (matchingPair V j).2 := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have h1 := congrArg Fin.val ((Fintype.equivFin V).symm.injective h) <;>
    dsimp only at h1 <;> omega

/-- Matching graph on `V` whose edges are `{matchingPair V i | i ∈ X}`. -/
@[expose] noncomputable def matchingGraphOfPairs (V : Type*) [Fintype V]
    (X : Finset (Fin (Fintype.card V / 2))) : SimpleGraph V where
  Adj u v := ∃ i ∈ X,
    (u = (matchingPair V i).1 ∧ v = (matchingPair V i).2) ∨
    (u = (matchingPair V i).2 ∧ v = (matchingPair V i).1)
  symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ ⟨i, _, h⟩ => by
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact matchingPair_fst_ne_snd V i h2
    · exact matchingPair_fst_ne_snd V i h2.symm⟩

lemma isMatchingGraph_matchingGraphOfPairs (V : Type*) [Fintype V]
    (X : Finset (Fin (Fintype.card V / 2))) :
    IsMatchingGraph (matchingGraphOfPairs V X) := by
  intro v u w ⟨i, _, hi⟩ ⟨j, _, hj⟩
  by_cases hij : i = j
  · subst hij
    rcases hi with ⟨hv1, rfl⟩ | ⟨hv2, rfl⟩ <;> rcases hj with ⟨hv1', rfl⟩ | ⟨hv2', rfl⟩
    · rfl
    · exact (matchingPair_fst_ne_snd V i (hv1.symm.trans hv2')).elim
    · exact (matchingPair_fst_ne_snd V i (hv1'.symm.trans hv2)).elim
    · rfl
  · have hd := matchingPair_disjoint V hij
    rcases hi with ⟨hv1, _⟩ | ⟨hv2, _⟩ <;> rcases hj with ⟨hv1', _⟩ | ⟨hv2', _⟩
    · exact (hd.1 (hv1.symm.trans hv1')).elim
    · exact (hd.2.1 (hv1.symm.trans hv2')).elim
    · exact (hd.2.2.1 (hv2.symm.trans hv1')).elim
    · exact (hd.2.2.2 (hv2.symm.trans hv2')).elim

lemma isQuery_matchingGraphOfPairs_false_iff (V : Type*) [Fintype V] [DecidableEq V]
    (X : Finset (Fin (Fintype.card V / 2))) (Q : Finset V) :
    isQuery (matchingGraphOfPairs V X) Q = false ↔
      Disjoint (Finset.univ.filter fun i : Fin (Fintype.card V / 2) =>
        (matchingPair V i).1 ∈ Q ∧ (matchingPair V i).2 ∈ Q) X := by
  rw [isQuery_eq_false_iff, Finset.disjoint_left]
  constructor
  · intro h i hiQ hiX
    rcases (Finset.mem_filter.mp hiQ).2 with ⟨h1, h2⟩
    exact h _ h1 _ h2 ⟨i, hiX, Or.inl ⟨rfl, rfl⟩⟩
  · intro h a ha b hb ⟨i, hiX, hor⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩) hiX
    · exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha⟩) hiX

/-- Product subset distribution at scale `k` (`p_k = (1/2)^k`) over `Fin (|V| / 2)`. -/
noncomputable def matchingScaleDist (V : Type*) [Fintype V] (k : ℕ) :
    PMF (Finset (Fin (Fintype.card V / 2))) :=
  let p : ℝ≥0 := ⟨((1 : ℝ) / 2) ^ k, by positivity⟩
  have hp : p ≤ 1 := by
    change ((1 : ℝ) / 2) ^ k ≤ 1
    exact pow_le_one₀ (by norm_num) (by norm_num)
  subsetPMF p hp Finset.univ

private lemma matchingScaleDist_query_false_prob (V : Type*) [Fintype V] [DecidableEq V]
    (k : ℕ) (Q : Finset V) :
    (((matchingScaleDist V k).map fun X =>
        isQuery (matchingGraphOfPairs V X) Q) false).toReal =
      (1 - ((1 : ℝ) / 2) ^ k) ^
        (Finset.univ.filter fun i : Fin (Fintype.card V / 2) =>
          (matchingPair V i).1 ∈ Q ∧ (matchingPair V i).2 ∈ Q).card := by
  classical
  let hitQ : Finset (Fin (Fintype.card V / 2)) :=
    Finset.univ.filter fun i => (matchingPair V i).1 ∈ Q ∧ (matchingPair V i).2 ∈ Q
  have heq : (((matchingScaleDist V k).map fun X =>
      isQuery (matchingGraphOfPairs V X) Q) false).toReal =
      ((matchingScaleDist V k).toOuterMeasure
        {X | (∅ : Finset _) ⊆ X ∧ Disjoint hitQ X}).toReal := by
    have h1 : (((matchingScaleDist V k).map fun X =>
        isQuery (matchingGraphOfPairs V X) Q) false) =
        ((matchingScaleDist V k).map fun X =>
          isQuery (matchingGraphOfPairs V X) Q).toOuterMeasure {false} := by
      rw [PMF.toOuterMeasure_apply_singleton]
    rw [h1, PMF.toOuterMeasure_map_apply]
    congr 2
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.empty_subset,
      true_and]
    exact isQuery_matchingGraphOfPairs_false_iff V X Q
  rw [heq]
  unfold matchingScaleDist
  have hIE := subsetPMF_include_exclude
    (⟨((1 : ℝ) / 2) ^ k, by positivity⟩ : ℝ≥0)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (Finset.empty_subset _) (Finset.subset_univ hitQ) (Finset.disjoint_empty_left _)
  rw [hIE]
  simp [hitQ]
  rfl

/-- Per-scale distributional success bound via heavy/light transcript splitting and Shannon
entropy (`k ≥ 1`). -/
private lemma det_matching_scale_bound {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (alg : DetNonAdaptiveAlg V (Option (Sym2 V))) :
    ((matchingScaleDist V k).toOuterMeasure
      {X | FindsEdge (matchingGraphOfPairs V X) (alg.eval (matchingGraphOfPairs V X))}).toReal ≤
      Real.exp (-((Fintype.card V / 2 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ k) +
      (2 : ℝ) ^ (-(k : ℝ) / 2) +
      (2 / (k : ℝ)) *
        ∑ j : Fin alg.numQueries,
          Cslib.Probability.PMF.entropy
            ((matchingScaleDist V k).map fun X =>
              isQuery (matchingGraphOfPairs V X) (alg.queries j)) := by
  classical
  set m := Fintype.card V / 2
  set ν := matchingScaleDist V k
  let A : Finset (Fin m) → (Fin alg.numQueries → Bool) :=
    fun X => alg.answers (matchingGraphOfPairs V X)
  let PA : PMF (Fin alg.numQueries → Bool) := ν.map A
  let thresh : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
  let Heavy : Finset (Fin alg.numQueries → Bool) :=
    Finset.univ.filter fun a => thresh ≤ (PA a).toReal
  let E_empty : Set (Finset (Fin m)) := {X | X = ∅}
  let E_heavy : Set (Finset (Fin m)) :=
    {X | X ≠ ∅ ∧ A X ∈ Heavy ∧
      FindsEdge (matchingGraphOfPairs V X) (alg.eval (matchingGraphOfPairs V X))}
  let E_light : Set (Finset (Fin m)) := {X | A X ∉ Heavy}
  have hcov : {X | FindsEdge (matchingGraphOfPairs V X) (alg.eval (matchingGraphOfPairs V X))} ⊆
      E_empty ∪ E_heavy ∪ E_light := by
    intro X hfe
    by_cases h0 : X = ∅
    · exact Or.inl (Or.inl h0)
    · by_cases hH : A X ∈ Heavy
      · exact Or.inl (Or.inr ⟨h0, hH, hfe⟩)
      · exact Or.inr hH
  have hunion : (ν.toOuterMeasure
      {X | FindsEdge (matchingGraphOfPairs V X) (alg.eval (matchingGraphOfPairs V X))}).toReal ≤
      (ν.toOuterMeasure E_empty).toReal +
      (ν.toOuterMeasure E_heavy).toReal +
      (ν.toOuterMeasure E_light).toReal := by
    have h1 : ν.toOuterMeasure
        {X | FindsEdge (matchingGraphOfPairs V X) (alg.eval (matchingGraphOfPairs V X))} ≤
        ν.toOuterMeasure E_empty + ν.toOuterMeasure E_heavy + ν.toOuterMeasure E_light := by
      calc ν.toOuterMeasure _
          ≤ ν.toOuterMeasure (E_empty ∪ E_heavy ∪ E_light) := ν.toOuterMeasure.mono hcov
        _ ≤ ν.toOuterMeasure (E_empty ∪ E_heavy) + ν.toOuterMeasure E_light :=
            MeasureTheory.measure_union_le _ _
        _ ≤ ν.toOuterMeasure E_empty + ν.toOuterMeasure E_heavy + ν.toOuterMeasure E_light := by
            gcongr; exact MeasureTheory.measure_union_le _ _
    have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top ν E_empty
    have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top ν E_heavy
    have hne3 := Cslib.Probability.PMF.toOuterMeasure_ne_top ν E_light
    have h12 : ν.toOuterMeasure E_empty + ν.toOuterMeasure E_heavy ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩
    have h123 : ν.toOuterMeasure E_empty + ν.toOuterMeasure E_heavy +
        ν.toOuterMeasure E_light ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h12, hne3⟩
    have hmono := ENNReal.toReal_mono h123 h1
    rwa [ENNReal.toReal_add h12 hne3, ENNReal.toReal_add hne1 hne2] at hmono
  -- (1) Empty event
  have hbound_empty : (ν.toOuterMeasure E_empty).toReal ≤
      Real.exp (-(m : ℝ) * ((1 : ℝ) / 2) ^ k) := by
    have hsub : E_empty ⊆ {X | (∅ : Finset (Fin m)) ⊆ X ∧ Disjoint Finset.univ X} := by
      intro X hX; rw [Set.mem_ofPred_eq] at hX ⊢; subst hX; simp
    have hIE := subsetPMF_include_exclude
      (⟨((1 : ℝ) / 2) ^ k, by positivity⟩ : ℝ≥0)
      (pow_le_one₀ (by norm_num) (by norm_num))
      (A := (Finset.univ : Finset (Fin m))) (I := ∅) (O := Finset.univ)
      (Finset.empty_subset _) Finset.Subset.rfl (Finset.disjoint_empty_left _)
    calc (ν.toOuterMeasure E_empty).toReal
        ≤ (ν.toOuterMeasure {X | (∅ : Finset (Fin m)) ⊆ X ∧ Disjoint Finset.univ X}).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (ν.toOuterMeasure.mono hsub)
      _ = (1 - ((1 : ℝ) / 2) ^ k) ^ m := by
          have hν_eq : ν = subsetPMF (⟨((1 : ℝ) / 2) ^ k, by positivity⟩ : ℝ≥0)
              (pow_le_one₀ (by norm_num) (by norm_num)) (Finset.univ : Finset (Fin m)) := rfl
          rw [hν_eq, hIE]
          simp
          rfl
      _ ≤ Real.exp (-(m : ℝ) * ((1 : ℝ) / 2) ^ k) :=
          one_sub_pow_le_exp (pow_le_one₀ (by norm_num) (by norm_num)) m
  -- (2) Heavy event
  have hbound_heavy : (ν.toOuterMeasure E_heavy).toReal ≤ thresh := by
    let slice (a : Fin alg.numQueries → Bool) : Set (Finset (Fin m)) :=
      {X | X ≠ ∅ ∧ A X = a ∧ FindsEdge (matchingGraphOfPairs V X) (alg.decode a)}
    have hsub_h : E_heavy ⊆ ⋃ a ∈ Heavy, slice a := by
      intro X ⟨hX0, hH, hfe⟩
      exact Set.mem_biUnion hH ⟨hX0, rfl, hfe⟩
    have hslice_le : ∀ a ∈ Heavy, (ν.toOuterMeasure (slice a)).toReal ≤ ((1 : ℝ) / 2) ^ k := by
      intro a _
      cases hout : alg.decode a with
      | none =>
        have hem : slice a = ∅ := by
          ext X; simp only [slice, hout, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hX0, _, hfe⟩
          rcases Finset.nonempty_iff_ne_empty.mpr hX0 with ⟨i, hi⟩
          have hne : (matchingGraphOfPairs V X).edgeSet.Nonempty :=
            ⟨s((matchingPair V i).1, (matchingPair V i).2), i, hi, Or.inl ⟨rfl, rfl⟩⟩
          have := hfe.2 hne
          simp at this
        rw [hem, show ν.toOuterMeasure ∅ = 0 from ν.toOuterMeasure.empty, ENNReal.toReal_zero]
        positivity
      | some e =>
        by_cases hex : ∃ i : Fin m, e = s((matchingPair V i).1, (matchingPair V i).2)
        · rcases hex with ⟨i, hi_eq⟩
          have hsub_i : slice a ⊆ {X | ({i} : Finset (Fin m)) ⊆ X ∧ Disjoint (∅ : Finset _) X} := by
            intro X ⟨_, _, hfe⟩
            have he_mem : e ∈ (matchingGraphOfPairs V X).edgeSet := hfe.1 e hout
            rw [hi_eq] at he_mem
            rcases he_mem with ⟨j, hjX, hor⟩
            have hij : j = i := by
              by_contra hne
              have hd := matchingPair_disjoint V hne
              rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hd.1 h1.symm
              · exact hd.2.2.1 h1.symm
            subst hij
            exact ⟨Finset.singleton_subset_iff.mpr hjX, Finset.disjoint_empty_left _⟩
          have hIE := subsetPMF_include_exclude
            (⟨((1 : ℝ) / 2) ^ k, by positivity⟩ : ℝ≥0)
            (pow_le_one₀ (by norm_num) (by norm_num))
            (A := (Finset.univ : Finset (Fin m))) (I := {i}) (O := ∅)
            (Finset.subset_univ {i}) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
          calc (ν.toOuterMeasure (slice a)).toReal
              ≤ (ν.toOuterMeasure {X | ({i} : Finset (Fin m)) ⊆ X ∧
                  Disjoint (∅ : Finset _) X}).toReal :=
                ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                  (ν.toOuterMeasure.mono hsub_i)
            _ = ((1 : ℝ) / 2) ^ k := by
                have hν_eq : ν = subsetPMF (⟨((1 : ℝ) / 2) ^ k, by positivity⟩ : ℝ≥0)
                    (pow_le_one₀ (by norm_num) (by norm_num)) (Finset.univ : Finset (Fin m)) := rfl
                rw [hν_eq, hIE]
                simp
                rfl
        · have hem : slice a = ∅ := by
            ext X; simp only [slice, hout, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, _, hfe⟩
            have he_mem : e ∈ (matchingGraphOfPairs V X).edgeSet := hfe.1 e rfl
            induction e using Sym2.ind with
            | _ u v =>
              rcases he_mem with ⟨i, _, hor⟩
              rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hex ⟨i, rfl⟩
              · exact hex ⟨i, Sym2.eq_swap⟩
          rw [hem, show ν.toOuterMeasure ∅ = 0 from ν.toOuterMeasure.empty, ENNReal.toReal_zero]
          positivity
    have hcard_heavy : (Heavy.card : ℝ) * thresh ≤ 1 := by
      have h1 : (Heavy.card : ℝ) * thresh ≤ ∑ a ∈ Heavy, (PA a).toReal := by
        calc (Heavy.card : ℝ) * thresh
            = ∑ _a ∈ Heavy, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ Heavy, (PA a).toReal :=
              Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
      have h2 : ∑ a ∈ Heavy, (PA a).toReal ≤ ∑ a : Fin alg.numQueries → Bool, (PA a).toReal :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
      have h3 : ∑ a : Fin alg.numQueries → Bool, (PA a).toReal = 1 := by
        have hts := PA.tsum_coe
        rw [tsum_fintype] at hts
        have := congrArg ENNReal.toReal hts
        rwa [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top PA a), ENNReal.toReal_one] at this
      linarith
    have hpow_prod : thresh * thresh = ((1 : ℝ) / 2) ^ k := by
      dsimp only [thresh]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hsum : -(k : ℝ) / 2 + -(k : ℝ) / 2 = -(k : ℝ) := by ring
      rw [hsum, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    calc (ν.toOuterMeasure E_heavy).toReal
        ≤ (ν.toOuterMeasure (⋃ a ∈ Heavy, slice a)).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (ν.toOuterMeasure.mono hsub_h)
      _ ≤ ∑ a ∈ Heavy, (ν.toOuterMeasure (slice a)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le ν Heavy slice
      _ ≤ ∑ _a ∈ Heavy, ((1 : ℝ) / 2) ^ k := Finset.sum_le_sum hslice_le
      _ = (Heavy.card : ℝ) * ((1 : ℝ) / 2) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Heavy.card : ℝ) * thresh) * thresh := by rw [← hpow_prod]; ring
      _ ≤ 1 * thresh := by gcongr
      _ = thresh := one_mul _
  -- (3) Light event via surprisal & entropy subadditivity
  have hbound_light : (ν.toOuterMeasure E_light).toReal ≤
      (2 / (k : ℝ)) *
        ∑ j : Fin alg.numQueries,
          Cslib.Probability.PMF.entropy
            (ν.map fun X => isQuery (matchingGraphOfPairs V X) (alg.queries j)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hmeas_eq : (ν.toOuterMeasure E_light).toReal =
        ∑ a ∈ Finset.univ.filter (fun a => a ∉ Heavy), (PA a).toReal := by
      have h1 : ν.toOuterMeasure E_light = PA.toOuterMeasure {a | a ∉ Heavy} := by
        rw [PMF.toOuterMeasure_map_apply]; rfl
      rw [h1, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      trans ∑ a : Fin alg.numQueries → Bool, if a ∉ Heavy then (PA a).toReal else 0
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> rfl
      · rw [Finset.sum_filter]
    have hmarkov : ((k : ℝ) / 2) * (ν.toOuterMeasure E_light).toReal ≤
        Cslib.Probability.PMF.entropy PA := by
      rw [hmeas_eq, Cslib.Probability.PMF.entropy_eq_sum_surprisal, Finset.mul_sum]
      calc ∑ a ∈ Finset.univ.filter (fun a => a ∉ Heavy), ((k : ℝ) / 2) * (PA a).toReal
          ≤ ∑ a ∈ Finset.univ.filter (fun a => a ∉ Heavy),
              (PA a).toReal * Cslib.Probability.PMF.surprisal PA a := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hnotH : a ∉ Heavy := (Finset.mem_filter.mp ha).2
            by_cases hsupp : a ∈ PA.support
            · have hlt : (PA a).toReal < thresh := by
                simpa [Heavy] using hnotH
              have hsurp : (k : ℝ) / 2 < Cslib.Probability.PMF.surprisal PA a := by
                by_contra hle; push Not at hle
                have hge := (Cslib.Probability.PMF.surprisal_le_iff_mass_ge PA a hsupp
                  (bound := (k : ℝ) / 2)).mp hle
                have heq : (2 : ℝ) ^ (-((k : ℝ) / 2)) = thresh := by
                  dsimp only [thresh]; congr 1; ring
                rw [heq] at hge
                linarith
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hsurp.le ENNReal.toReal_nonneg
            · have hp0 : (PA a).toReal = 0 := by
                have : PA a = 0 := by simpa [PMF.mem_support_iff] using hsupp
                simp [this]
              simp [hp0]
        _ ≤ ∑ a : Fin alg.numQueries → Bool,
              (PA a).toReal * Cslib.Probability.PMF.surprisal PA a :=
            Finset.sum_le_univ_sum_of_nonneg fun a =>
              mul_nonneg ENNReal.toReal_nonneg (Cslib.Probability.PMF.surprisal_nonneg PA a)
    have hsubadd : Cslib.Probability.PMF.entropy PA ≤
        ∑ j : Fin alg.numQueries,
          Cslib.Probability.PMF.entropy
            (ν.map fun X => isQuery (matchingGraphOfPairs V X) (alg.queries j)) :=
      entropy_pi_le_sum ν alg.numQueries
        (fun j X => isQuery (matchingGraphOfPairs V X) (alg.queries j))
    have hmul_le : ((k : ℝ) / 2) * (ν.toOuterMeasure E_light).toReal ≤
        ∑ j : Fin alg.numQueries,
          Cslib.Probability.PMF.entropy
            (ν.map fun X => isQuery (matchingGraphOfPairs V X) (alg.queries j)) :=
      hmarkov.trans hsubadd
    calc (ν.toOuterMeasure E_light).toReal
        = (2 / (k : ℝ)) * (((k : ℝ) / 2) * (ν.toOuterMeasure E_light).toReal) := by
          field_simp [hk_pos.ne']
      _ ≤ (2 / (k : ℝ)) * _ := by gcongr
  linarith

/-- Yao hard distribution over Matching graphs on `V` (`|V| ≥ 32`): choose scale `k` uniformly
from `I = {K₁ + 1, ..., K₂}` (`K₁ = ⌊¼ log₂ m⌋`, `K₂ = ⌊½ log₂ m⌋`, `m = ⌊n/2⌋`), sample
`X ~ 𝓤_{2^(-k)}([m])`, and output `matchingGraphOfPairs V X`. -/
noncomputable def matchingLowerBoundDist (V : Type*) [Fintype V] (hn : 32 ≤ Fintype.card V) :
    PMF (SimpleGraph V) := by
  let m := Fintype.card V / 2
  let K₁ := Nat.log 2 m / 4
  let K₂ := Nat.log 2 m / 2
  let I : Finset ℕ := Finset.Ico (K₁ + 1) (K₂ + 1)
  have hlog_ge4 : 4 ≤ Nat.log 2 m := by
    have hm16 : 16 ≤ m := by omega
    calc 4 = Nat.log 2 (2 ^ 4) := (Nat.log_pow (by norm_num) 4).symm
      _ ≤ Nat.log 2 m := Nat.log_mono_right (by omega)
  have hI_ne : I.Nonempty := by
    refine ⟨K₁ + 1, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
    omega
  have : Nonempty {k : ℕ // k ∈ I} := Finset.nonempty_coe_sort.mpr hI_ne
  exact (Cslib.Probability.PMF.uniformOfFintype {k : ℕ // k ∈ I}).bind fun k =>
    (matchingScaleDist V k.1).map (matchingGraphOfPairs V)

lemma matchingLowerBoundDist_support (V : Type*) [Fintype V] (hn : 32 ≤ Fintype.card V) :
    ∀ G ∈ (matchingLowerBoundDist V hn).support, IsMatchingGraph G := by
  intro G hG
  unfold matchingLowerBoundDist at hG
  rw [PMF.mem_support_bind_iff] at hG
  rcases hG with ⟨k, _, hG⟩
  rw [PMF.mem_support_map_iff] at hG
  rcases hG with ⟨X, _, rfl⟩
  exact isMatchingGraph_matchingGraphOfPairs V X

/-- **Lemma `\label{lem:Lmatching}` (randomized part)** (`main.tex:629-641`, Kawachi et al. 2012):
Any randomized non-adaptive IS algorithm that finds an edge in every hidden Matching graph with
constant success probability `1 - ε > 0` (failure probability `≤ ε < 1`) requires `Ω(log₂² n)`
queries. -/
theorem lemma_rand_matching_lower {ε : ℝ} (hε : ε < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (μ : RandNonAdaptiveAlg V (Option (Sym2 V))) (q : ℕ),
        RandQueryBound μ q → RandFindsEdge μ {G | IsMatchingGraph G} ε →
        c * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (q : ℝ) := by
  classical
  let δ : ℝ := 1 - ε
  have hδ : 0 < δ := by linarith
  -- Choose `Kmin` large enough: `2^(-Kmin / 2) ≤ δ / 4`, `exp(-2^(2*Kmin)) ≤ δ / 4`, `Kmin ≥ 4`.
  let Kmin : ℕ := max 4 (Nat.ceil (2 * Real.logb 2 (4 / δ)))
  let N : ℕ := 2 * 2 ^ (4 * Kmin)
  refine ⟨δ / 24000, by positivity, N, ?_⟩
  intro V _ hn μ q hq hsolve
  set n := Fintype.card V
  set m := n / 2
  set L := Nat.log 2 m
  set K₁ := L / 4
  set K₂ := L / 2
  let I : Finset ℕ := Finset.Ico (K₁ + 1) (K₂ + 1)
  have hKmin_ge4 : 4 ≤ Kmin := le_max_left _ _
  have hm_ge : 2 ^ (4 * Kmin) ≤ m := by
    have : 2 * 2 ^ (4 * Kmin) ≤ n := hn
    omega
  have hL_ge : 4 * Kmin ≤ L := by
    calc 4 * Kmin = Nat.log 2 (2 ^ (4 * Kmin)) := (Nat.log_pow (by norm_num) _).symm
      _ ≤ Nat.log 2 m := Nat.log_mono_right hm_ge
  have hK1_ge : Kmin ≤ K₁ := by omega
  have hn32 : 32 ≤ n := by
    have h2_16 : 16 ≤ 2 ^ (4 * Kmin) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * Kmin) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hI_card : I.card = K₂ - K₁ := by simp [I]
  have hI_ne : I.Nonempty := by
    refine ⟨K₁ + 1, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩; omega
  have hneI : Nonempty {k : ℕ // k ∈ I} := Finset.nonempty_coe_sort.mpr hI_ne
  obtain ⟨alg, halg_q, halg_err⟩ := exists_det_of_randFindsEdge hsolve hq
    (matchingLowerBoundDist V hn32) (matchingLowerBoundDist_support V hn32)
  -- Express success probability as average over `k ∈ I`
  have hsucc_ge : δ ≤ ((matchingLowerBoundDist V hn32).toOuterMeasure
      {G | FindsEdge G (alg.eval G)}).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (matchingLowerBoundDist V hn32) {G | FindsEdge G (alg.eval G)}
    change ((matchingLowerBoundDist V hn32).toOuterMeasure {G | FindsEdge G (alg.eval G)}).toReal +
      ((matchingLowerBoundDist V hn32).toOuterMeasure {G | ¬ FindsEdge G (alg.eval G)}).toReal = 1
      at hadd
    linarith
  have hbind : ((matchingLowerBoundDist V hn32).toOuterMeasure
      {G | FindsEdge G (alg.eval G)}).toReal =
      ((I.card : ℝ)⁻¹) * ∑ k ∈ I, ((matchingScaleDist V k).toOuterMeasure
        {X | FindsEdge (matchingGraphOfPairs V X)
          (alg.eval (matchingGraphOfPairs V X))}).toReal := by
    unfold matchingLowerBoundDist
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    trans ∑ k : {k : ℕ // k ∈ I},
        ((I.card : ℝ)⁻¹) * ((matchingScaleDist V k.1).toOuterMeasure
          {X | FindsEdge (matchingGraphOfPairs V X)
            (alg.eval (matchingGraphOfPairs V X))}).toReal
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_coe]
      rfl
    · rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_coe_sort I fun k =>
        ((matchingScaleDist V k).toOuterMeasure
          {X | FindsEdge (matchingGraphOfPairs V X)
            (alg.eval (matchingGraphOfPairs V X))}).toReal
  -- Bound each term in `∑ k ∈ I` via `det_matching_scale_bound`
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_ne.card_pos
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (show 0 < K₁ by omega)
  have hper_k : ∀ k ∈ I,
      ((matchingScaleDist V k).toOuterMeasure
        {X | FindsEdge (matchingGraphOfPairs V X) (alg.eval (matchingGraphOfPairs V X))}).toReal ≤
      Real.exp (-((2 : ℝ) ^ (2 * K₁))) + (2 : ℝ) ^ (-(K₁ : ℝ) / 2) +
      (2 / (K₁ : ℝ)) *
        ∑ j : Fin alg.numQueries,
          Cslib.Probability.PMF.entropy
            ((matchingScaleDist V k).map fun X =>
              isQuery (matchingGraphOfPairs V X) (alg.queries j)) := by
    intro k hk
    have hk_lo : K₁ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_hi : k ≤ K₂ := Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2
    have h1 := det_matching_scale_bound (show 1 ≤ k by omega) alg
    -- Bound `m * (1/2)^k ≥ 2^(2*K₁)` since `m ≥ 2^L` and `k ≤ K₂ ≤ L - 2*K₁`
    have hm_pow : (2 : ℝ) ^ (2 * K₁) ≤ (m : ℝ) * ((1 : ℝ) / 2) ^ k := by
      have hm_geL : (2 : ℝ) ^ L ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
      have hpow_le : (2 : ℝ) ^ (2 * K₁ + k) ≤ (2 : ℝ) ^ L :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (2 * K₁)
          = (2 : ℝ) ^ (2 * K₁ + k) * ((1 : ℝ) / 2) ^ k := by
            rw [pow_add, mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ L * ((1 : ℝ) / 2) ^ k := by gcongr
        _ ≤ (m : ℝ) * ((1 : ℝ) / 2) ^ k := by gcongr
    have hexp_le : Real.exp (-(m : ℝ) * ((1 : ℝ) / 2) ^ k) ≤ Real.exp (-((2 : ℝ) ^ (2 * K₁))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow2_le : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (2 : ℝ) ^ (-(K₁ : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show K₁ ≤ k by omega)
      linarith
    have hdiv_le : 2 / (k : ℝ) ≤ 2 / (K₁ : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hK1_pos
      exact_mod_cast (show K₁ ≤ k by omega)
    have hsum_nn : 0 ≤ ∑ j : Fin alg.numQueries,
        Cslib.Probability.PMF.entropy
          ((matchingScaleDist V k).map fun X =>
            isQuery (matchingGraphOfPairs V X) (alg.queries j)) :=
      Finset.sum_nonneg fun j _ => Cslib.Probability.PMF.entropy_nonneg _
    have h3 : (2 / (k : ℝ)) * _ ≤ (2 / (K₁ : ℝ)) * _ :=
      mul_le_mul_of_nonneg_right hdiv_le hsum_nn
    linarith
  -- Swap sums over `k ∈ I` and `j : Fin alg.numQueries`, then apply `sum_or_entropy_le_36`!
  have hsum_ent :
      ∑ k ∈ I, ∑ j : Fin alg.numQueries,
        Cslib.Probability.PMF.entropy
          ((matchingScaleDist V k).map fun X =>
            isQuery (matchingGraphOfPairs V X) (alg.queries j)) ≤
      36 * (alg.numQueries : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin alg.numQueries, ∑ k ∈ I,
          Cslib.Probability.PMF.entropy
            ((matchingScaleDist V k).map fun X =>
              isQuery (matchingGraphOfPairs V X) (alg.queries j))
        ≤ ∑ _j : Fin alg.numQueries, (36 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact sum_or_entropy_le_36
            (Finset.univ.filter fun i : Fin m =>
              (matchingPair V i).1 ∈ alg.queries j ∧ (matchingPair V i).2 ∈ alg.queries j).card
            I
            (fun k => (matchingScaleDist V k).map fun X =>
              isQuery (matchingGraphOfPairs V X) (alg.queries j))
            (fun k _ => matchingScaleDist_query_false_prob V k (alg.queries j))
      _ = 36 * (alg.numQueries : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have havg : δ ≤ Real.exp (-((2 : ℝ) ^ (2 * K₁))) + (2 : ℝ) ^ (-(K₁ : ℝ) / 2) +
      72 * (alg.numQueries : ℝ) / ((I.card : ℝ) * (K₁ : ℝ)) := by
    set S_ent : ℝ := ∑ k ∈ I, ∑ j : Fin alg.numQueries,
      Cslib.Probability.PMF.entropy
        ((matchingScaleDist V k).map fun X =>
          isQuery (matchingGraphOfPairs V X) (alg.queries j))
    have hsum_step := Finset.sum_le_sum hper_k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hsum_step
    have hmul := mul_le_mul_of_nonneg_left hsum_step (inv_nonneg.mpr hI_pos.le)
    rw [← hbind] at hmul
    have hterm3 : ((I.card : ℝ)⁻¹) * ((2 / (K₁ : ℝ)) * S_ent) ≤
        72 * (alg.numQueries : ℝ) / ((I.card : ℝ) * (K₁ : ℝ)) := by
      have h1 : (2 / (K₁ : ℝ)) * S_ent ≤ (2 / (K₁ : ℝ)) * (36 * (alg.numQueries : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_ent (by positivity)
      calc ((I.card : ℝ)⁻¹) * ((2 / (K₁ : ℝ)) * S_ent)
          ≤ ((I.card : ℝ)⁻¹) * ((2 / (K₁ : ℝ)) * (36 * (alg.numQueries : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 72 * (alg.numQueries : ℝ) / ((I.card : ℝ) * (K₁ : ℝ)) := by
            field_simp [hI_pos.ne', hK1_pos.ne']; ring
    have hclean : ((I.card : ℝ)⁻¹) * ((I.card : ℝ) * Real.exp (-((2 : ℝ) ^ (2 * K₁))) +
        (I.card : ℝ) * (2 : ℝ) ^ (-(K₁ : ℝ) / 2) +
        (2 / (K₁ : ℝ)) * S_ent) =
        Real.exp (-((2 : ℝ) ^ (2 * K₁))) + (2 : ℝ) ^ (-(K₁ : ℝ) / 2) +
        ((I.card : ℝ)⁻¹) * ((2 / (K₁ : ℝ)) * S_ent) := by
      field_simp [hI_pos.ne']
    rw [hclean] at hmul
    linarith
  -- Show both error terms are `≤ δ / 4`
  have h2pow_le : (2 : ℝ) ^ (-(K₁ : ℝ) / 2) ≤ δ / 4 := by
    have hK_ge_log : 2 * Real.logb 2 (4 / δ) ≤ (K₁ : ℝ) := by
      have h1 : Nat.ceil (2 * Real.logb 2 (4 / δ)) ≤ Kmin := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast (h1.trans hK1_ge))
    calc (2 : ℝ) ^ (-(K₁ : ℝ) / 2)
        ≤ (2 : ℝ) ^ (-Real.logb 2 (4 / δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ Real.logb 2 (4 / δ))⁻¹ := Real.rpow_neg (by norm_num) _
      _ = (4 / δ)⁻¹ := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = δ / 4 := by field_simp
  have hexp_le : Real.exp (-((2 : ℝ) ^ (2 * K₁))) ≤ δ / 4 := by
    have hge : (K₁ : ℝ) / 2 * Real.log 2 ≤ (2 : ℝ) ^ (2 * K₁) := by
      have hlog2 : Real.log 2 ≤ 1 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
      have hlin : (K₁ : ℝ) ≤ (2 : ℝ) ^ (2 * K₁) := by
        have hnat : K₁ ≤ 2 ^ (2 * K₁) := by
          have : K₁ < 2 ^ K₁ := Nat.lt_two_pow_self
          have : 2 ^ K₁ ≤ 2 ^ (2 * K₁) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hnat
      nlinarith
    calc Real.exp (-((2 : ℝ) ^ (2 * K₁)))
        ≤ Real.exp (-((K₁ : ℝ) / 2 * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 : ℝ) ^ (-(K₁ : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
      _ ≤ δ / 4 := h2pow_le
  -- Conclude `q ≥ (δ / 144) * |I| * K₁ ≥ (δ / 6000) * (log₂ n)^2`
  have hq_ge : δ / 144 * ((I.card : ℝ) * (K₁ : ℝ)) ≤ (alg.numQueries : ℝ) := by
    have h1 : δ / 2 ≤ 72 * (alg.numQueries : ℝ) / ((I.card : ℝ) * (K₁ : ℝ)) := by linarith
    have h2 := (le_div_iff₀ (mul_pos hI_pos hK1_pos)).mp h1
    linarith
  have hlog_le : Real.logb 2 (n : ℝ) ≤ (L : ℝ) + 3 := by
    have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hn_lt : n ≤ 2 ^ (L + 2) := by rw [pow_succ]; omega
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by exact_mod_cast hn_lt
    calc Real.logb 2 (n : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (L + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < n by omega)) h1
      _ = ((L + 2 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ (L : ℝ) + 3 := by push_cast; linarith
  have hlog_le_2L : Real.logb 2 (n : ℝ) ≤ 2 * (L : ℝ) := by
    have hL16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 16 ≤ L by omega)
    linarith
  have hIK_ge : (L : ℝ) ^ 2 / 40 ≤ (I.card : ℝ) * (K₁ : ℝ) := by
    have hK1_lb : (L : ℝ) / 5 ≤ (K₁ : ℝ) := by
      have : L ≤ 5 * K₁ := by omega
      have : (L : ℝ) ≤ 5 * (K₁ : ℝ) := by exact_mod_cast this
      linarith
    have hI_lb : (L : ℝ) / 8 ≤ (I.card : ℝ) := by
      rw [hI_card]
      have : L ≤ 8 * (K₂ - K₁) := by omega
      have : (L : ℝ) ≤ 8 * ((K₂ - K₁ : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc (L : ℝ) ^ 2 / 40 = ((L : ℝ) / 8) * ((L : ℝ) / 5) := by ring
      _ ≤ (I.card : ℝ) * (K₁ : ℝ) := by gcongr
  have hfinal : δ / 24000 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (alg.numQueries : ℝ) := by
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
    have hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
      calc (Real.logb 2 (n : ℝ)) ^ 2 ≤ (2 * (L : ℝ)) ^ 2 := by gcongr
        _ = 4 * (L : ℝ) ^ 2 := by ring
    calc δ / 24000 * (Real.logb 2 (n : ℝ)) ^ 2
        ≤ δ / 24000 * (4 * (L : ℝ) ^ 2) := by gcongr
      _ = (4 * 40 / 24000) * δ * ((L : ℝ) ^ 2 / 40) := by ring
      _ ≤ (δ / 144) * ((L : ℝ) ^ 2 / 40) := by
          have : (4 * 40 / 24000 : ℝ) * δ ≤ δ / 144 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (δ / 144) * ((I.card : ℝ) * (K₁ : ℝ)) := by gcongr
      _ ≤ (alg.numQueries : ℝ) := hq_ge
  exact hfinal.trans (by exact_mod_cast halg_q)

end MatchingLowerBound

end Papers.arxiv_2207_02344
