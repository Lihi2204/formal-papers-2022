module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_06268.Assignment
public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.LowerBoundProcedure
public import Papers.arxiv_2203_06268.OddEntropyBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_06268.EntropyBound
import Papers.arxiv_2203_06268.PrimeConstant
import Papers.arxiv_2203_06268.UpperBound

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Pair-Bucket Factorial Ratio Bound for Balanced Assignments

This module proves the Stirling comparison bound
`Papers.arxiv_2203_06268.eventually_prod_beta_factorial_ratio_ge` relating the reconstruction
factorials $\beta_*^{(1)}!\,\beta_*^{(2)}!\prod_{(S_1, S_2)} \beta(S_1, S_2)!^2$ of a balanced
assignment `A` (`IsBalancedTemplate n A`) to the joint odd-prime entropy product and the
matching lower-bound weight $M_\beta$ in Section 3.2 (lines 458–460) of Ashwin Sah and
Mehtaab Sawhney, *Enumerating coprime permutations* (arXiv:2203.06268).

## Source correspondence

Formalizes the pair-bucket Stirling comparison in Section 3.2 (lines 458–460) of
`main.tex` (arXiv:2203.06268).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha

section PairFactorialAlgebra

private lemma sum_jointOddWeight_disjPairs (n : ℕ) :
    ∑ p ∈ disjPairs n, jointOddWeight n p.1 p.2 = 1 := by
  have hsum : ∑ p ∈ disjPairs n, jointOddWeight n p.1 p.2 =
      ∑ S₁ ∈ (oddPrimesW n).powerset,
        ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset, jointOddWeight n S₁ S₂ := by
    rw [disjPairs_def, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1; ext S₂
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩, fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩⟩
  rw [hsum, sum_jointOddWeight]

private lemma prod_rpow_disjPairs_const {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_beta_le_n {n : ℕ} {A : BalancedAssignment n} (hA : IsBalancedTemplate n A) :
    ∑ p ∈ disjSmallOddPairs n, A.β p.1 p.2 ≤ n := by
  let B : Finset ℕ × Finset ℕ → Finset ℕ := fun p ↦
    (Finset.Icc 1 n).filter (fun m₁ ↦
      m₁ ∈ classB n p.1 ∧ ∃ hm : m₁ ∈ Finset.Icc 1 n, A.φ₁ ⟨m₁, hm⟩ = some p.2)
  have hcard : ∀ p ∈ disjSmallOddPairs n, A.β p.1 p.2 = (B p).card := fun p hp ↦ by
    obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, _⟩ := mem_disjSmallOddPairs.mp hp
    rw [(hA.2.2.2.2.2.1 p.1 p.2 hS₁sub hS₂sub hS₁card hS₂card).1]
    refine Finset.card_bij (fun x _ ↦ (x : ℕ))
      (fun x hx ↦ by
        obtain ⟨hxB, hxφ⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨x.2, hxB, x.2, hxφ⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m₁ hm₁ ↦ by
        obtain ⟨hmI, hmB, _, hφ⟩ := Finset.mem_filter.mp hm₁
        exact ⟨⟨m₁, hmI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmB, hφ⟩, rfl⟩)
  have hdisj : ∀ p ∈ disjSmallOddPairs n, ∀ q ∈ disjSmallOddPairs n, p ≠ q →
      Disjoint (B p) (B q) := fun p hp q hq hpq ↦ by
    refine Finset.disjoint_left.mpr fun m₁ hm1 hm2 ↦ ?_
    obtain ⟨_, hmB1, hmI, hφ1⟩ := Finset.mem_filter.mp hm1
    obtain ⟨_, hmB2, _, hφ2⟩ := Finset.mem_filter.mp hm2
    have hS1 : p.1 = q.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classB (mem_disjSmallOddPairs.mp hp).1.1 (mem_disjSmallOddPairs.mp hq).1.1 hne)
        hmB1 hmB2
    have hS2 : p.2 = q.2 := Option.some.inj (hφ1.symm.trans hφ2)
    exact hpq (Prod.ext hS1 hS2)
  rw [Finset.sum_congr rfl hcard, ← Finset.card_biUnion hdisj]
  calc ((disjSmallOddPairs n).biUnion B).card
      ≤ (Finset.Icc 1 n).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
        Finset.filter_subset _ _)
    _ = n := by simp

private lemma nat_factorial_le_pow {k n : ℕ} (hkn : k ≤ n) : k.factorial ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hkn (ih (Nat.le_of_succ_le hkn))

end PairFactorialAlgebra

@[expose] public section

/-- Stirling ratio bound comparing reconstruction factorials against $M_\beta$. -/
theorem eventually_prod_beta_factorial_ratio_ge :
    ∀ᶠ n : ℕ in atTop, ∀ (A : BalancedAssignment n), IsBalancedTemplate n A →
      Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          ((n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
            (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) *
            ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2) ≤
        ((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ disjPairs n,
            (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n *
          ∏ p ∈ disjSmallOddPairs n,
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
              Real.exp (-4 * (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) *
                (A.β p.1 p.2 : ℝ)) := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_paramW_pow_paramK_le, eventually_paramAlpha_le_inv_paramW_pow,
    eventually_sum_expectedWeightOdd_ge_k_le, eventually_alpha_one_sixth_budgets,
    eventually_odd_weight_and_pair_budgets, eventually_log_n_le_paramW,
    tendsto_paramW.eventually (eventually_ge_atTop ((16 : ℝ) ^ 5)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_paramK.eventually (eventually_ge_atTop 1),
    hlog_tend.eventually (eventually_ge_atTop ((41 : ℝ) * (2 : ℝ) ^ (41 : ℕ))),
    eventually_ge_atTop 16]
    with n hWk haW htail haBud hoddBud hlogW hW16_5 halpha hk1 hlog384 hn16 A hA
  obtain ⟨hbud1, hbud2, _, _, hbud5, _⟩ := haBud
  obtain ⟨_, hw2, hpair_log, h14a, h16w, _⟩ := hoddBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp1_lt3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1_lt3
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog384]
  have hW_pos : 0 < paramW n := paramW_pos n
  have hW1 : (1 : ℝ) ≤ paramW n := one_le_paramW n
  have hW18 : paramW n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    (((by linarith only [hW1] : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
      (pow_le_pow_right₀ (by linarith only [hW1]) (by omega))).trans hWk
  have hW_alpha_le : paramW n * (paramAlpha n) ^ (1 / 6 : ℝ) ≤ (paramW n) ^ (-(1 / 3 : ℝ)) := by
    have h1 : (paramAlpha n) ^ (1 / 6 : ℝ) ≤ (paramW n) ^ (-(4 / 3 : ℝ)) := by
      refine (Real.rpow_le_rpow (paramAlpha_pos n).le haW (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast (paramW n)⁻¹, ← Real.rpow_mul (by positivity),
        Real.inv_rpow hW_pos.le, ← Real.rpow_neg hW_pos.le]
      congr 1; norm_num
    calc paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)
        ≤ paramW n * (paramW n) ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h1 hW_pos.le
      _ = (paramW n) ^ (-(1 / 3 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (paramW n)]; rw [← Real.rpow_add hW_pos]; norm_num
  have hlog_le_W13 : 8 * (Real.log (n : ℝ) + 1) ≤ (paramW n) ^ (1 / 3 : ℝ) := by
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog384]
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
      have h3 : (3 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlog384]
      exact lt_of_lt_of_le zero_lt_one (hlog3_ge1.trans (Real.log_le_log (by norm_num) h3))
    have hll_ub : Real.log (Real.log (n : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (40 : ℕ) * Real.log (n : ℝ) := by
      have hc_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (41 : ℕ) := by positivity
      have hsub := Real.log_le_sub_one_of_pos (mul_pos hc_pos hlog_pos)
      rw [Real.log_mul hc_pos.ne' hlog_pos.ne'] at hsub
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      have hlogc : -(41 : ℝ) ≤ Real.log ((2 : ℝ)⁻¹ ^ (41 : ℕ)) := by
        rw [Real.log_pow, Real.log_inv]; push_cast; linarith only [hlog2]
      have h41 : (41 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (41 : ℕ) * Real.log (n : ℝ) := by
        calc (41 : ℝ) = (2 : ℝ)⁻¹ ^ (41 : ℕ) * ((41 : ℝ) * (2 : ℝ) ^ (41 : ℕ)) := by norm_num
          _ ≤ (2 : ℝ)⁻¹ ^ (41 : ℕ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlog384 hc_pos.le
      have h2c : (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (41 : ℕ) * Real.log (n : ℝ)) =
          (2 : ℝ)⁻¹ ^ (40 : ℕ) * Real.log (n : ℝ) := by ring
      linarith only [hsub, hlogc, h41, h2c]
    have hsq : Real.log (Real.log (n : ℝ)) ^ 2 ≤
        ((2 : ℝ)⁻¹ ^ (10 : ℕ) * Real.log (paramW n)) ^ 2 := by
      rw [log_paramW, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hlog_pos.le hll_pos.le)]
      calc Real.log (Real.log (n : ℝ)) ^ 2
          = Real.log (Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) := sq _
        _ ≤ ((2 : ℝ)⁻¹ ^ (40 : ℕ) * Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hll_ub hll_pos.le
        _ = ((2 : ℝ)⁻¹ ^ (10 : ℕ)) ^ 2 *
              (((2 : ℝ)⁻¹ ^ (10 : ℕ)) ^ 2 * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
            ring
    have hll_le_logW : Real.log (Real.log (n : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (10 : ℕ) * Real.log (paramW n) :=
      le_of_sq_le_sq hsq (mul_nonneg (by positivity) (Real.log_nonneg hW1))
    have hlog_le_W18 : Real.log (n : ℝ) ≤ (paramW n) ^ (1 / 8 : ℝ) := by
      have h10 : Real.log (n : ℝ) ≤ (paramW n) ^ ((2 : ℝ)⁻¹ ^ (10 : ℕ)) := by
        rw [← Real.exp_log hlog_pos, Real.rpow_def_of_pos hW_pos, Real.exp_le_exp]
        linarith only [hlogW, hll_le_logW]
      exact h10.trans (Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num))
    have hW524 : (16 : ℝ) ≤ (paramW n) ^ (5 / 24 : ℝ) := by
      have h24 : (16 : ℝ) ^ (24 : ℕ) ≤ ((paramW n) ^ (5 / 24 : ℝ)) ^ (24 : ℕ) := by
        rw [← Real.rpow_natCast ((paramW n) ^ (5 / 24 : ℝ)), ← Real.rpow_mul hW_pos.le]
        norm_num
        calc (79228162514264337593543950336 : ℝ) ≤ ((16 : ℝ) ^ 5) ^ (5 : ℕ) := by norm_num
          _ ≤ (paramW n) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hW16_5 5
      by_contra hlt; push Not at hlt
      linarith only [h24, pow_lt_pow_left₀ hlt (by positivity) (by omega : 24 ≠ 0)]
    calc 8 * (Real.log (n : ℝ) + 1) ≤ 16 * Real.log (n : ℝ) := by linarith only [hlog_ge1]
      _ ≤ (paramW n) ^ (5 / 24 : ℝ) * (paramW n) ^ (1 / 8 : ℝ) :=
          mul_le_mul hW524 hlog_le_W18 hlog_pos.le (by positivity)
      _ = (paramW n) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hW_pos]; norm_num
  set a2 : ℝ := (paramAlpha n) ^ 2
  have ha2_nn : 0 ≤ a2 := sq_nonneg _
  have ha2_le : a2 ≤ 1 / 4 := by
    dsimp only [a2]
    calc (paramAlpha n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (paramAlpha_pos n).le halpha 2
      _ = 1 / 4 := by norm_num
  have hstar_bound :
      (n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
        (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) ≤
      Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    have hs1_le_n : A.betaStar₁ ≤ n := by
      change (Finset.univ.filter (fun m₁ : Finset.Icc 1 n ↦ A.φ₁ m₁ = none)).card ≤ n
      exact (Finset.card_le_univ _).trans_eq (by simp)
    have hs2_le_n : A.betaStar₂ ≤ n := by
      change (Finset.univ.filter (fun m₂ : oddIntervalSet n ↦ A.φ₂ m₂ = none)).card ≤ n
      exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_coe, card_oddIntervalSet])
    have hfac1 : (A.betaStar₁.factorial : ℝ) ≤ (n : ℝ) ^ A.betaStar₁ := by
      exact_mod_cast nat_factorial_le_pow hs1_le_n
    have hfac2 : (A.betaStar₂.factorial : ℝ) ≤ (n : ℝ) ^ A.betaStar₂ := by
      exact_mod_cast nat_factorial_le_pow hs2_le_n
    calc (n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
          (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ)
        ≤ (n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
            (n : ℝ) ^ A.betaStar₁ * (n : ℝ) ^ A.betaStar₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by positivity)) hfac2
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (2 * (A.betaStar₁ + A.betaStar₂)) := by
          rw [pow_mul, pow_add]; ring
      _ = Real.exp ((2 * ((A.betaStar₁ : ℝ) + (A.betaStar₂ : ℝ))) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ), Real.rpow_def_of_pos hn_pos]; push_cast; ring_nf
      _ ≤ Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hs_sum : (A.betaStar₁ : ℝ) + (A.betaStar₂ : ℝ) ≤
              4 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
            linarith only [hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2]
          calc (2 * ((A.betaStar₁ : ℝ) + (A.betaStar₂ : ℝ))) * Real.log (n : ℝ)
              ≤ (2 * (4 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ))) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hs_sum]) (Real.log_nonneg hn1)
            _ = 4 * (n : ℝ) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
            _ ≤ 4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_left hbud5 (by positivity)
  have hbeta_term : ∀ p ∈ disjSmallOddPairs n,
      ((A.β p.1 p.2).factorial : ℝ) ^ 2 ≤
        ((3 * ((n : ℝ) + 1)) ^ 2 *
          Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
            ((n : ℝ) * jointOddWeight n p.1 p.2)) *
          (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
            ((n : ℝ) * jointOddWeight n p.1 p.2)) *
        ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) := fun p hp ↦ by
    obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, hdisj⟩ := mem_disjSmallOddPairs.mp hp
    let β : ℝ := (A.β p.1 p.2 : ℝ)
    let y : ℝ := (n : ℝ) * jointOddWeight n p.1 p.2
    have hβ_le_n : β ≤ (n : ℝ) := by
      have hnat : A.β p.1 p.2 ≤ n := by
        rw [(hA.2.2.2.2.2.1 p.1 p.2 hS₁sub hS₂sub hS₁card hS₂card).1]
        exact (Finset.card_le_univ _).trans_eq (by simp)
      dsimp only [β]; exact_mod_cast hnat
    have hy_le_n : y ≤ (n : ℝ) := by
      dsimp only [y]
      have hw_le1 : jointOddWeight n p.1 p.2 ≤ 1 := by
        calc jointOddWeight n p.1 p.2
            ≤ ∑ q ∈ disjPairs n, jointOddWeight n q.1 q.2 :=
              Finset.single_le_sum
                (fun q hq ↦ jointOddWeight_nonneg (mem_disjPairs.mp hq).1 (mem_disjPairs.mp hq).2.1)
                (mem_disjPairs.mpr ⟨hS₁sub, hS₂sub, hdisj⟩)
          _ = 1 := sum_jointOddWeight_disjPairs n
      calc (n : ℝ) * jointOddWeight n p.1 p.2 ≤ (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hw_le1 hn_pos.le
        _ = (n : ℝ) := mul_one _
    have habs := abs_le.mp (hA.2.2.2.2.2.2.1 p.1 p.2 hS₁sub hS₂sub hS₁card hS₂card hdisj)
    have h1_le_β : (1 : ℝ) ≤ β :=
      (hw2 p hp).trans (by dsimp only [a2, y, β]; linarith only [habs.1])
    have hβ_pos : 0 < β := by linarith only [h1_le_β]
    have hy_pos : 0 < y := by
      dsimp only [y]
      exact mul_pos hn_pos (jointOddWeight_pos hS₁sub hS₂sub)
    have h1_le_y : (1 : ℝ) ≤ y := by
      have h1 : (1 : ℝ) ≤ (1 - 2 * a2) * y := hw2 p hp
      have hle1 : 1 - 2 * a2 ≤ 1 := by linarith only [ha2_nn]
      calc (1 : ℝ) ≤ (1 - 2 * a2) * y := h1
        _ ≤ 1 * y := mul_le_mul_of_nonneg_right hle1 hy_pos.le
        _ = y := one_mul _
    have hfac1 : ((A.β p.1 p.2).factorial : ℝ) ≤
        3 * ((n : ℝ) + 1) * (β / Real.exp 1) ^ (A.β p.1 p.2) := by
      refine (factorial_le_three_mul_pow_div_exp (A.β p.1 p.2)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hβ_le_n]) (by positivity)
    have hratio_le :
        (β / Real.exp 1) ^ (A.β p.1 p.2) ≤
          Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) * y) * (y / Real.exp 1) ^ y := by
      rw [← Real.rpow_natCast (β / Real.exp 1),
        Real.rpow_def_of_pos (div_pos hβ_pos (Real.exp_pos 1)),
        Real.rpow_def_of_pos (div_pos hy_pos (Real.exp_pos 1)), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_div hβ_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_div hy_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      have hlog_diff : β * (Real.log β - Real.log y) ≤ 4 * a2 * y := by
        have h1 : Real.log β - Real.log y ≤ β / y - 1 := by
          rw [← Real.log_div hβ_pos.ne' hy_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hβ_pos hy_pos)
        have h2 : β * (Real.log β - Real.log y) ≤ (β / y) * (β - y) := by
          calc β * (Real.log β - Real.log y) ≤ β * (β / y - 1) :=
                mul_le_mul_of_nonneg_left h1 hβ_pos.le
            _ = (β / y) * (β - y) := by field_simp [hy_pos.ne']
        have hβ_sub_y : β - y ≤ 2 * a2 * y := by dsimp only [a2, β, y] at *; linarith only [habs.2]
        have hβ_le_2y : β / y ≤ 2 := by
          rw [div_le_iff₀ hy_pos]
          have h2a2_le1 : 2 * a2 ≤ 1 := by linarith only [ha2_le]
          calc β ≤ y + 2 * a2 * y := by linarith only [hβ_sub_y]
            _ ≤ y + 1 * y :=
                add_le_add_right (mul_le_mul_of_nonneg_right h2a2_le1 hy_pos.le) y
            _ = 2 * y := by ring
        calc β * (Real.log β - Real.log y) ≤ (β / y) * (β - y) := h2
          _ ≤ 2 * (2 * a2 * y) := by
              by_cases hnonneg : 0 ≤ β - y
              · exact (mul_le_mul_of_nonneg_right hβ_le_2y hnonneg).trans
                  (mul_le_mul_of_nonneg_left hβ_sub_y (by norm_num))
              · push Not at hnonneg
                have hneg1 : (β / y) * (β - y) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonneg.le
                linarith only [hneg1, show (0 : ℝ) ≤ 4 * a2 * y by positivity]
          _ = 4 * a2 * y := by ring
      have hlogy_abs : |Real.log y - 1| ≤ Real.log (n : ℝ) + 1 := by
        rw [abs_le]
        have hly0 : 0 ≤ Real.log y := Real.log_nonneg h1_le_y
        have hlyn : Real.log y ≤ Real.log (n : ℝ) := Real.log_le_log hy_pos hy_le_n
        constructor <;> linarith only [hly0, hlyn]
      have hprod_abs : (β - y) * (Real.log y - 1) ≤ (2 * a2 * y) * (Real.log (n : ℝ) + 1) := by
        calc (β - y) * (Real.log y - 1) ≤ |(β - y) * (Real.log y - 1)| := le_abs_self _
          _ = |β - y| * |Real.log y - 1| := abs_mul _ _
          _ ≤ (2 * a2 * y) * (Real.log (n : ℝ) + 1) :=
              mul_le_mul (abs_le.mpr ⟨by dsimp only [a2, β, y] at *; linarith only [habs.1],
                by dsimp only [a2, β, y] at *; linarith only [habs.2]⟩)
                hlogy_abs (abs_nonneg _) (by positivity)
      have hring : β * (Real.log β - 1) - y * (Real.log y - 1) =
          β * (Real.log β - Real.log y) + (β - y) * (Real.log y - 1) := by ring
      have hring2 : 4 * a2 * y + (2 * a2 * y) * (Real.log (n : ℝ) + 1) =
          (6 * a2 + 2 * a2 * Real.log (n : ℝ)) * y := by ring
      linarith only [hlog_diff, hprod_abs, hring, hring2]
    dsimp only [β, y] at hfac1 hratio_le
    calc ((A.β p.1 p.2).factorial : ℝ) ^ 2
        = ((A.β p.1 p.2).factorial : ℝ) * ((A.β p.1 p.2).factorial : ℝ) := sq _
      _ ≤ (3 * ((n : ℝ) + 1) * ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2)) *
            (3 * ((n : ℝ) + 1) * ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2)) :=
          mul_le_mul hfac1 hfac1 (Nat.cast_nonneg _) (by positivity)
      _ = (3 * ((n : ℝ) + 1)) ^ 2 * ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) := by ring
      _ ≤ (3 * ((n : ℝ) + 1)) ^ 2 *
            (Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
              ((n : ℝ) * jointOddWeight n p.1 p.2)) *
              (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
                ((n : ℝ) * jointOddWeight n p.1 p.2)) *
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio_le (by positivity)) (by positivity)
      _ = ((3 * ((n : ℝ) + 1)) ^ 2 *
            Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
              ((n : ℝ) * jointOddWeight n p.1 p.2)) *
            (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
              ((n : ℝ) * jointOddWeight n p.1 p.2)) *
          ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) := by ring
  let tailB : Finset ℕ × Finset ℕ → ℝ := fun p ↦
    jointOddWeight n p.1 p.2 *
      ((p.1.card : ℝ) * Real.log (n : ℝ) + (p.2.card : ℝ) * Real.log (n : ℝ) + 2 * paramW n)
  have htailB_nn : ∀ p ∈ disjPairs n, 0 ≤ tailB p := fun p hp ↦
    mul_nonneg (jointOddWeight_nonneg (mem_disjPairs.mp hp).1 (mem_disjPairs.mp hp).2.1)
      (by positivity)
  have htail_extend :
      Real.exp (-(n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ∏ p ∈ disjSmallOddPairs n,
            (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
              ((n : ℝ) * jointOddWeight n p.1 p.2) ≤
        ∏ p ∈ disjPairs n,
          (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
            ((n : ℝ) * jointOddWeight n p.1 p.2) := by
    have hsubP : disjSmallOddPairs n ⊆ disjPairs n := fun p hp ↦ by
      obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, hd⟩ := mem_disjSmallOddPairs.mp hp
      exact mem_disjPairs.mpr ⟨h1, h2, hd⟩
    rw [← Finset.prod_sdiff hsubP]
    have hmiss_lb : Real.exp (-(n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ≤
        ∏ p ∈ disjPairs n \ disjSmallOddPairs n,
          (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
            ((n : ℝ) * jointOddWeight n p.1 p.2) := by
      have hterm_lb : ∀ p ∈ disjPairs n \ disjSmallOddPairs n,
          Real.exp (-(n : ℝ) * tailB p) ≤
            (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
              ((n : ℝ) * jointOddWeight n p.1 p.2) := fun p hp ↦ by
        obtain ⟨hS₁sub, hS₂sub, _⟩ := mem_disjPairs.mp (Finset.mem_sdiff.mp hp).1
        have hw_pos : 0 < jointOddWeight n p.1 p.2 := jointOddWeight_pos hS₁sub hS₂sub
        let w : ℝ := jointOddWeight n p.1 p.2
        rw [Real.rpow_def_of_pos (div_pos (mul_pos hn_pos hw_pos) (Real.exp_pos 1)),
          Real.exp_le_exp, Real.log_div (mul_pos hn_pos hw_pos).ne' (Real.exp_pos 1).ne',
          Real.log_exp, Real.log_mul hn_pos.ne' hw_pos.ne']
        have hlogw_lb :
            -((p.1.card : ℝ) * Real.log (n : ℝ) + (p.2.card : ℝ) * Real.log (n : ℝ) +
              2 * paramW n) ≤ Real.log w := by
          have hp1_pos : ∀ q ∈ p.1, (0 : ℝ) < (1 : ℝ) / q := fun q hq ↦
            one_div_pos.mpr (Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS₁sub hq)).1.pos)
          have hp2_pos : ∀ q ∈ p.2, (0 : ℝ) < (1 : ℝ) / q := fun q hq ↦
            one_div_pos.mpr (Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS₂sub hq)).1.pos)
          have hp3_pos : ∀ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (0 : ℝ) < 1 - 2 / (q : ℝ) :=
            fun q hq ↦ by
              have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
                exact_mod_cast (by have := (mem_oddPrimesW.mp
                  (Finset.sdiff_subset hq)).2.1; omega : 3 ≤ q)
              have hlt1 : 2 / (q : ℝ) < 1 :=
                (div_lt_one (by linarith only [hq3])).mpr (by linarith only [hq3])
              linarith only [hlt1]
          rw [show w = jointOddWeight n p.1 p.2 from rfl, jointOddWeight_def,
            Real.log_mul (mul_pos (Finset.prod_pos hp1_pos) (Finset.prod_pos hp2_pos)).ne'
              (Finset.prod_pos hp3_pos).ne',
            Real.log_mul (Finset.prod_pos hp1_pos).ne' (Finset.prod_pos hp2_pos).ne',
            Real.log_prod fun q hq ↦ (hp1_pos q hq).ne',
            Real.log_prod fun q hq ↦ (hp2_pos q hq).ne',
            Real.log_prod fun q hq ↦ (hp3_pos q hq).ne']
          have hs1 : ∑ q ∈ p.1, Real.log ((1 : ℝ) / q) ≥ -((p.1.card : ℝ) * Real.log (n : ℝ)) := by
            have hle : ∑ q ∈ p.1, Real.log (q : ℝ) ≤ (p.1.card : ℝ) * Real.log (n : ℝ) := by
              have hW_le_n : paramW n ≤ (n : ℝ) := by
                have h := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 8 : ℝ) ≤ 1)
                exact hW18.trans (by simpa [Real.rpow_one] using h)
              calc ∑ q ∈ p.1, Real.log (q : ℝ) ≤ ∑ _q ∈ p.1, Real.log (n : ℝ) :=
                    Finset.sum_le_sum fun q hq ↦ Real.log_le_log
                      (Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS₁sub hq)).1.pos)
                      ((mem_oddPrimesW.mp (hS₁sub hq)).2.2.trans hW_le_n)
                _ = (p.1.card : ℝ) * Real.log (n : ℝ) := by simp
            have heq : ∑ q ∈ p.1, Real.log ((1 : ℝ) / q) = -∑ q ∈ p.1, Real.log (q : ℝ) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun q _ ↦ by rw [one_div, Real.log_inv]
            linarith only [hle, heq]
          have hs2 : ∑ q ∈ p.2, Real.log ((1 : ℝ) / q) ≥ -((p.2.card : ℝ) * Real.log (n : ℝ)) := by
            have hle : ∑ q ∈ p.2, Real.log (q : ℝ) ≤ (p.2.card : ℝ) * Real.log (n : ℝ) := by
              have hW_le_n : paramW n ≤ (n : ℝ) := by
                have h := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 8 : ℝ) ≤ 1)
                exact hW18.trans (by simpa [Real.rpow_one] using h)
              calc ∑ q ∈ p.2, Real.log (q : ℝ) ≤ ∑ _q ∈ p.2, Real.log (n : ℝ) :=
                    Finset.sum_le_sum fun q hq ↦ Real.log_le_log
                      (Nat.cast_pos.mpr (mem_oddPrimesW.mp (hS₂sub hq)).1.pos)
                      ((mem_oddPrimesW.mp (hS₂sub hq)).2.2.trans hW_le_n)
                _ = (p.2.card : ℝ) * Real.log (n : ℝ) := by simp
            have heq : ∑ q ∈ p.2, Real.log ((1 : ℝ) / q) = -∑ q ∈ p.2, Real.log (q : ℝ) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun q _ ↦ by rw [one_div, Real.log_inv]
            linarith only [hle, heq]
          have hs3 : ∑ q ∈ oddPrimesW n \ (p.1 ∪ p.2), Real.log (1 - 2 / (q : ℝ)) ≥
              -(2 * paramW n) := by
            have hle : ∑ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (-Real.log (1 - 2 / (q : ℝ))) ≤
                2 * paramW n := by
              calc ∑ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (-Real.log (1 - 2 / (q : ℝ)))
                  ≤ ∑ _q ∈ oddPrimesW n \ (p.1 ∪ p.2), (2 : ℝ) :=
                    Finset.sum_le_sum fun q hq ↦ by
                      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
                        exact_mod_cast (by have := (mem_oddPrimesW.mp
                          (Finset.sdiff_subset hq)).2.1; omega : 3 ≤ q)
                      have hlt1 : 2 / (q : ℝ) < 1 :=
                        (div_lt_one (by linarith only [hq3])).mpr (by linarith only [hq3])
                      have hpos1 : 0 < 1 - 2 / (q : ℝ) := by linarith only [hlt1]
                      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
                      rw [Real.log_inv] at hlog
                      have h2q : 2 / (q : ℝ) ≤ 2 / 3 :=
                        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3
                      have hinv : (1 - 2 / (q : ℝ))⁻¹ - 1 ≤ 2 := by
                        rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hpos1]
                        linarith only [h2q]
                      linarith only [hlog, hinv]
                _ = ((oddPrimesW n \ (p.1 ∪ p.2)).card : ℝ) * 2 := by simp
                _ ≤ ((oddPrimesW n).card : ℝ) * 2 :=
                    mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by norm_num)
                _ ≤ paramW n * 2 :=
                    mul_le_mul_of_nonneg_right
                      ((Nat.cast_le.mpr (Finset.card_le_card
                        (oddPrimesW_subset_primesW n))).trans (card_primesW_le n)) (by norm_num)
                _ = 2 * paramW n := by ring
            rw [Finset.sum_neg_distrib] at hle; linarith only [hle]
          dsimp only [tailB] at *; linarith only [hs1, hs2, hs3]
        dsimp only [tailB, w] at *
        have h1 : (n : ℝ) * w ≤ (n : ℝ) * w * Real.log (n : ℝ) :=
          le_mul_of_one_le_right (mul_nonneg hn_pos.le hw_pos.le) hlog_ge1
        have h2 : (n : ℝ) * w *
            (-((p.1.card : ℝ) * Real.log (n : ℝ) + (p.2.card : ℝ) * Real.log (n : ℝ) +
              2 * paramW n)) ≤ (n : ℝ) * w * Real.log w :=
          mul_le_mul_of_nonneg_left hlogw_lb (mul_nonneg hn_pos.le hw_pos.le)
        linarith only [h1, h2]
      have hprod_lb :
          ∏ p ∈ disjPairs n \ disjSmallOddPairs n, Real.exp (-(n : ℝ) * tailB p) ≤
            ∏ p ∈ disjPairs n \ disjSmallOddPairs n,
              (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
                ((n : ℝ) * jointOddWeight n p.1 p.2) := by
        have hind : ∀ s : Finset (Finset ℕ × Finset ℕ),
            (∀ p ∈ s, Real.exp (-(n : ℝ) * tailB p) ≤
              (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
                ((n : ℝ) * jointOddWeight n p.1 p.2)) →
            ∏ p ∈ s, Real.exp (-(n : ℝ) * tailB p) ≤
              ∏ p ∈ s, (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
                ((n : ℝ) * jointOddWeight n p.1 p.2) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert p s hp ih =>
            intro h
            rw [Finset.prod_insert hp, Finset.prod_insert hp]
            have hd0 : 0 ≤ (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
                ((n : ℝ) * jointOddWeight n p.1 p.2) :=
              (Real.exp_pos _).le.trans (h p (Finset.mem_insert_self p s))
            exact mul_le_mul (h p (Finset.mem_insert_self p s))
              (ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq))
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              hd0
        exact hind _ hterm_lb
      refine hprod_lb.trans' ?_
      rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
      have hcov : disjPairs n \ disjSmallOddPairs n ⊆
          ((disjPairs n).filter fun p ↦ paramK n ≤ p.1.card) ∪
          ((disjPairs n).filter fun p ↦ paramK n ≤ p.2.card) := fun p hp ↦ by
        obtain ⟨hpP, hpNot⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨h1, h2, hd⟩ := mem_disjPairs.mp hpP
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hk1' : paramK n ≤ p.1.card
        · exact Or.inl ⟨hpP, hk1'⟩
        · right; refine ⟨hpP, ?_⟩
          by_contra hk2'
          exact hpNot (mem_disjSmallOddPairs.mpr
            ⟨⟨h1, Nat.not_le.mp hk1'⟩, ⟨h2, Nat.not_le.mp hk2'⟩, hd⟩)
      have hside : ∀ (swap : Bool),
          ∑ p ∈ (disjPairs n).filter (fun p ↦ paramK n ≤ (if swap then p.2 else p.1).card),
            tailB p ≤
              (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) *
                (2 * paramW n * (Real.log (n : ℝ) + 1)) := fun swap ↦ by
        have hW_card : ∀ S ⊆ oddPrimesW n, (S.card : ℝ) ≤ paramW n := fun S hS ↦
          ((Nat.cast_le.mpr (Finset.card_le_card hS)).trans
            ((Nat.cast_le.mpr (Finset.card_le_card (oddPrimesW_subset_primesW n))).trans
              (card_primesW_le n)))
        have hpt : ∀ p ∈ disjPairs n, tailB p ≤
            jointOddWeight n p.1 p.2 * (2 * paramW n * (Real.log (n : ℝ) + 1)) := fun p hp ↦ by
          obtain ⟨h1, h2, _⟩ := mem_disjPairs.mp hp
          dsimp only [tailB]
          refine mul_le_mul_of_nonneg_left ?_ (jointOddWeight_nonneg h1 h2)
          have hc1 := hW_card p.1 h1
          have hc2 := hW_card p.2 h2
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
          have hm1 := mul_le_mul_of_nonneg_right hc1 hlog_nn
          have hm2 := mul_le_mul_of_nonneg_right hc2 hlog_nn
          calc (p.1.card : ℝ) * Real.log (n : ℝ) + (p.2.card : ℝ) * Real.log (n : ℝ) + 2 * paramW n
              ≤ paramW n * Real.log (n : ℝ) + paramW n * Real.log (n : ℝ) + 2 * paramW n := by
                linarith only [hm1, hm2]
            _ = 2 * paramW n * (Real.log (n : ℝ) + 1) := by ring
        have hstep1 :
            ∑ p ∈ (disjPairs n).filter (fun p ↦ paramK n ≤ (if swap then p.2 else p.1).card),
              tailB p ≤
              (∑ p ∈ (disjPairs n).filter (fun p ↦ paramK n ≤ (if swap then p.2 else p.1).card),
                jointOddWeight n p.1 p.2) * (2 * paramW n * (Real.log (n : ℝ) + 1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun p hp ↦ hpt p (Finset.mem_filter.mp hp).1
        have hsum_w :
            ∑ p ∈ (disjPairs n).filter (fun p ↦ paramK n ≤ (if swap then p.2 else p.1).card),
              jointOddWeight n p.1 p.2 ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) := by
          have hdisj_sum : ∀ f : Finset ℕ → Finset ℕ → ℝ,
              ∑ p ∈ disjPairs n, f p.1 p.2 =
                ∑ S₁ ∈ (oddPrimesW n).powerset,
                  ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset, f S₁ S₂ := fun f ↦ by
            rw [disjPairs_def, Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
            rw [← Finset.sum_filter]
            congr 1; ext S₂
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
            exact ⟨fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩, fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩⟩
          cases swap
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have heq :
                ∑ p ∈ (disjPairs n).filter (fun p ↦ paramK n ≤ p.1.card),
                  jointOddWeight n p.1 p.2 =
                ∑ S₁ ∈ (oddPrimesW n).powerset with paramK n ≤ S₁.card,
                  expectedWeightOdd n S₁ := by
              rw [Finset.sum_filter,
                hdisj_sum (fun S₁ S₂ ↦ if paramK n ≤ S₁.card then jointOddWeight n S₁ S₂ else 0)]
              have hpull :
                  (∑ S₁ ∈ (oddPrimesW n).powerset,
                    ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset,
                      if paramK n ≤ S₁.card then jointOddWeight n S₁ S₂ else 0) =
                  ∑ S₁ ∈ (oddPrimesW n).powerset with paramK n ≤ S₁.card,
                    ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset, jointOddWeight n S₁ S₂ := by
                have houter :
                    (∑ S₁ ∈ (oddPrimesW n).powerset,
                      ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset,
                        if paramK n ≤ S₁.card then jointOddWeight n S₁ S₂ else 0) =
                    ∑ S₁ ∈ (oddPrimesW n).powerset,
                      if paramK n ≤ S₁.card then
                        ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset, jointOddWeight n S₁ S₂
                      else 0 :=
                  Finset.sum_congr rfl fun S₁ _ ↦ by
                    by_cases hk1' : paramK n ≤ S₁.card <;> simp [hk1']
                rw [houter, ← Finset.sum_filter]
              rw [hpull]
              refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
              have hterm' : ∀ S₂ ∈ (oddPrimesW n \ S₁).powerset,
                  jointOddWeight n S₁ S₂ = expectedWeightOdd n S₁ * condOddWeight n S₁ S₂ :=
                fun S₂ hS₂ ↦ (expectedWeightOdd_mul_condOddWeight
                  ((Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset)
                  (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS₂)
                    Finset.disjoint_sdiff)).symm
              rw [Finset.sum_congr rfl hterm', ← Finset.mul_sum, sum_condOddWeight, mul_one]
            rw [heq]; exact htail
          · simp only [↓reduceIte]
            have heq :
                ∑ p ∈ (disjPairs n).filter (fun p ↦ paramK n ≤ p.2.card),
                  jointOddWeight n p.1 p.2 =
                ∑ S₂ ∈ (oddPrimesW n).powerset with paramK n ≤ S₂.card,
                  expectedWeightOdd n S₂ := by
              rw [Finset.sum_filter,
                hdisj_sum (fun S₁ S₂ ↦ if paramK n ≤ S₂.card then jointOddWeight n S₁ S₂ else 0)]
              have hswap_filter :
                  (∑ S₁ ∈ (oddPrimesW n).powerset,
                    ∑ S₂ ∈ (oddPrimesW n \ S₁).powerset,
                      if paramK n ≤ S₂.card then jointOddWeight n S₁ S₂ else 0) =
                  ∑ S₂ ∈ (oddPrimesW n).powerset with paramK n ≤ S₂.card,
                    ∑ S₁ ∈ (oddPrimesW n \ S₂).powerset, jointOddWeight n S₁ S₂ := by
                have hinner : ∀ S₁ ∈ (oddPrimesW n).powerset,
                    (∑ S₂ ∈ (oddPrimesW n \ S₁).powerset,
                      if paramK n ≤ S₂.card then jointOddWeight n S₁ S₂ else 0) =
                    ∑ S₂ ∈ (oddPrimesW n).powerset,
                      if paramK n ≤ S₂.card ∧ S₂ ∈ (oddPrimesW n \ S₁).powerset
                      then jointOddWeight n S₁ S₂ else 0 := fun S₁ _ ↦ by
                  rw [← Finset.sum_filter, ← Finset.sum_filter]
                  congr 1; ext S₂
                  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
                  tauto
                rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
                have houter :
                    (∑ S₂ ∈ (oddPrimesW n).powerset,
                      ∑ S₁ ∈ (oddPrimesW n).powerset,
                        if paramK n ≤ S₂.card ∧ S₂ ∈ (oddPrimesW n \ S₁).powerset
                        then jointOddWeight n S₁ S₂ else 0) =
                    ∑ S₂ ∈ (oddPrimesW n).powerset,
                      if paramK n ≤ S₂.card then
                        ∑ S₁ ∈ (oddPrimesW n \ S₂).powerset, jointOddWeight n S₁ S₂
                      else 0 := by
                  refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
                  by_cases hk2' : paramK n ≤ S₂.card
                  · simp only [hk2', true_and, ↓reduceIte, ← Finset.sum_filter]
                    congr 1; ext S₁
                    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
                    exact ⟨fun ⟨h1, _, hd⟩ ↦ ⟨h1, hd.symm⟩,
                      fun ⟨h1, hd⟩ ↦ ⟨h1, Finset.mem_powerset.mp hS₂, hd.symm⟩⟩
                  · simp [hk2']
                rw [houter, ← Finset.sum_filter]
              rw [hswap_filter]
              refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
              have hsymm : ∀ S₁ ∈ (oddPrimesW n \ S₂).powerset,
                  jointOddWeight n S₁ S₂ = expectedWeightOdd n S₂ * condOddWeight n S₂ S₁ :=
                fun S₁ hS₁ ↦ by
                  rw [jointOddWeight_comm]
                  exact (expectedWeightOdd_mul_condOddWeight
                    ((Finset.mem_powerset.mp hS₁).trans Finset.sdiff_subset)
                    (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS₁)
                      Finset.disjoint_sdiff)).symm
              rw [Finset.sum_congr rfl hsymm, ← Finset.mul_sum, sum_condOddWeight, mul_one]
            rw [heq]; exact htail
        exact hstep1.trans (mul_le_mul_of_nonneg_right hsum_w (by positivity))
      have hsum_le :
          ∑ p ∈ disjPairs n \ disjSmallOddPairs n, tailB p ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun p hp _ ↦ by
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · exact htailB_nn p (Finset.mem_filter.mp hp1).1
          · exact htailB_nn p (Finset.mem_filter.mp hp2).1
        have hui := Finset.sum_union_inter
          (s₁ := (disjPairs n).filter fun p ↦ paramK n ≤ p.1.card)
          (s₂ := (disjPairs n).filter fun p ↦ paramK n ≤ p.2.card) (f := tailB)
        have hinter_nn : 0 ≤ ∑ p ∈ ((disjPairs n).filter fun p ↦ paramK n ≤ p.1.card) ∩
            ((disjPairs n).filter fun p ↦ paramK n ≤ p.2.card), tailB p :=
          Finset.sum_nonneg fun p hp ↦
            htailB_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
        have hs_false := hside false
        have hs_true := hside true
        simp only [Bool.false_eq_true, ↓reduceIte] at hs_false hs_true
        have h8w : 8 * paramW n * (Real.log (n : ℝ) + 1) * (paramAlpha n) ^ (1 / 2 : ℝ) ≤
            (paramAlpha n) ^ (1 / 3 : ℝ) := by
          have ha12_split : (paramAlpha n) ^ (1 / 2 : ℝ) =
              (paramAlpha n) ^ (1 / 6 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
          calc 8 * paramW n * (Real.log (n : ℝ) + 1) * (paramAlpha n) ^ (1 / 2 : ℝ)
              = (paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)) *
                  (8 * (Real.log (n : ℝ) + 1)) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
                rw [ha12_split]; ring
            _ ≤ ((paramW n) ^ (-(1 / 3 : ℝ)) * (paramW n) ^ (1 / 3 : ℝ)) *
                  (paramAlpha n) ^ (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hW_alpha_le hlog_le_W13 (by positivity) (by positivity))
                  (Real.rpow_nonneg (paramAlpha_pos n).le _)
            _ = (paramAlpha n) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_add hW_pos]; norm_num
        have hring :
            (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) * (2 * paramW n * (Real.log (n : ℝ) + 1)) +
              (2 * (paramAlpha n) ^ (1 / 2 : ℝ)) * (2 * paramW n * (Real.log (n : ℝ) + 1)) =
            8 * paramW n * (Real.log (n : ℝ) + 1) * (paramAlpha n) ^ (1 / 2 : ℝ) := by ring
        linarith only [h1, hui, hinter_nn, hs_false, hs_true, h8w, hring]
      have hmul_sum := mul_le_mul_of_nonneg_left hsum_le hn_pos.le
      linarith only [hmul_sum]
    calc Real.exp (-(n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ∏ p ∈ disjSmallOddPairs n,
            (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
              ((n : ℝ) * jointOddWeight n p.1 p.2)
        ≤ (∏ p ∈ disjPairs n \ disjSmallOddPairs n,
            (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
              ((n : ℝ) * jointOddWeight n p.1 p.2)) *
          ∏ p ∈ disjSmallOddPairs n,
            (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
              ((n : ℝ) * jointOddWeight n p.1 p.2) :=
          mul_le_mul_of_nonneg_right hmiss_lb
            (Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg
              (div_nonneg (mul_nonneg hn_pos.le
                (jointOddWeight_nonneg (mem_disjSmallOddPairs.mp hp).1.1
                  (mem_disjSmallOddPairs.mp hp).2.1.1))
                (Real.exp_pos 1).le) _);
  have hP₂_prod_nn :
      0 ≤ ∏ p ∈ disjPairs n,
        (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2) :=
    Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg
      (jointOddWeight_nonneg (mem_disjPairs.mp hp).1 (mem_disjPairs.mp hp).2.1) _
  have hbeta_rpow_nn :
      0 ≤ ∏ p ∈ disjSmallOddPairs n,
        ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) :=
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _
  have hprod_beta :
      ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2 ≤
        Real.exp ((11 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          (((n : ℝ) / Real.exp 1) ^ n *
            (∏ p ∈ disjPairs n,
              (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) *
          ∏ p ∈ disjSmallOddPairs n,
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) := by
    have h1 :
        ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2 ≤
          ((3 * ((n : ℝ) + 1)) ^ (2 * (disjSmallOddPairs n).card) *
            Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
              ∑ p ∈ disjSmallOddPairs n, (n : ℝ) * jointOddWeight n p.1 p.2) *
            ∏ p ∈ disjSmallOddPairs n,
              (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
                ((n : ℝ) * jointOddWeight n p.1 p.2)) *
          ∏ p ∈ disjSmallOddPairs n,
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) := by
      rw [Nat.cast_prod, ← Finset.prod_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) hbeta_term).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, ← pow_mul, ← Real.exp_sum, ← Finset.mul_sum]
    have hconst_pow :
        (3 * ((n : ℝ) + 1)) ^ (2 * (disjSmallOddPairs n).card) ≤
          Real.exp ((1 / 2 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
      push_cast
      have hring : ((2 : ℝ) * ((disjSmallOddPairs n).card : ℝ)) * Real.log (3 * ((n : ℝ) + 1)) =
          2 * (((disjSmallOddPairs n).card : ℝ) * Real.log (3 * ((n : ℝ) + 1))) := by ring
      linarith only [hpair_log, hring]
    have hsum_y_le :
        ∑ p ∈ disjSmallOddPairs n, (n : ℝ) * jointOddWeight n p.1 p.2 ≤ (n : ℝ) := by
      rw [← Finset.mul_sum]
      have hsub : ∑ p ∈ disjSmallOddPairs n, jointOddWeight n p.1 p.2 ≤ 1 := by
        have hsubP : disjSmallOddPairs n ⊆ disjPairs n := fun p hp ↦ by
          obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, hd⟩ := mem_disjSmallOddPairs.mp hp
          exact mem_disjPairs.mpr ⟨h1, h2, hd⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsubP
          fun p hp _ ↦ jointOddWeight_nonneg (mem_disjPairs.mp hp).1
            (mem_disjPairs.mp hp).2.1).trans_eq (sum_jointOddWeight_disjPairs n)
      calc (n : ℝ) * ∑ p ∈ disjSmallOddPairs n, jointOddWeight n p.1 p.2
          ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub hn_pos.le
        _ = (n : ℝ) := mul_one _
    have hexp_a2 :
        Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
            ∑ p ∈ disjSmallOddPairs n, (n : ℝ) * jointOddWeight n p.1 p.2) ≤
          Real.exp ((5 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : (6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
          ∑ p ∈ disjSmallOddPairs n, (n : ℝ) * jointOddWeight n p.1 p.2 ≤
          (6 * a2 + 2 * a2 * Real.log (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_y_le
          (add_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (by norm_num) ha2_nn) (Real.log_nonneg hn1)))
      have h1 : (6 * a2) * (n : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hbud1 hn_pos.le
        dsimp only [a2] at *; linarith only [this]
      have h2 : (2 * a2 * Real.log (n : ℝ)) * (n : ℝ) ≤
          (1 / 2 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hbud2 hn_pos.le
        dsimp only [a2] at *; linarith only [this]
      have hring : (6 * a2 + 2 * a2 * Real.log (n : ℝ)) * (n : ℝ) =
          (6 * a2) * (n : ℝ) + (2 * a2 * Real.log (n : ℝ)) * (n : ℝ) := by ring
      linarith only [hmul, h1, h2, hring]
    have hP₂_eq :
        ∏ p ∈ disjPairs n,
          (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
            ((n : ℝ) * jointOddWeight n p.1 p.2) =
        ((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ disjPairs n,
            (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n := by
      have hsplit_term : ∀ p ∈ disjPairs n,
          (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
            ((n : ℝ) * jointOddWeight n p.1 p.2) =
            ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * jointOddWeight n p.1 p.2) *
              ((jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ (n : ℝ) :=
        fun p hp ↦ by
          have hw := jointOddWeight_nonneg (mem_disjPairs.mp hp).1 (mem_disjPairs.mp hp).2.1
          rw [show ((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1 =
                ((n : ℝ) / Real.exp 1) * jointOddWeight n p.1 p.2 by ring,
            Real.mul_rpow (by positivity) hw, ← Real.rpow_mul hw,
            mul_comm (jointOddWeight n p.1 p.2) (n : ℝ)]
      rw [Finset.prod_congr rfl hsplit_term, Finset.prod_mul_distrib,
        ← Real.rpow_sum_of_pos (by positivity : 0 < (n : ℝ) / Real.exp 1),
        ← Finset.mul_sum, sum_jointOddWeight_disjPairs n, mul_one, Real.rpow_natCast,
        ← Real.rpow_natCast (∏ p ∈ disjPairs n,
          (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) n,
        prod_rpow_disjPairs_const _ _ (fun p hp ↦ Real.rpow_nonneg
          (jointOddWeight_nonneg (mem_disjPairs.mp hp).1 (mem_disjPairs.mp hp).2.1) _) _]
    have htail_ub :
        ∏ p ∈ disjSmallOddPairs n,
          (((n : ℝ) * jointOddWeight n p.1 p.2) / Real.exp 1) ^
            ((n : ℝ) * jointOddWeight n p.1 p.2) ≤
        Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          (((n : ℝ) / Real.exp 1) ^ n *
            (∏ p ∈ disjPairs n,
              (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) := by
      rw [← hP₂_eq]
      calc ∏ p ∈ disjSmallOddPairs n, _
          = Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              (Real.exp (-(n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
                ∏ p ∈ disjSmallOddPairs n, _) := by
              rw [← mul_assoc, ← Real.exp_add, show (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) +
                -(n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              ∏ p ∈ disjPairs n, _ :=
            mul_le_mul_of_nonneg_left htail_extend (Real.exp_pos _).le
    refine h1.trans ?_
    calc ((3 * ((n : ℝ) + 1)) ^ (2 * (disjSmallOddPairs n).card) *
            Real.exp ((6 * a2 + 2 * a2 * Real.log (n : ℝ)) *
              ∑ p ∈ disjSmallOddPairs n, (n : ℝ) * jointOddWeight n p.1 p.2) *
            ∏ p ∈ disjSmallOddPairs n, _) *
          ∏ p ∈ disjSmallOddPairs n, _
        ≤ (Real.exp ((1 / 2 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
            Real.exp ((5 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
            (Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              (((n : ℝ) / Real.exp 1) ^ n *
                (∏ p ∈ disjPairs n,
                  (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n))) *
          ∏ p ∈ disjSmallOddPairs n, _ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hconst_pow hexp_a2 (Real.exp_pos _).le (Real.exp_pos _).le)
              htail_ub
              (Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg
                (div_nonneg (mul_nonneg hn_pos.le
                  (jointOddWeight_nonneg (mem_disjSmallOddPairs.mp hp).1.1
                    (mem_disjSmallOddPairs.mp hp).2.1.1))
                  (Real.exp_pos 1).le) _)
              (by positivity))
            hbeta_rpow_nn
      _ = Real.exp ((11 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
            (((n : ℝ) / Real.exp 1) ^ n *
              (∏ p ∈ disjPairs n,
                (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) *
            ∏ p ∈ disjSmallOddPairs n, _ := by
          have hexp3 :
              Real.exp ((1 / 2 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
                  Real.exp ((5 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
                  Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) =
                Real.exp ((11 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← mul_assoc (Real.exp ((1 / 2 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              Real.exp ((5 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))) _ _,
            hexp3]
  have hβ_sum_le : ∑ p ∈ disjSmallOddPairs n, (A.β p.1 p.2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast sum_beta_le_n hA
  let ε : ℝ := 4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)
  have hε_nn : 0 ≤ ε :=
    add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hW_pos.le _))
      (Real.rpow_nonneg (paramAlpha_pos n).le _)
  have hexp_ε :
      Real.exp (-4 * ε * (n : ℝ)) ≤
        ∏ p ∈ disjSmallOddPairs n, Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    have hmul : (4 * ε) * ∑ p ∈ disjSmallOddPairs n, (A.β p.1 p.2 : ℝ) ≤ (4 * ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hβ_sum_le (mul_nonneg (by norm_num) hε_nn)
    linarith only [hmul]
  have hcomb_exp :
      Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
            Real.exp ((11 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))) ≤
        Real.exp (-4 * ε * (n : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : 16 * (n : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) ≤
        (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ)) := by
      calc 16 * (n : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ))
          = (n : ℝ) * (16 * (paramW n) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h16w hn_pos.le
    have h2 : (43 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) ≤
        2 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ)) := by
      calc (43 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)
          ≤ 28 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le)
              (Real.rpow_nonneg (paramAlpha_pos n).le _)
        _ = 2 * (n : ℝ) * (14 * (paramAlpha n) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ 2 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h14a (by positivity)
    have hring : -4 * ε * (n : ℝ) =
        -(16 * (n : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) +
          4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
      dsimp only [ε]; ring
    linarith only [h1, h2, hring]
  suffices hgoal :
      Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          ((n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
            (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) *
            ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2) ≤
        ((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ disjPairs n,
            (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n *
          ∏ p ∈ disjSmallOddPairs n,
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
              Real.exp (-4 * (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) *
                (A.β p.1 p.2 : ℝ)) by
    exact hgoal
  calc Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          ((n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
            (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) *
            ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2)
        ≤ Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
            (Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              (Real.exp ((11 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
                (((n : ℝ) / Real.exp 1) ^ n *
                  (∏ p ∈ disjPairs n,
                    (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) *
                ∏ p ∈ disjSmallOddPairs n,
                  ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hstar_bound hprod_beta (sq_nonneg _) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
            (Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              Real.exp ((11 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)))) *
            (((n : ℝ) / Real.exp 1) ^ n *
              (∏ p ∈ disjPairs n,
                (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) *
            ∏ p ∈ disjSmallOddPairs n,
              ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) := by ring
      _ ≤ Real.exp (-4 * ε * (n : ℝ)) *
            (((n : ℝ) / Real.exp 1) ^ n *
              (∏ p ∈ disjPairs n,
                (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) *
            ∏ p ∈ disjSmallOddPairs n,
              ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcomb_exp
              (mul_nonneg (by positivity) (pow_nonneg hP₂_prod_nn _)))
            hbeta_rpow_nn
      _ ≤ (∏ p ∈ disjSmallOddPairs n, Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ))) *
            (((n : ℝ) / Real.exp 1) ^ n *
              (∏ p ∈ disjPairs n,
                (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n) *
            ∏ p ∈ disjSmallOddPairs n,
              ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp_ε
              (mul_nonneg (by positivity) (pow_nonneg hP₂_prod_nn _)))
            hbeta_rpow_nn
      _ = ((n : ℝ) / Real.exp 1) ^ n *
            (∏ p ∈ disjPairs n,
              (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)) ^ n *
            ∏ p ∈ disjSmallOddPairs n,
              ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
                Real.exp (-4 * (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) *
                  (A.β p.1 p.2 : ℝ)) := by
          rw [mul_right_comm (∏ p ∈ disjSmallOddPairs n, Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ))) _ _,
            ← Finset.prod_mul_distrib]
          have hcomm : ∏ p ∈ disjSmallOddPairs n,
                Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ)) *
                  ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) =
              ∏ p ∈ disjSmallOddPairs n,
                ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
                  Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ)) :=
            Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
          dsimp only [ε]; rw [hcomm]; ring

end

end Papers.arxiv_2203_06268
