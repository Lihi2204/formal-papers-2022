module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.Basic

/-!
# Positive Lower Bound for the Limiting Information Quality Ratio

Formalizes Appendix E.4 of Williams and Heidenreich
(`arXiv:2205.00148v1`): the sample-doubling recursion for the Information Quality Ratio (IQR),
its telescoping series representation, the zero-limit extreme under constant reduction rate, and
the closed-form positive lower bound under power-law decay of the IQR reduction rate.

## Main declarations

- `Papers.arxiv_2205_00148.iqr_doubling_iter`: iterated product formula
  `I (2^n * k) = I k * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2^l * k))`.
- `Papers.arxiv_2205_00148.iqr_telescoping_sum`: finite telescoping series identity for
  `I k - I (2^N * k)`.
- `Papers.arxiv_2205_00148.iqr_limit_eq_one_sub_tsum`: infinite telescoping series
  representation for `I_inf`.
- `Papers.arxiv_2205_00148.iqr_limit_eq_zero_of_const_rate`: constant reduction rate
  `δ_{2^l k_m} = δ_m ∈ (0, 1]` drives the limiting IQR `I_inf` to `0`.
- `Papers.arxiv_2205_00148.iqrLowerBound`: lower bound
  `I_k * (1 - M_2k^(-γ) / (10^b_m * (1 - 2^(-γ))))`.
- `Papers.arxiv_2205_00148.iqr_limit_ge_lowerBound`: proof that `iqrLowerBound ≤ I_inf` under
  power-law decay `δ_{2^{n+1} k} = M_{2^{n+1} k}^(-γ) / 10^b_m` with `M_{2^n k} = 2^n * M_k`.
- `Papers.arxiv_2205_00148.iqr_limit_gt_lowerBound`: strict lower bound
  `iqrLowerBound < I_inf` when `0 < I k`.
- `Papers.arxiv_2205_00148.delta_lt_one_of_threshold`: the threshold condition implies
  `δ (2^l * k) < 1` for all `l ≥ 1`.
- `Papers.arxiv_2205_00148.iqr_limit_pos_of_power_law_decay`: main theorem proving `0 < I_inf`
  whenever `10^(-b_m / γ) * (2^γ - 1)^(-1 / γ) < M_k`.
- `Papers.arxiv_2205_00148.tendsto_iqrLowerBound_atTop`: the lower bound tightens to `I_inf`
  as the initial sample size doubles.

## Source correspondence

- `acl_latex.tex:482`: main theorem on positivity of
  `\mathcal{I}_{\infty,m}` under power-law decay of the doubling reduction rate.
- `acl_latex.tex:490-509`: doubling recurrence, product formula, telescoping series, and
  constant-rate zero extreme.
- `acl_latex.tex:516-552`: power-law reduction bound and threshold
  condition `10^{-b_m/\gamma} (2^{\gamma} - 1)^{-1/\gamma} < M_k`.

## Formalization Notes

See `README.md#formalization-notes` for the sign typo `M_k^\gamma` vs. `M_k^{-\gamma}` in
the statement prose of `acl_latex.tex:482`.
-/

public section

namespace Papers.arxiv_2205_00148

section DoublingRecursion

/-- Iterated product formula `I (2^n * k) = I k * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2^l * k))`
from the doubling update rule `I (2^{n+1} * k) = I (2^n * k) * (1 - δ (2^{n+1} * k))`. -/
theorem iqr_doubling_iter {I δ : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k) = I (2 ^ n * k) * (1 - δ (2 ^ (n + 1) * k)))
    (n : ℕ) :
    I (2 ^ n * k) = I k * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [hstep n, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), mul_assoc]

/-- Finite telescoping expansion for `I k - I (2^N * k)` along sample doublings. -/
theorem iqr_telescoping_sum {I δ : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k) = I (2 ^ n * k) * (1 - δ (2 ^ (n + 1) * k)))
    (N : ℕ) :
    I k - I (2 ^ N * k) =
      I k * ∑ n ∈ Finset.range N,
        δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, hstep N, iqr_doubling_iter hstep N]
    ring

/-- Under a constant doubling reduction rate `δ (2^l * k_m) = δ_m` with `0 < δ_m` and
`δ_m ≤ 1`, the geometric decay drives the limiting IQR `I_inf` to `0`. -/
theorem iqr_limit_eq_zero_of_const_rate {I δ : ℕ → ℝ} {k_m : ℕ} {δ_m I_inf : ℝ}
    (hδ_pos : 0 < δ_m) (hδ_le : δ_m ≤ 1)
    (hconst : ∀ l : ℕ, 1 ≤ l → δ (2 ^ l * k_m) = δ_m)
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k_m) = I (2 ^ n * k_m) * (1 - δ (2 ^ (n + 1) * k_m)))
    (hlim : Filter.Tendsto (fun N : ℕ ↦ I (2 ^ N * k_m)) Filter.atTop (nhds I_inf)) :
    I_inf = 0 := by
  have hformula : ∀ N : ℕ, I (2 ^ N * k_m) = I k_m * (1 - δ_m) ^ N := by
    intro N
    rw [iqr_doubling_iter hstep N]
    congr 1
    have hprod : ∏ l ∈ Finset.Icc 1 N, (1 - δ (2 ^ l * k_m)) =
        ∏ _l ∈ Finset.Icc 1 N, (1 - δ_m) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      rw [hconst l (Finset.mem_Icc.mp hl).1]
    rw [hprod, Finset.prod_const, Nat.card_Icc]
    simp
  have htend : Filter.Tendsto (fun N : ℕ ↦ I k_m * (1 - δ_m) ^ N) Filter.atTop (nhds 0) := by
    have h0 : 0 ≤ 1 - δ_m := by linarith
    have h1 : 1 - δ_m < 1 := by linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (I k_m)
  have hlim' : Filter.Tendsto (fun N : ℕ ↦ I k_m * (1 - δ_m) ^ N) Filter.atTop (nhds I_inf) := by
    refine hlim.congr fun N ↦ hformula N
  exact tendsto_nhds_unique hlim' htend

/-- Infinite telescoping series representation for the limiting IQR: when `0 < I k` and
`0 ≤ δ (2^l * k) ≤ 1` for all `l ≥ 1`,
`I_inf = I k * (1 - ∑' n, δ (2^(n+1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2^l * k)))`. -/
theorem iqr_limit_eq_one_sub_tsum {I δ : ℕ → ℝ} {k : ℕ} {I_inf : ℝ}
    (hIk : 0 < I k) (hδ0 : ∀ l : ℕ, 1 ≤ l → 0 ≤ δ (2 ^ l * k))
    (hδ1 : ∀ l : ℕ, 1 ≤ l → δ (2 ^ l * k) ≤ 1)
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k) = I (2 ^ n * k) * (1 - δ (2 ^ (n + 1) * k)))
    (hlim : Filter.Tendsto (fun N : ℕ ↦ I (2 ^ N * k)) Filter.atTop (nhds I_inf)) :
    I_inf = I k * (1 - ∑' n : ℕ,
      δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k))) := by
  let a : ℕ → ℝ := fun n ↦
    δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k))
  have ha0 : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    refine mul_nonneg (hδ0 (n + 1) (by omega)) ?_
    exact Finset.prod_nonneg fun l hl ↦ by linarith [hδ1 l (Finset.mem_Icc.mp hl).1]
  have hsum_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) Filter.atTop
        (nhds (1 - I_inf / I k)) := by
    have hEq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) =
        fun N : ℕ ↦ 1 - I (2 ^ N * k) / I k := by
      ext N
      have htel := iqr_telescoping_sum hstep N
      have hIk_ne : I k ≠ 0 := hIk.ne'
      dsimp [a]
      field_simp [hIk_ne]
      linarith
    rw [hEq]
    simpa using tendsto_const_nhds.sub (hlim.div_const (I k))
  have hhas : HasSum a (1 - I_inf / I k) :=
    (hasSum_iff_tendsto_nat_of_nonneg ha0 (1 - I_inf / I k)).2 hsum_tendsto
  rw [hhas.tsum_eq]
  have hIk_ne : I k ≠ 0 := hIk.ne'
  field_simp [hIk_ne]
  ring

end DoublingRecursion

section PowerLawLowerBound

/-- Closed-form lower bound `I_k * (1 - M_2k^(-γ) / (10^b_m * (1 - 2^(-γ))))` on the limiting
IQR from Equation (10) of `arXiv:2205.00148v1`. -/
noncomputable def iqrLowerBound (I_k M_2k γ b_m : ℝ) : ℝ :=
  I_k * (1 - (M_2k ^ (-γ)) / ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ))))

/-- Definitional unfolding of `iqrLowerBound`. -/
lemma iqrLowerBound_def (I_k M_2k γ b_m : ℝ) :
    iqrLowerBound I_k M_2k γ b_m =
      I_k * (1 - (M_2k ^ (-γ)) / ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ)))) := by
  rw [iqrLowerBound]

private lemma rpow_neg_two_lt_one {γ : ℝ} (hγ : 0 < γ) : (2 : ℝ) ^ (-γ) < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -γ < 0)
  simpa using h

private lemma rpow_neg_two_nonneg (γ : ℝ) : 0 ≤ (2 : ℝ) ^ (-γ) :=
  Real.rpow_nonneg (by norm_num) _

private lemma prod_Icc_le_one {f : ℕ → ℝ} {n : ℕ}
    (hf0 : ∀ l, 1 ≤ l → 0 ≤ f l) (hf1 : ∀ l, 1 ≤ l → f l ≤ 1) :
    ∏ l ∈ Finset.Icc 1 n, f l ≤ 1 := by
  have h : 0 ≤ ∏ l ∈ Finset.Icc 1 n, f l ∧ ∏ l ∈ Finset.Icc 1 n, f l ≤ 1 := by
    refine Finset.prod_induction f (fun x ↦ 0 ≤ x ∧ x ≤ 1) ?_ ⟨zero_le_one, le_rfl⟩ ?_
    · rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
      exact ⟨mul_nonneg ha0 hb0,
        (mul_le_mul_of_nonneg_right ha1 hb0).trans (by simpa using hb1)⟩
    · intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      exact ⟨hf0 l hl1, hf1 l hl1⟩
  exact h.2

private lemma delta_eq_geom {δ M : ℕ → ℝ} {k : ℕ} {γ b_m : ℝ}
    (hMk : 0 < M k) (hM_double : ∀ n : ℕ, M (2 ^ n * k) = (2 : ℝ) ^ n * M k)
    (hδ_law : ∀ n : ℕ, δ (2 ^ (n + 1) * k) = (M (2 ^ (n + 1) * k)) ^ (-γ) / (10 : ℝ) ^ b_m)
    (n : ℕ) :
    δ (2 ^ (n + 1) * k) = ((M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m) * ((2 : ℝ) ^ (-γ)) ^ n := by
  have hM2k : M (2 * k) = 2 * M k := by simpa using hM_double 1
  have h2Mk_nonneg : 0 ≤ 2 * M k := by linarith
  rw [hδ_law n, hM_double (n + 1), hM2k]
  have hbase : (2 : ℝ) ^ (n + 1) * M k = (2 : ℝ) ^ n * (2 * M k) := by
    rw [pow_succ']
    ring
  rw [hbase, Real.mul_rpow (pow_nonneg (by norm_num) n) h2Mk_nonneg,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
    mul_comm (n : ℝ) (-γ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  ring

/-- Under power-law decay `δ (2^{n+1} * k) = (M (2^{n+1} * k))^(-γ) / 10^b_m` with doubling
sample sizes `M (2^n * k) = 2^n * M k`, the limiting IQR satisfies
`iqrLowerBound (I k) (M (2 * k)) γ b_m ≤ I_inf`. -/
theorem iqr_limit_ge_lowerBound {I δ M : ℕ → ℝ} {k : ℕ} {γ b_m I_inf : ℝ}
    (hγ : 0 < γ) (hIk : 0 ≤ I k) (hMk : 0 < M k)
    (hM_double : ∀ n : ℕ, M (2 ^ n * k) = (2 : ℝ) ^ n * M k)
    (hδ_law : ∀ n : ℕ, δ (2 ^ (n + 1) * k) = (M (2 ^ (n + 1) * k)) ^ (-γ) / (10 : ℝ) ^ b_m)
    (hδ_le_one : ∀ l : ℕ, 1 ≤ l → δ (2 ^ l * k) ≤ 1)
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k) = I (2 ^ n * k) * (1 - δ (2 ^ (n + 1) * k)))
    (hlim : Filter.Tendsto (fun N : ℕ ↦ I (2 ^ N * k)) Filter.atTop (nhds I_inf)) :
    iqrLowerBound (I k) (M (2 * k)) γ b_m ≤ I_inf := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ b_m := Real.rpow_pos_of_pos (by norm_num) b_m
  have hM2k : M (2 * k) = 2 * M k := by simpa using hM_double 1
  have hM2k_pos : 0 < M (2 * k) := by linarith
  set r : ℝ := (2 : ℝ) ^ (-γ)
  set c : ℝ := (M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m
  have hr0 : 0 ≤ r := rpow_neg_two_nonneg γ
  have hr1 : r < 1 := rpow_neg_two_lt_one hγ
  have hδ_nonneg : ∀ l : ℕ, 1 ≤ l → 0 ≤ δ (2 ^ l * k) := by
    intro l hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [hδ_law n]
    have hMpos : 0 < M (2 ^ (n + 1) * k) := by
      rw [hM_double (n + 1)]
      positivity
    exact div_nonneg (Real.rpow_nonneg hMpos.le _) h10_pos.le
  have hterm_le : ∀ n : ℕ,
      δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) ≤ c * r ^ n := by
    intro n
    have hprod_le_one : ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) ≤ 1 :=
      prod_Icc_le_one (fun l hl ↦ by linarith [hδ_le_one l hl])
        (fun l hl ↦ by linarith [hδ_nonneg l hl])
    rw [delta_eq_geom hMk hM_double hδ_law n]
    exact mul_le_of_le_one_right (mul_nonneg (div_nonneg (Real.rpow_nonneg hM2k_pos.le _)
      h10_pos.le) (pow_nonneg hr0 n)) hprod_le_one
  have hgeom_sum : ∑' n : ℕ, c * r ^ n = c / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hN_bound : ∀ N : ℕ, iqrLowerBound (I k) (M (2 * k)) γ b_m ≤ I (2 ^ N * k) := by
    intro N
    have hpartial : ∑ n ∈ Finset.range N,
        δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) ≤ c / (1 - r) := by
      calc ∑ n ∈ Finset.range N,
            δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k))
        _ ≤ ∑ n ∈ Finset.range N, c * r ^ n :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
        _ ≤ ∑' n : ℕ, c * r ^ n :=
          (Summable.sum_le_tsum (Finset.range N) (fun n _ ↦
            mul_nonneg (div_nonneg (Real.rpow_nonneg hM2k_pos.le _) h10_pos.le)
              (pow_nonneg hr0 n)) ((summable_geometric_of_lt_one hr0 hr1).mul_left c))
        _ = c / (1 - r) := hgeom_sum
    have htel := iqr_telescoping_sum hstep N
    have hmul : I k - I (2 ^ N * k) ≤ I k * (c / (1 - r)) := by
      rw [htel]
      exact mul_le_mul_of_nonneg_left hpartial hIk
    rw [iqrLowerBound_def]
    have hc_div : c / (1 - r) = (M (2 * k)) ^ (-γ) / ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ))) := by
      dsimp [c, r]
      rw [div_div]
    rw [← hc_div]
    nlinarith
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hN_bound)

/-- Strict lower bound from Equation (10) of `arXiv:2205.00148v1`: when `0 < I k`, the
limiting IQR satisfies `iqrLowerBound (I k) (M (2 * k)) γ b_m < I_inf`. -/
theorem iqr_limit_gt_lowerBound {I δ M : ℕ → ℝ} {k : ℕ} {γ b_m I_inf : ℝ}
    (hγ : 0 < γ) (hIk : 0 < I k) (hMk : 0 < M k)
    (hM_double : ∀ n : ℕ, M (2 ^ n * k) = (2 : ℝ) ^ n * M k)
    (hδ_law : ∀ n : ℕ, δ (2 ^ (n + 1) * k) = (M (2 ^ (n + 1) * k)) ^ (-γ) / (10 : ℝ) ^ b_m)
    (hδ_le_one : ∀ l : ℕ, 1 ≤ l → δ (2 ^ l * k) ≤ 1)
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k) = I (2 ^ n * k) * (1 - δ (2 ^ (n + 1) * k)))
    (hlim : Filter.Tendsto (fun N : ℕ ↦ I (2 ^ N * k)) Filter.atTop (nhds I_inf)) :
    iqrLowerBound (I k) (M (2 * k)) γ b_m < I_inf := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ b_m := Real.rpow_pos_of_pos (by norm_num) b_m
  have hM2k : M (2 * k) = 2 * M k := by simpa using hM_double 1
  have hM2k_pos : 0 < M (2 * k) := by linarith
  set r : ℝ := (2 : ℝ) ^ (-γ)
  set c : ℝ := (M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) (-γ)
  have hr1 : r < 1 := rpow_neg_two_lt_one hγ
  have hc0 : 0 < c := div_pos (Real.rpow_pos_of_pos hM2k_pos _) h10_pos
  have hδ_nonneg : ∀ l : ℕ, 1 ≤ l → 0 ≤ δ (2 ^ l * k) := by
    intro l hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [hδ_law n]
    have hMpos : 0 < M (2 ^ (n + 1) * k) := by
      rw [hM_double (n + 1)]
      positivity
    exact div_nonneg (Real.rpow_nonneg hMpos.le _) h10_pos.le
  have hterm_le : ∀ n : ℕ,
      δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) ≤ c * r ^ n := by
    intro n
    have hprod_le_one : ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) ≤ 1 :=
      prod_Icc_le_one (fun l hl ↦ by linarith [hδ_le_one l hl])
        (fun l hl ↦ by linarith [hδ_nonneg l hl])
    rw [delta_eq_geom hMk hM_double hδ_law n]
    exact mul_le_of_le_one_right (mul_nonneg hc0.le (pow_nonneg hr0.le n)) hprod_le_one
  have hterm_one : δ (2 ^ 2 * k) * ∏ l ∈ Finset.Icc 1 1, (1 - δ (2 ^ l * k)) =
      c * r - c ^ 2 * r := by
    have hδ1 : δ (2 ^ 1 * k) = c := by
      simpa using delta_eq_geom hMk hM_double hδ_law 0
    have hδ2 : δ (2 ^ 2 * k) = c * r := by
      simpa using delta_eq_geom hMk hM_double hδ_law 1
    simp only [Finset.Icc_self, Finset.prod_singleton, hδ1, hδ2]
    ring
  have hgeom_sum : ∑' n : ℕ, c * r ^ n = c / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
  have hgap_pos : 0 < I k * (c ^ 2 * r) := by positivity
  have hN_bound : ∀ N : ℕ, 2 ≤ N →
      iqrLowerBound (I k) (M (2 * k)) γ b_m + I k * (c ^ 2 * r) ≤ I (2 ^ N * k) := by
    intro N hN
    have h1_mem : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hpartial : ∑ n ∈ Finset.range N,
        δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) ≤
        c / (1 - r) - c ^ 2 * r := by
      have hsplit : ∑ n ∈ Finset.range N,
          (c * r ^ n - δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k))) ≥
          c * r ^ 1 - δ (2 ^ (1 + 1) * k) * ∏ l ∈ Finset.Icc 1 1, (1 - δ (2 ^ l * k)) := by
        refine Finset.single_le_sum (f := fun n ↦
          c * r ^ n - δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)))
          (fun n _ ↦ sub_nonneg.mpr (hterm_le n)) h1_mem
      rw [Finset.sum_sub_distrib] at hsplit
      have hdiff : c ^ 2 * r ≤
          ∑ n ∈ Finset.range N, c * r ^ n -
            ∑ n ∈ Finset.range N,
              δ (2 ^ (n + 1) * k) * ∏ l ∈ Finset.Icc 1 n, (1 - δ (2 ^ l * k)) := by
        have h1eq : c * r ^ 1 -
            δ (2 ^ (1 + 1) * k) * ∏ l ∈ Finset.Icc 1 1, (1 - δ (2 ^ l * k)) = c ^ 2 * r := by
          rw [pow_one, show 1 + 1 = 2 by rfl, hterm_one]
          ring
        linarith
      have hgeom_le : ∑ n ∈ Finset.range N, c * r ^ n ≤ c / (1 - r) := by
        rw [← hgeom_sum]
        exact Summable.sum_le_tsum (Finset.range N)
          (fun n _ ↦ mul_nonneg hc0.le (pow_nonneg hr0.le n))
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left c)
      linarith
    have htel := iqr_telescoping_sum hstep N
    have hmul : I k - I (2 ^ N * k) ≤ I k * (c / (1 - r) - c ^ 2 * r) := by
      rw [htel]
      exact mul_le_mul_of_nonneg_left hpartial hIk.le
    rw [iqrLowerBound_def]
    have hc_div : c / (1 - r) = (M (2 * k)) ^ (-γ) / ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ))) := by
      dsimp [c, r]
      rw [div_div]
    rw [← hc_div]
    nlinarith
  have hge : iqrLowerBound (I k) (M (2 * k)) γ b_m + I k * (c ^ 2 * r) ≤ I_inf :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, hN_bound⟩)
  linarith

/-- Threshold equivalence for positivity of `iqrLowerBound`: when `0 < I_k`, `0 < γ`,
`0 < M_k`, and `M_2k = 2 * M_k`, the lower bound is strictly positive iff
`10^(-b_m / γ) * (2^γ - 1)^(-1 / γ) < M_k`. -/
theorem iqrLowerBound_pos_iff {I_k M_k M_2k γ b_m : ℝ}
    (hIk : 0 < I_k) (hγ : 0 < γ) (hMk : 0 < M_k) (hM2k : M_2k = 2 * M_k) :
    0 < iqrLowerBound I_k M_2k γ b_m ↔
      (10 : ℝ) ^ (-b_m / γ) * ((2 : ℝ) ^ γ - 1) ^ (-1 / γ) < M_k := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ b_m := Real.rpow_pos_of_pos (by norm_num) b_m
  have h2γ_gt_one : (1 : ℝ) < (2 : ℝ) ^ γ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hγ
  have h1m2_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := by
    linarith [rpow_neg_two_lt_one hγ]
  have hdenom_pos : 0 < (10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ)) := mul_pos h10_pos h1m2_pos
  have h2γ_mul : (2 : ℝ) ^ γ * (1 - (2 : ℝ) ^ (-γ)) = (2 : ℝ) ^ γ - 1 := by
    rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [iqrLowerBound_def, mul_pos_iff_of_pos_left hIk, sub_pos, div_lt_one hdenom_pos, hM2k,
    Real.mul_rpow (by norm_num) hMk.le]
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) (-γ)
  have h2inv : ((2 : ℝ) ^ (-γ))⁻¹ = (2 : ℝ) ^ γ := by
    rw [Real.rpow_neg (by norm_num), inv_inv]
  have hstep1 : (2 : ℝ) ^ (-γ) * M_k ^ (-γ) < (10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ)) ↔
      M_k ^ (-γ) < (10 : ℝ) ^ b_m * ((2 : ℝ) ^ γ - 1) := by
    have hmul_eq : (2 : ℝ) ^ γ * ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ))) =
        (10 : ℝ) ^ b_m * ((2 : ℝ) ^ γ - 1) := by
      rw [mul_left_comm, h2γ_mul]
    constructor
    · intro h
      have h' := mul_lt_mul_of_pos_left h (inv_pos.mpr h2neg_pos)
      rw [← mul_assoc, inv_mul_cancel₀ h2neg_pos.ne', one_mul, h2inv, hmul_eq] at h'
      exact h'
    · intro h
      have h' := mul_lt_mul_of_pos_left h h2neg_pos
      have hcancel : (2 : ℝ) ^ (-γ) * ((10 : ℝ) ^ b_m * ((2 : ℝ) ^ γ - 1)) =
          (10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ)) := by
        rw [← hmul_eq, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp
      rwa [hcancel] at h'
  rw [hstep1]
  have hprod_pos : 0 < (10 : ℝ) ^ b_m * ((2 : ℝ) ^ γ - 1) := mul_pos h10_pos (by linarith)
  have hrhs_rewrite :
      (10 : ℝ) ^ (-b_m / γ) * ((2 : ℝ) ^ γ - 1) ^ (-1 / γ) =
        ((10 : ℝ) ^ b_m * ((2 : ℝ) ^ γ - 1)) ^ (-1 / γ) := by
    rw [Real.mul_rpow h10_pos.le (by linarith), ← Real.rpow_mul (by norm_num)]
    congr 1
    ring_nf
  rw [hrhs_rewrite]
  constructor
  · intro h
    have hpow := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hMk (-γ)) h
      (by exact div_neg_of_neg_of_pos (by norm_num) hγ : -1 / γ < 0)
    rw [← Real.rpow_mul hMk.le] at hpow
    have hexp : (-γ) * (-1 / γ) = 1 := by
      field_simp [hγ.ne']
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  · intro h
    have hpow := Real.rpow_lt_rpow_of_neg
      (Real.rpow_pos_of_pos hprod_pos (-1 / γ)) h (neg_lt_zero.mpr hγ)
    rw [← Real.rpow_mul hprod_pos.le] at hpow
    have hexp : (-1 / γ) * (-γ) = 1 := by
      field_simp [hγ.ne']
    rw [hexp, Real.rpow_one] at hpow
    exact hpow

/-- The threshold condition `10^(-b_m / γ) * (2^γ - 1)^(-1 / γ) < M k` automatically guarantees
`δ (2^l * k) ≤ 1` (in fact `< 1`) for all `l ≥ 1` under power-law decay. -/
theorem delta_lt_one_of_threshold {δ M : ℕ → ℝ} {k : ℕ} {γ b_m : ℝ}
    (hγ : 0 < γ) (hMk : 0 < M k)
    (hM_double : ∀ n : ℕ, M (2 ^ n * k) = (2 : ℝ) ^ n * M k)
    (hδ_law : ∀ n : ℕ, δ (2 ^ (n + 1) * k) = (M (2 ^ (n + 1) * k)) ^ (-γ) / (10 : ℝ) ^ b_m)
    (hthresh : (10 : ℝ) ^ (-b_m / γ) * ((2 : ℝ) ^ γ - 1) ^ (-1 / γ) < M k)
    {l : ℕ} (hl : 1 ≤ l) :
    δ (2 ^ l * k) < 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hM2k : M (2 * k) = 2 * M k := by simpa using hM_double 1
  have hlb_pos : 0 < iqrLowerBound 1 (M (2 * k)) γ b_m :=
    (iqrLowerBound_pos_iff one_pos hγ hMk hM2k).2 hthresh
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ b_m := Real.rpow_pos_of_pos (by norm_num) b_m
  have hr0 : 0 ≤ (2 : ℝ) ^ (-γ) := rpow_neg_two_nonneg γ
  have hr1 : (2 : ℝ) ^ (-γ) < 1 := rpow_neg_two_lt_one hγ
  have hc_lt : (M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m < 1 - (2 : ℝ) ^ (-γ) := by
    rw [iqrLowerBound_def, one_mul, sub_pos, div_lt_one (mul_pos h10_pos (sub_pos.mpr hr1))]
      at hlb_pos
    exact (div_lt_iff₀ h10_pos).mpr (by simpa [mul_comm] using hlb_pos)
  rw [delta_eq_geom hMk hM_double hδ_law n]
  have hpow_le : ((2 : ℝ) ^ (-γ)) ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hc_nonneg : 0 ≤ (M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) h10_pos.le
  calc ((M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m) * ((2 : ℝ) ^ (-γ)) ^ n
      ≤ ((M (2 * k)) ^ (-γ) / (10 : ℝ) ^ b_m) * 1 := mul_le_mul_of_nonneg_left hpow_le hc_nonneg
    _ < 1 - (2 : ℝ) ^ (-γ) := by simpa using hc_lt
    _ ≤ 1 := by linarith

/-- Main theorem of Appendix E.4 (`arXiv:2205.00148v1`, line 482): if the doubling IQR
reduction rate decays as a power law `δ_{2^{n+1} k, m} = M_{2^{n+1} k}^(-γ) / 10^b_m` with
`M_{2^n k} = 2^n M_k`, `γ > 0`, `I k > 0`, and `M_k > 10^(-b_m / γ) (2^γ - 1)^(-1 / γ)`, then
the limiting IQR `I_inf` strictly exceeds `iqrLowerBound` and is strictly positive. -/
theorem iqr_limit_pos_of_power_law_decay {I δ M : ℕ → ℝ} {k : ℕ} {γ b_m I_inf : ℝ}
    (hγ : 0 < γ) (hIk : 0 < I k) (hMk : 0 < M k)
    (hM_double : ∀ n : ℕ, M (2 ^ n * k) = (2 : ℝ) ^ n * M k)
    (hδ_law : ∀ n : ℕ, δ (2 ^ (n + 1) * k) = (M (2 ^ (n + 1) * k)) ^ (-γ) / (10 : ℝ) ^ b_m)
    (hstep : ∀ n : ℕ, I (2 ^ (n + 1) * k) = I (2 ^ n * k) * (1 - δ (2 ^ (n + 1) * k)))
    (hlim : Filter.Tendsto (fun N : ℕ ↦ I (2 ^ N * k)) Filter.atTop (nhds I_inf))
    (hthresh : (10 : ℝ) ^ (-b_m / γ) * ((2 : ℝ) ^ γ - 1) ^ (-1 / γ) < M k) :
    iqrLowerBound (I k) (M (2 * k)) γ b_m < I_inf ∧ 0 < I_inf := by
  have hM2k : M (2 * k) = 2 * M k := by simpa using hM_double 1
  have hδ_le_one : ∀ l : ℕ, 1 ≤ l → δ (2 ^ l * k) ≤ 1 :=
    fun l hl ↦ (delta_lt_one_of_threshold hγ hMk hM_double hδ_law hthresh hl).le
  have hlb_pos : 0 < iqrLowerBound (I k) (M (2 * k)) γ b_m :=
    (iqrLowerBound_pos_iff hIk hγ hMk hM2k).2 hthresh
  have hgt : iqrLowerBound (I k) (M (2 * k)) γ b_m < I_inf :=
    iqr_limit_gt_lowerBound hγ hIk hMk hM_double hδ_law hδ_le_one hstep hlim
  exact ⟨hgt, lt_trans hlb_pos hgt⟩

/-- As the initial sample size doubles (`k ↦ 2^N * k`), the closed-form lower bound tightens
to the limiting IQR `I_inf`. -/
theorem tendsto_iqrLowerBound_atTop {I M : ℕ → ℝ} {k : ℕ} {γ b_m I_inf : ℝ}
    (hγ : 0 < γ) (hMk : 0 < M k)
    (hM_double : ∀ n : ℕ, M (2 ^ n * k) = (2 : ℝ) ^ n * M k)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ I (2 ^ N * k)) Filter.atTop (nhds I_inf)) :
    Filter.Tendsto (fun N : ℕ ↦ iqrLowerBound (I (2 ^ N * k)) (M (2 ^ (N + 1) * k)) γ b_m)
      Filter.atTop (nhds I_inf) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-γ) := rpow_neg_two_nonneg γ
  have hr1 : (2 : ℝ) ^ (-γ) < 1 := rpow_neg_two_lt_one hγ
  have hM2k : M (2 * k) = 2 * M k := by simpa using hM_double 1
  have h2Mk_nonneg : 0 ≤ 2 * M k := by linarith
  have hdenom_ne : (10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ)) ≠ 0 := by
    have h10 : (0 : ℝ) < (10 : ℝ) ^ b_m := Real.rpow_pos_of_pos (by norm_num) b_m
    linarith [mul_pos h10 (sub_pos.mpr hr1)]
  have hfactor : Filter.Tendsto
      (fun N : ℕ ↦ 1 - (M (2 ^ (N + 1) * k)) ^ (-γ) /
        ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ))))
      Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun N : ℕ ↦ (M (2 ^ (N + 1) * k)) ^ (-γ)) Filter.atTop
        (nhds 0) := by
      have hrewrite : (fun N : ℕ ↦ (M (2 ^ (N + 1) * k)) ^ (-γ)) =
          fun N : ℕ ↦ (2 * M k) ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ N := by
        ext N
        rw [hM_double (N + 1)]
        have hbase : (2 : ℝ) ^ (N + 1) * M k = (2 : ℝ) ^ N * (2 * M k) := by
          rw [pow_succ']
          ring
        rw [hbase, Real.mul_rpow (pow_nonneg (by norm_num) N) h2Mk_nonneg,
          ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num),
          mul_comm (N : ℝ) (-γ), Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_comm]
      rw [hrewrite]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((2 * M k) ^ (-γ))
    simpa using tendsto_const_nhds.sub (hpow.div_const ((10 : ℝ) ^ b_m * (1 - (2 : ℝ) ^ (-γ))))
  have hmul := hlim.mul hfactor
  simpa [iqrLowerBound_def] using hmul

/-- Intended-domain sanity check: with `I k = 1 / 4`, `M k = 10`, `γ = 1`, and `b_m = 0`, the
lower bound is `9 / 40 > 0`. -/
theorem exists_nondegenerate_iqr_lower_bound :
    iqrLowerBound (1 / 4) 20 1 0 = 9 / 40 ∧ 0 < iqrLowerBound (1 / 4) 20 1 0 := by
  rw [iqrLowerBound_def]
  simp only [Real.rpow_zero, Real.rpow_neg_one]
  norm_num

end PowerLawLowerBound

end Papers.arxiv_2205_00148

end
