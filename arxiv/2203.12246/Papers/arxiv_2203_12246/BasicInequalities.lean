module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu
   Lin, Xiaoming Sun, "New Distinguishers for Negation-Limited Weak Pseudorandom Functions",
   arXiv:2203.12246, https://arxiv.org/abs/2203.12246. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BoundedDifferences
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2203_12246.AlternatingNegation
public import Papers.arxiv_2203_12246.SliceBasis
public import Papers.arxiv_2203_12246.SliceFourier
public import Papers.arxiv_2203_12246.SliceInfluence

import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Inequalities and Concentration of `k`-Monotone Functions on Slices

Formalization of Sections 2.3 and 3 of Chen, Guo, Li, Lin, and Sun,
*New Distinguishers for Negation-Limited Weak Pseudorandom Functions* (`arXiv:2203.12246`,
`paper.tex:313-406`).

## Main definitions

* `Papers.arxiv_2203_12246.sliceRestrict`: restriction `f|_r` of `f : {0, 1}ⁿ → ℝ` to `Slice n r`.
* `Papers.arxiv_2203_12246.IsConcentrated`: `(t, d, ε)`-concentration on middle slices
  (`paper.tex:353-357`).

## Main results

* `Papers.arxiv_2203_12246.hoeffding_bound`: Theorem 2.13 (`paper.tex:315-318`), Hoeffding
  inequality for independent bounded random variables.
* `Papers.arxiv_2203_12246.hoeffding_iid_samples`,
  `Papers.arxiv_2203_12246.hoeffding_iid_samples_logb2`: Corollary 2.14 (`Coro:Heff`,
  `paper.tex:320-324`).
* `Papers.arxiv_2203_12246.binomial_middle_slice_lower`,
  `Papers.arxiv_2203_12246.binomial_middle_slice_upper`: Proposition 2.15 (`prop:binomial`,
  `paper.tex:328-342`), two-sided non-asymptotic bounds `C(n, r) / 2ⁿ = Θ(1 / √n) · 2^{-Θ(t²/n)}`.
* `Papers.arxiv_2203_12246.sum_sliceTotalInfluence_le`: Proposition 3.3 (`prop:main`,
  `paper.tex:365-367`), `∑_{r=0}^{n-1} I[f|_r] ≤ k n` for every `k`-monotone `f`.
* `Papers.arxiv_2203_12246.kMonotone_isConcentrated`: Lemma 3.2 (`lm:main`,
  `paper.tex:359-362`), every `k`-monotone function is `(t, d, ε)`-concentrated whenever
  `1 < t ≤ n`, `0 ≤ d`, `0 < ε`, and `d ε ≥ 2 k n / t`.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Probability Finset Real
open scoped BigOperators

/-! ### Section 2.3: Hoeffding bound and binomial central-slice estimates -/

/-- **Hoeffding Bound** (Theorem 2.13, `paper.tex:315-318`): for independent random variables
`X_i ∈ [a_i, b_i]` under a product `PMF`, `Pr[|∑ X_i - 𝔼[∑ X_i]| ≥ θ] ≤
  2 exp(-2 θ² / ∑ (b_i - a_i)²)`. -/
theorem hoeffding_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ) (a b : ι → ℝ)
    (hX : ∀ i u, X i u ∈ Set.Icc (a i) (b i)) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((PMF.pi p).toOuterMeasure
      {ω | θ ≤ |(∑ i, X i (ω i)) - ∑ y, (PMF.pi p y).toReal * (∑ i, X i (y i))|}).toReal ≤
    2 * Real.exp (-2 * θ ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have hbd : HasBoundedDifferences (fun ω : ∀ i, α i => ∑ i, X i (ω i)) (fun i => b i - a i) :=
    hasBoundedDifferences_sum fun i u v => by
      have hu := hX i u
      have hv := hX i v
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  exact hbd.pi_abs_sub_mean_ge p hθ

/-- **Hoeffding Sample Complexity** (Corollary 2.14, `Coro:Heff`, `paper.tex:320-324`, natural log):
for `m` i.i.d. samples of a random variable `X ∈ [l, u]`, the empirical mean is within `ε` of
`𝔼[X]` except with probability at most `δ` whenever `m ≥ (u - l)² ln(2 / δ) / (2 ε²)`. -/
theorem hoeffding_iid_samples {α : Type*} [Fintype α] (p : PMF α) (X : α → ℝ)
    {l u ε δ : ℝ} (hlu : l ≤ u) (hX : ∀ a, X a ∈ Set.Icc l u)
    (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ} (hm_pos : 0 < m)
    (hm : (u - l) ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) ≤ (m : ℝ)) :
    ((PMF.pi fun _ : Fin m => p).toOuterMeasure
      {ω | ε ≤ |(∑ i : Fin m, X (ω i)) / (m : ℝ) - ∑ a, (p a).toReal * X a|}).toReal ≤ δ := by
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmean : ∑ y : Fin m → α, ((PMF.pi fun _ : Fin m => p) y).toReal * (∑ i : Fin m, X (y i)) =
      (m : ℝ) * ∑ a, (p a).toReal * X a := by
    rw [PMF.sum_pi_mul_sum (p := fun _ : Fin m => p) (score := fun _ a => X a)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hevent : {ω : Fin m → α |
      ε ≤ |(∑ i : Fin m, X (ω i)) / (m : ℝ) - ∑ a, (p a).toReal * X a|} =
      {ω : Fin m → α |
        (m : ℝ) * ε ≤ |(∑ i : Fin m, X (ω i)) -
          ∑ y, ((PMF.pi fun _ : Fin m => p) y).toReal * (∑ i : Fin m, X (y i))|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean]
    have hrew : (∑ i : Fin m, X (ω i)) / (m : ℝ) - ∑ a, (p a).toReal * X a =
        ((∑ i : Fin m, X (ω i)) - (m : ℝ) * ∑ a, (p a).toReal * X a) / (m : ℝ) := by
      field_simp
    rw [hrew, abs_div, abs_of_pos hm_r, le_div_iff₀ hm_r, mul_comm]
  rw [hevent]
  by_cases hlu_eq : u = l
  · -- Constant random variable: deviation is always `0 < m * ε`.
    have hzero : {ω : Fin m → α | (m : ℝ) * ε ≤ |(∑ i : Fin m, X (ω i)) -
        ∑ y, ((PMF.pi fun _ : Fin m => p) y).toReal * (∑ i : Fin m, X (y i))|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hmean]
      have hconst : ∀ a, X a = l := fun a => by
        have := hX a
        linarith [this.1, this.2]
      have hp1 : ∑ a, (p a).toReal = 1 := by
        simpa [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)] using
          congrArg ENNReal.toReal ((tsum_fintype (fun a => p a)).symm.trans (PMF.tsum_coe p))
      have h1 : ∑ i : Fin m, X (ω i) = (m : ℝ) * l := by simp [hconst]
      have h2 : ∑ a, (p a).toReal * X a = l := by
        simp_rw [hconst, ← Finset.sum_mul, hp1, one_mul]
      rw [h1, h2, sub_self, abs_zero]
      positivity
    rw [hzero]
    simp [le_of_lt hδ]
  · have hlu_lt : l < u := lt_of_le_of_ne hlu (Ne.symm hlu_eq)
    have hbd := hoeffding_bound (fun _ : Fin m => p) (fun _ a => X a)
      (fun _ => l) (fun _ => u) (fun _ a => hX a) (by positivity : 0 ≤ (m : ℝ) * ε)
    refine hbd.trans ?_
    have hsum : ∑ _i : Fin m, (u - l) ^ 2 = (m : ℝ) * (u - l) ^ 2 := by simp
    rw [hsum]
    have hul_pos : 0 < (u - l) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlu_lt)
    have hexp_le : -2 * ((m : ℝ) * ε) ^ 2 / ((m : ℝ) * (u - l) ^ 2) ≤ -Real.log (2 / δ) := by
      have hm' : (u - l) ^ 2 * Real.log (2 / δ) ≤ 2 * ε ^ 2 * (m : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)).mp hm
        linarith
      rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) * (u - l) ^ 2)]
      nlinarith
    calc 2 * Real.exp (-2 * ((m : ℝ) * ε) ^ 2 / ((m : ℝ) * (u - l) ^ 2))
        ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ := by field_simp

/-- Corollary 2.14 (`Coro:Heff`, `paper.tex:320-324`) stated with base-2 logarithm
(as in `paper.tex:204`, for `δ ≤ 1`). -/
theorem hoeffding_iid_samples_logb2 {α : Type*} [Fintype α] (p : PMF α) (X : α → ℝ)
    {l u ε δ : ℝ} (hlu : l ≤ u) (hX : ∀ a, X a ∈ Set.Icc l u)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {m : ℕ} (hm_pos : 0 < m)
    (hm : (u - l) ^ 2 * Real.logb 2 (2 / δ) / (2 * ε ^ 2) ≤ (m : ℝ)) :
    ((PMF.pi fun _ : Fin m => p).toOuterMeasure
      {ω | ε ≤ |(∑ i : Fin m, X (ω i)) / (m : ℝ) - ∑ a, (p a).toReal * X a|}).toReal ≤ δ := by
  refine hoeffding_iid_samples p X hlu hX hε hδ0 hm_pos (le_trans ?_ hm)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlog_le : Real.log (2 / δ) ≤ Real.logb 2 (2 / δ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)) (by positivity)

/-! ### Central binomial and middle-slice binomial bounds (Proposition 2.15, `prop:binomial`) -/

/-- Exact quadratic lower bound on the central binomial coefficient:
`16^m ≤ 4 m * C(2 m, m)^2` for all `m ≥ 1`. -/
private theorem pow_sixteen_le_centralBinom_sq (m : ℕ) (hm : 1 ≤ m) :
    16 ^ m ≤ 4 * m * (2 * m).choose m ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ m hm ih =>
    have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      have := Nat.succ_mul_centralBinom_succ m
      simpa only [Nat.centralBinom_eq_two_mul_choose] using this
    have hmul : (m + 1) * (16 ^ (m + 1)) ≤
      (m + 1) * (4 * (m + 1) * (2 * (m + 1)).choose (m + 1) ^ 2) := by
      calc (m + 1) * 16 ^ (m + 1)
          = 16 * (m + 1) * 16 ^ m := by rw [pow_succ]; ring
        _ ≤ 16 * (m + 1) * (4 * m * (2 * m).choose m ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 64 * m * (m + 1) * (2 * m).choose m ^ 2 := by ring
        _ ≤ 16 * (2 * m + 1) ^ 2 * (2 * m).choose m ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = 4 * (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by ring
        _ = 4 * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by rw [hrec]
        _ = (m + 1) * (4 * (m + 1) * (2 * (m + 1)).choose (m + 1) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)

/-- Central slice lower bound: `C(n, ⌊n/2⌋) / 2ⁿ ≥ 1 / (2 √n)` for every `n ≥ 1`. -/
theorem choose_half_div_two_pow_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt (n : ℝ)) ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  suffices hsq : ((2 : ℝ) ^ n) ^ 2 ≤ ((n.choose (n / 2) : ℝ) * (2 * Real.sqrt (n : ℝ))) ^ 2 by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have h2 : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * (2 * Real.sqrt (n : ℝ)) := by positivity
    nlinarith
  rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
  have h4n : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4n]
  suffices hnat : 4 ^ n ≤ n.choose (n / 2) ^ 2 * (4 * n) by
    have hcast : ((4 ^ n : ℕ) : ℝ) ≤ ((n.choose (n / 2) ^ 2 * (4 * n) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 1 ≤ m := by omega
    rw [Nat.mul_div_right m (by norm_num)]
    have h := pow_sixteen_le_centralBinom_sq m hm
    have h4 : 4 ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
    rw [h4]
    calc 16 ^ m ≤ 4 * m * (2 * m).choose m ^ 2 := h
      _ ≤ (2 * m).choose m ^ 2 * (4 * (2 * m)) := by nlinarith
  · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hc : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m, Nat.choose_succ_succ', Nat.choose_symm_half]
      omega
    have h := pow_sixteen_le_centralBinom_sq (m + 1) hm1
    rw [← hc] at h
    rw [show (2 * m + 1) / 2 = m by omega]
    have h16 : 16 ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
    rw [h16] at h
    have hle : 4 * (m + 1) * (2 * (2 * m + 1).choose m) ^ 2 ≤
        4 * ((2 * m + 1).choose m ^ 2 * (4 * (2 * m + 1))) := by
      have : 4 * (m + 1) * 4 ≤ 4 * (4 * (2 * m + 1)) := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left (h.trans hle) (by norm_num)

/-- Central slice upper bound: `C(n, r) / 2ⁿ ≤ 1 / √n` for every `n ≥ 1` and `r`. -/
theorem choose_div_two_pow_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (n.choose r : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmid : (n.choose r : ℝ) ≤ (n.choose (n / 2) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_middle r n)
  refine (div_le_div_of_nonneg_right hmid (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos, one_mul]
  suffices hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have h2 : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n : ℝ) := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
  have h4n : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4n]
  have hnat : n.choose (n / 2) ^ 2 * n ≤ 4 ^ n :=
    (Nat.mul_le_mul_left _ (Nat.le_succ n)).trans (choose_half_sq_mul_le n)
  exact_mod_cast hnat

/-- Ratio of `C(n, m - s)` to `C(n, m)` as a product of `s` fractions for `m = n / 2` and
`s ≤ m`. -/
private theorem choose_sub_eq_prod_mul_choose {n s : ℕ} (hs : s ≤ n / 2) :
    (n.choose (n / 2 - s) : ℝ) =
      (∏ j ∈ Finset.range s, (((n / 2 - j : ℕ) : ℝ) / ((n - n / 2 + 1 + j : ℕ) : ℝ))) *
        (n.choose (n / 2) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ← ih (Nat.le_of_succ_le hs)]
    have hstep : (n.choose (n / 2 - (s + 1)) : ℝ) * ((n - n / 2 + 1 + s : ℕ) : ℝ) =
        (n.choose (n / 2 - s) : ℝ) * ((n / 2 - s : ℕ) : ℝ) := by
      have h1 : n / 2 - s = (n / 2 - (s + 1)) + 1 := by omega
      have h2 : n - (n / 2 - (s + 1)) = n - n / 2 + 1 + s := by omega
      have hnat := Nat.choose_succ_right_eq n (n / 2 - (s + 1))
      rw [← h1, h2] at hnat
      have hcast : (n.choose (n / 2 - s) : ℝ) * ((n / 2 - s : ℕ) : ℝ) =
          (n.choose (n / 2 - (s + 1)) : ℝ) * ((n - n / 2 + 1 + s : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hden : (0 : ℝ) < ((n - n / 2 + 1 + s : ℕ) : ℝ) := by positivity
    field_simp [ne_of_gt hden]
    linarith

/-- **Proposition 2.15 lower bound** (`prop:binomial`, `paper.tex:328-342`):
for `n ≥ 1`, `n / 4 ≤ r ≤ 3 n / 4`, and `|r - n / 2| ≤ t / 2`,
`C(n, r) / 2ⁿ ≥ (1 / (2 √n)) · exp(-2 t² / n)`. -/
theorem binomial_middle_slice_lower {n r : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (hr1 : n ≤ 4 * r) (hr2 : 4 * r ≤ 3 * n)
    (ht : |(r : ℝ) - (n : ℝ) / 2| ≤ t / 2) :
    (1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ)) ≤
      (n.choose r : ℝ) / (2 : ℝ) ^ n := by
  -- By symmetry `C(n, r) = C(n, n - r)`, reduce to `r' ≤ n / 2`.
  have hred : ∀ r' : ℕ, n ≤ 4 * r' → r' ≤ n / 2 → (n : ℝ) / 2 - (r' : ℝ) ≤ t / 2 →
      (1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ)) ≤
        (n.choose r' : ℝ) / (2 : ℝ) ^ n := by
    intro r' hr'1 hr'2 ht'
    set m := n / 2
    set s := m - r'
    have hs_le : s ≤ m := Nat.sub_le m r'
    have hs_r : (s : ℝ) ≤ t / 2 := by
      have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * m ≤ n := Nat.mul_div_le n 2
        have hcast : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      rw [Nat.cast_sub hr'2]
      linarith
    have hratio := choose_sub_eq_prod_mul_choose (n := n) (s := s) hs_le
    rw [show m - s = r' by omega] at hratio
    have hprod_ge : Real.exp (-(4 * (s : ℝ) * ((s : ℝ) + 1) / (n : ℝ))) ≤
        ∏ j ∈ Finset.range s, (((m - j : ℕ) : ℝ) / ((n - m + 1 + j : ℕ) : ℝ)) := by
      have hsum_eq : ∑ j ∈ Finset.range s, (8 * ((j : ℝ) + 1) / (n : ℝ)) =
          4 * (s : ℝ) * ((s : ℝ) + 1) / (n : ℝ) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have hgauss : ∑ j ∈ Finset.range s, ((j : ℝ) + 1) = (s : ℝ) * ((s : ℝ) + 1) / 2 := by
          induction s with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        rw [hgauss]
        ring
      rw [← hsum_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun j hj => ?_
      have hjs : j < s := Finset.mem_range.mp hj
      have hmj_pos : 0 < m - j := by omega
      have hmj_r : (n : ℝ) / 4 ≤ ((m - j : ℕ) : ℝ) := by
        have : n ≤ 4 * (m - j) := by omega
        have hcast : (n : ℝ) ≤ (4 * (m - j) : ℕ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hnum_le : ((n - m + 1 + j : ℕ) : ℝ) - ((m - j : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
        have hnat : n - m + 1 + j - (m - j) ≤ 2 * (j + 1) := by omega
        have hle : m - j ≤ n - m + 1 + j := by omega
        have hcast : ((n - m + 1 + j - (m - j) : ℕ) : ℝ) ≤ (2 * (j + 1) : ℕ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hle] at hcast
        push_cast at hcast ⊢; linarith
      have hstep : ((n - m + 1 + j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) ≤
          Real.exp (8 * ((j : ℝ) + 1) / (n : ℝ)) := by
        have h1 : ((n - m + 1 + j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) =
            1 + (((n - m + 1 + j : ℕ) : ℝ) - ((m - j : ℕ) : ℝ)) / ((m - j : ℕ) : ℝ) := by
          have : ((m - j : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        have h2 : (((n - m + 1 + j : ℕ) : ℝ) - ((m - j : ℕ) : ℝ)) / ((m - j : ℕ) : ℝ) ≤
            8 * ((j : ℝ) + 1) / (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith
        calc ((n - m + 1 + j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)
            ≤ 1 + 8 * ((j : ℝ) + 1) / (n : ℝ) := by linarith
          _ ≤ Real.exp (8 * ((j : ℝ) + 1) / (n : ℝ)) := by
              linarith [Real.add_one_le_exp (8 * ((j : ℝ) + 1) / (n : ℝ))]
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : 0 < ((n - m + 1 + j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ))
        hstep
      simpa [inv_div] using hinv
    have hexp_le : -2 * t ^ 2 / (n : ℝ) ≤ -(4 * (s : ℝ) * ((s : ℝ) + 1) / (n : ℝ)) := by
      have hss : 4 * (s : ℝ) * ((s : ℝ) + 1) ≤ 2 * t ^ 2 := by
        by_cases hs0 : s = 0
        · simp only [hs0, Nat.cast_zero, mul_zero, zero_mul]
          positivity
        · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
          nlinarith [hs_r]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show -2 * t ^ 2 / (n : ℝ) = -(2 * t ^ 2 / (n : ℝ)) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hss (le_of_lt hn_pos)
    have hmid := choose_half_div_two_pow_ge hn
    calc (1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ))
        ≤ ((n.choose m : ℝ) / (2 : ℝ) ^ n) *
            Real.exp (-(4 * (s : ℝ) * ((s : ℝ) + 1) / (n : ℝ))) :=
          mul_le_mul hmid (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
      _ ≤ ((n.choose m : ℝ) / (2 : ℝ) ^ n) *
            ∏ j ∈ Finset.range s, (((m - j : ℕ) : ℝ) / ((n - m + 1 + j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = (n.choose r' : ℝ) / (2 : ℝ) ^ n := by rw [hratio]; ring
  by_cases hle : r ≤ n / 2
  · refine hred r hr1 hle ?_
    have := (abs_le.mp ht).1
    linarith
  · have hr_le : r ≤ n := by omega
    rw [← Nat.choose_symm hr_le]
    refine hred (n - r) (by omega) (by omega) ?_
    rw [Nat.cast_sub hr_le]
    have := (abs_le.mp ht).2
    linarith

/-- **Proposition 2.15 upper bound** (`prop:binomial`, `paper.tex:328-342`):
for `n ≥ 1` and `r ≤ n`, setting `s = |⌊n/2⌋ - r|` (in `ℕ`),
`C(n, r) / 2ⁿ ≤ (1 / √n) · exp(-s² / n)`. -/
theorem binomial_middle_slice_upper {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    let s : ℕ := if r ≤ n / 2 then n / 2 - r else n / 2 - (n - r)
    (n.choose r : ℝ) / (2 : ℝ) ^ n ≤
      (1 / Real.sqrt (n : ℝ)) * Real.exp (-((s : ℝ) ^ 2 / (n : ℝ))) := by
  intro s
  have hred : ∀ r' : ℕ, r' ≤ n / 2 →
      (n.choose r' : ℝ) / (2 : ℝ) ^ n ≤
        (1 / Real.sqrt (n : ℝ)) * Real.exp (-(((n / 2 - r' : ℕ) : ℝ) ^ 2 / (n : ℝ))) := by
    intro r' hr'
    set m := n / 2
    set k := m - r'
    have hk_le : k ≤ m := Nat.sub_le m r'
    have hratio := choose_sub_eq_prod_mul_choose (n := n) (s := k) hk_le
    rw [show m - k = r' by omega] at hratio
    have hprod_le :
        ∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) / ((n - m + 1 + j : ℕ) : ℝ)) ≤
          Real.exp (-((k : ℝ) ^ 2 / (n : ℝ))) := by
      have hsum_odd : ∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (n : ℝ) =
        (k : ℝ) ^ 2 / (n : ℝ) := by
        rw [← Finset.sum_div]
        congr 1
        induction k with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      rw [← hsum_odd, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hden_le : ((n - m + 1 + j : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show n - m + 1 + j ≤ n by omega)
      have hnum_ge : 2 * (j : ℝ) + 1 ≤ ((n - m + 1 + j : ℕ) : ℝ) - ((m - j : ℕ) : ℝ) := by
        have hle : m - j ≤ n - m + 1 + j := by omega
        have hnat : 2 * j + 1 ≤ n - m + 1 + j - (m - j) := by omega
        have hcast : ((2 * j + 1 : ℕ) : ℝ) ≤ ((n - m + 1 + j - (m - j) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hle] at hcast
        push_cast at hcast ⊢; linarith
      have hfrac : (((m - j : ℕ) : ℝ) / ((n - m + 1 + j : ℕ) : ℝ)) ≤
          1 - (2 * (j : ℝ) + 1) / (n : ℝ) := by
        have hden_pos : (0 : ℝ) < ((n - m + 1 + j : ℕ) : ℝ) := by positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have h1 : (((m - j : ℕ) : ℝ) / ((n - m + 1 + j : ℕ) : ℝ)) =
            1 - (((n - m + 1 + j : ℕ) : ℝ) - ((m - j : ℕ) : ℝ)) /
              ((n - m + 1 + j : ℕ) : ℝ) := by
          field_simp; ring
        have h2 : (2 * (j : ℝ) + 1) / (n : ℝ) ≤
            (((n - m + 1 + j : ℕ) : ℝ) - ((m - j : ℕ) : ℝ)) / ((n - m + 1 + j : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hden_pos]
          nlinarith
        linarith
      exact hfrac.trans (by
        have := Real.add_one_le_exp (-((2 * (j : ℝ) + 1) / (n : ℝ)))
        linarith)
    have hmid := choose_div_two_pow_le_inv_sqrt hn m
    calc (n.choose r' : ℝ) / (2 : ℝ) ^ n
        = (∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) / ((n - m + 1 + j : ℕ) : ℝ))) *
            ((n.choose m : ℝ) / (2 : ℝ) ^ n) := by rw [hratio]; ring
      _ ≤ Real.exp (-((k : ℝ) ^ 2 / (n : ℝ))) * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul hprod_le hmid (by positivity) (by positivity)
      _ = (1 / Real.sqrt (n : ℝ)) * Real.exp (-((k : ℝ) ^ 2 / (n : ℝ))) := mul_comm _ _
  by_cases hle : r ≤ n / 2
  · simp only [s, hle, ↓reduceIte]
    exact hred r hle
  · simp only [s, hle, ↓reduceIte]
    rw [← Nat.choose_symm hr]
    exact hred (n - r) (by omega)

/-! ### Section 3: Concentration property of `k`-monotone functions -/

/-- Restriction `f|_r` of a function `f : {0, 1}ⁿ → ℝ` to `Slice n r` (`paper.tex:351`). -/
def sliceRestrict {n : ℕ} (f : BitString n → ℝ) (r : ℕ) : Slice n r → ℝ :=
  fun x => f x.1

/-- Pointwise evaluation of `sliceRestrict`. -/
theorem sliceRestrict_apply {n : ℕ} (f : BitString n → ℝ) (r : ℕ) (x : Slice n r) :
    sliceRestrict f r x = f x.1 := by rfl

/-- `(t, d, ε)`-concentration (`paper.tex:353-357`): for some middle slice `r` satisfying
`n / 2 - t / 2 ≤ r ≤ n / 2 + t / 2`, the Fourier weight strictly above degree `d` is `< ε`. -/
def IsConcentrated {n : ℕ} (t : ℝ) (d : ℕ) (ε : ℝ) (f : BitString n → ℝ) : Prop :=
  ∃ r : ℕ, r ≤ n ∧ (n : ℝ) / 2 - t / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (n : ℝ) / 2 + t / 2 ∧
    sliceWeightGt (sliceRestrict f r) d < ε

/-- Characterization unfolding `IsConcentrated`. -/
theorem isConcentrated_iff {n : ℕ} (t : ℝ) (d : ℕ) (ε : ℝ) (f : BitString n → ℝ) :
    IsConcentrated t d ε f ↔
      ∃ r : ℕ, r ≤ n ∧ (n : ℝ) / 2 - t / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (n : ℝ) / 2 + t / 2 ∧
        sliceWeightGt (sliceRestrict f r) d < ε := by rfl

/-- For a monotone Boolean function `h`, the `-1` set on slice `r` expands into slice `r + 1`,
and the `+1` set contracts from slice `r - 1`. -/
private theorem monotone_slice_influence_step {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    {h : BooleanFunction n} (hh : Monotone h) :
    let fh (s : ℕ) : Slice n s → ℝ := sliceRestrict (fun x => signVal (h x)) s
    let μ (s : ℕ) : ℝ := sliceDensity (Finset.univ.filter fun x : Slice n s => fh s x = -1)
    (1 / (n : ℝ)) * sliceTotalInfluence (fh r) ≤ μ (r + 1) - μ r ∧
    (1 / (n : ℝ)) * sliceTotalInfluence (fh r) ≤ μ r - μ (r - 1) := by
  intro fh μ
  have hval : ∀ s (x : Slice n s), fh s x = 1 ∨ fh s x = -1 := fun s x => by
    unfold fh sliceRestrict
    dsimp only
    cases hx : h x.1
    · left; simp
    · right; simp
  have how := odonnell_wimmer_shadow_influence hr0 hrn (fh r) (hval r)
  set A : Finset (Slice n r) := Finset.univ.filter fun x => fh r x = -1
  have hsub_up : upperShadow A ⊆ Finset.univ.filter fun x : Slice n (r + 1) => fh (r + 1) x =
    -1 := by
    intro x hx
    obtain ⟨y, hyA, hyx⟩ := mem_upperShadow.mp hx
    have hy_true : h y.1 = true := by
      have hhy := (Finset.mem_filter.mp hyA).2
      unfold fh sliceRestrict at hhy
      dsimp only at hhy
      cases hyb : h y.1
      · rw [hyb, signVal_false] at hhy
        norm_num at hhy
      · rfl
    have hx_true : h x.1 = true := le_antisymm (Bool.le_true _) (hy_true ▸ hh hyx.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fh, sliceRestrict, hx_true]⟩
  have h1 : (1 / (n : ℝ)) * sliceTotalInfluence (fh r) ≤ μ (r + 1) - μ r := by
    have hle1 := how.1.trans (how.2.trans (min_le_left _ _))
    have hle2 := sliceDensity_mono hsub_up
    dsimp only [μ]
    linarith
  -- For the lower step, apply O'Donnell–Wimmer to `-fh r` (whose `-1` set is `Aᶜ`, monotone
  -- downward).
  have hneg_val : ∀ x : Slice n r, (-fh r x) = 1 ∨ (-fh r x) = -1 := fun x => by
    rcases hval r x with h1 | h1 <;> simp [h1]
  have how_neg := odonnell_wimmer_shadow_influence hr0 hrn (fun x => -fh r x) hneg_val
  have hinf_neg : sliceTotalInfluence (fun x => -fh r x) = sliceTotalInfluence (fh r) :=
    sliceTotalInfluence_neg (fh r)
  set B : Finset (Slice n r) := Finset.univ.filter fun x => -fh r x = -1
  have hsub_low : lowerShadow B ⊆
      Finset.univ.filter fun x : Slice n (r - 1) => -fh (r - 1) x = -1 := by
    intro x hx
    obtain ⟨y, hyB, hxy⟩ := mem_lowerShadow.mp hx
    have hy_false : h y.1 = false := by
      have hhy := (Finset.mem_filter.mp hyB).2
      unfold fh sliceRestrict at hhy
      dsimp only at hhy
      cases hyb : h y.1
      · rfl
      · rw [hyb, signVal_true] at hhy
        norm_num at hhy
    have hx_false : h x.1 = false := by
      have := hh hxy.le
      rw [hy_false] at this
      exact le_antisymm this (Bool.false_le _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fh, sliceRestrict, hx_false]⟩
  have hcomp_dens : ∀ s (hs : s ≤ n),
      sliceDensity (Finset.univ.filter fun x : Slice n s => -fh s x = -1) = 1 - μ s := by
    intro s hs
    simp only [μ, sliceDensity_eq_card_div]
    have hdisj : Disjoint (Finset.univ.filter fun x : Slice n s => -fh s x = -1)
        (Finset.univ.filter fun x : Slice n s => fh s x = -1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      linarith
    have hunion : (Finset.univ.filter fun x : Slice n s => -fh s x = -1) ∪
        (Finset.univ.filter fun x : Slice n s => fh s x = -1) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hval s x with hx | hx
      · exact Or.inl (by linarith)
      · exact Or.inr hx
    have hcard : (Finset.univ.filter fun x : Slice n s => -fh s x = -1).card +
        (Finset.univ.filter fun x : Slice n s => fh s x = -1).card = n.choose s := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_slice]
    have hcast : ((Finset.univ.filter fun x : Slice n s => -fh s x = -1).card : ℝ) +
        ((Finset.univ.filter fun x : Slice n s => fh s x = -1).card : ℝ) = (n.choose s : ℝ) := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
    field_simp [ne_of_gt hpos]
    linarith
  have h2 : (1 / (n : ℝ)) * sliceTotalInfluence (fh r) ≤ μ r - μ (r - 1) := by
    have hle1 := how_neg.1.trans (how_neg.2.trans (min_le_right _ _))
    have hle2 := sliceDensity_mono hsub_low
    rw [hinf_neg] at hle1
    have hB_dens : sliceDensity B = 1 - μ r := hcomp_dens r (le_of_lt hrn)
    have hBm_dens := hcomp_dens (r - 1) (by omega)
    linarith
  exact ⟨h1, h2⟩

/-- **Proposition 3.3** (`prop:main`, `paper.tex:365-367`): for any `k`-monotone function
`f : {0, 1}ⁿ → {±1}`, `∑_{r=0}^{n-1} I[f|_r] ≤ k n`. -/
theorem sum_sliceTotalInfluence_le {n k : ℕ} {f : BitString n → ℝ} (hf : IsKMonotoneSign k f) :
    ∑ r ∈ Finset.range n, sliceTotalInfluence (sliceRestrict f r) ≤ (k : ℝ) * (n : ℝ) := by
  obtain ⟨m, hm, hEq⟩ := (isKMonotoneSign_iff k f).mp hf
  have hfun : ∀ r, sliceRestrict f r =
    fun x => ∏ i : Fin k, sliceRestrict (fun z => signVal (m i z)) r x :=
    fun r => funext fun x => hEq x.1
  calc ∑ r ∈ Finset.range n, sliceTotalInfluence (sliceRestrict f r)
      ≤ ∑ r ∈ Finset.range n, ∑ i : Fin k,
          sliceTotalInfluence (sliceRestrict (fun z => signVal (m i z)) r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [hfun r]
        exact sliceTotalInfluence_prod_le _
    _ = ∑ i : Fin k, ∑ r ∈ Finset.range n,
          sliceTotalInfluence (sliceRestrict (fun z => signVal (m i z)) r) := Finset.sum_comm
    _ ≤ ∑ _i : Fin k, (n : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases n with
        | zero => simp
        | succ n' =>
          let fh (s : ℕ) : Slice (n' + 1) s → ℝ := sliceRestrict (fun z => signVal (m i z)) s
          let μ (s : ℕ) : ℝ :=
            sliceDensity (Finset.univ.filter fun x : Slice (n' + 1) s => fh s x = -1)
          have hN_pos : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := by positivity
          have hstep : ∀ r ∈ Finset.range (n' + 1),
              (1 / ((n' + 1 : ℕ) : ℝ)) * sliceTotalInfluence (fh r) ≤ μ (r + 1) - μ r := by
            intro r hr
            have hrN : r < n' + 1 := Finset.mem_range.mp hr
            cases r with
            | zero =>
              rw [sliceTotalInfluence_eq_zero_of_zero, mul_zero, sub_nonneg]
              by_cases h0 : m i (fun _ => false) = true
              · have hall : ∀ s (x : Slice (n' + 1) s), fh s x = -1 := fun s x => by
                  have hle : (fun _ : Fin (n' + 1) => false) ≤ x.1 := fun _ => Bool.false_le _
                  have htrue := le_antisymm (Bool.le_true _) (h0 ▸ hm i hle)
                  simp [fh, sliceRestrict, htrue]
                have hμ1 : μ 1 = 1 := by
                  simp only [μ, sliceDensity_eq_card_div]
                  have hfilt : (Finset.univ.filter fun x : Slice (n' + 1) 1 => fh 1 x = -1) =
                    Finset.univ := by
                    ext x; simp [hall]
                  rw [hfilt, Finset.card_univ, card_slice]
                  exact div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))
                rw [hμ1]
                exact sliceDensity_le_one _
              · have hfalse : m i (fun _ => false) = false := Bool.eq_false_iff.mpr h0
                have hμ0 : μ 0 = 0 := by
                  simp only [μ, sliceDensity_eq_card_div]
                  have hemp : (Finset.univ.filter fun x : Slice (n' + 1) 0 => fh 0 x = -1) =
                    ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro x _
                    have hx0 : x.1 = fun _ => false := funext fun j => by
                      by_contra hne
                      have hj : x.1 j = true := by cases hx : x.1 j <;> simp_all
                      have : 1 ≤ weight x.1 := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
                      rw [x.2] at this; omega
                    simp [fh, sliceRestrict, hx0, hfalse]
                    norm_num
                  simp [hemp]
                rw [hμ0]
                exact sliceDensity_nonneg _
            | succ r' =>
              exact (monotone_slice_influence_step (Nat.succ_pos r') hrN (hm i)).1
          have hsum := Finset.sum_le_sum hstep
          rw [← Finset.mul_sum, Finset.sum_range_sub μ (n' + 1)] at hsum
          have hμN : μ (n' + 1) ≤ 1 := sliceDensity_le_one _
          have hμ0 : 0 ≤ μ 0 := sliceDensity_nonneg _
          have hdiv : (1 / ((n' + 1 : ℕ) : ℝ)) *
              ∑ r ∈ Finset.range (n' + 1), sliceTotalInfluence (fh r) ≤ 1 := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hN_pos)
          rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hN_pos), one_mul, mul_one] at hmul
          exact hmul
    _ = (k : ℝ) * (n : ℝ) := by simp

/-- Sharp two-sided telescoping inequality for any `M` consecutive terms bounded by adjacent
gaps: `∑_{j=0}^{M-1} min(a_j, a_{j+1}) ≤ (M / (M + 1)) ∑_{j=0}^M a_j`. -/
private theorem sum_min_adjacent_le {M : ℕ} (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range M, min (a j) (a (j + 1)) ≤
      ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (M + 1), a j := by
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range M,
      min (a j) (a (j + 1)) ≤
        (((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a j +
        (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a (j + 1) := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hsum1 : (((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) +
        (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) = 1 := by
      rw [← add_div, ← Nat.cast_add, show M - j + (j + 1) = M + 1 by omega, div_self (ne_of_gt hM1)]
    have h1 : (((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * min (a j) (a (j + 1)) ≤
        (((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a j :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h2 : (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * min (a j) (a (j + 1)) ≤
        (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a (j + 1) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    calc min (a j) (a (j + 1))
        = ((((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) +
            (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))) * min (a j) (a (j + 1)) := by
          rw [hsum1, one_mul]
      _ = (((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * min (a j) (a (j + 1)) +
          (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * min (a j) (a (j + 1)) := add_mul _ _ _
      _ ≤ _ := add_le_add h1 h2
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  -- Reindex the second sum by `k = j + 1`.
  have h1 : ∑ j ∈ Finset.range M, (((M - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a j =
      ∑ k ∈ Finset.range (M + 1), (((M - k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a k := by
    rw [Finset.sum_range_succ]
    simp
  have h2 : ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a (j + 1) =
      ∑ k ∈ Finset.range (M + 1), (((k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * a k := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hadd : (((M - k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) + ((k : ℝ) / ((M + 1 : ℕ) : ℝ)) =
      (M : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hkM]
  rw [← add_mul, hadd]

/-- Sharp consecutive-slice influence bound for a `k`-monotone function over `[L, L + M - 1]`
with `1 ≤ L` and `L + M ≤ n`: `∑_{j=0}^{M-1} I[f|_{L+j}] ≤ (M / (M + 1)) k n`. -/
private theorem sum_sliceTotalInfluence_Ico_le {n k L M : ℕ}
    (hL : 1 ≤ L) (hU : L + M ≤ n) {f : BitString n → ℝ} (hf : IsKMonotoneSign k f) :
    ∑ j ∈ Finset.range M, sliceTotalInfluence (sliceRestrict f (L + j)) ≤
      ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((k : ℝ) * (n : ℝ)) := by
  obtain ⟨m, hm, hEq⟩ := (isKMonotoneSign_iff k f).mp hf
  have hfun : ∀ r, sliceRestrict f r =
      fun x => ∏ i : Fin k, sliceRestrict (fun z => signVal (m i z)) r x :=
    fun r => funext fun x => hEq x.1
  calc ∑ j ∈ Finset.range M, sliceTotalInfluence (sliceRestrict f (L + j))
      ≤ ∑ j ∈ Finset.range M, ∑ i : Fin k,
          sliceTotalInfluence (sliceRestrict (fun z => signVal (m i z)) (L + j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hfun (L + j)]
        exact sliceTotalInfluence_prod_le _
    _ = ∑ i : Fin k, ∑ j ∈ Finset.range M,
          sliceTotalInfluence (sliceRestrict (fun z => signVal (m i z)) (L + j)) := Finset.sum_comm
    _ ≤ ∑ _i : Fin k, ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * (n : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let fh (s : ℕ) : Slice n s → ℝ := sliceRestrict (fun z => signVal (m i z)) s
        let μ (s : ℕ) : ℝ := sliceDensity (Finset.univ.filter fun x : Slice n s => fh s x = -1)
        let a (j : ℕ) : ℝ := if j ≤ M then μ (L + j) - μ (L + j - 1) else 0
        have ha_nonneg : ∀ j, 0 ≤ a j := fun j => by
          dsimp only [a]
          split_ifs with hjM
          · have hbound : L + j ≤ n := by omega
            have hlt : L + j - 1 < n := by omega
            cases hidx : L + j - 1 with
            | zero =>
              have h1 : L + j = 1 := by omega
              rw [h1, sub_nonneg]
              by_cases h0 : m i (fun _ => false) = true
              · have hall : ∀ x : Slice n 1, fh 1 x = -1 := fun x => by
                  have hle : (fun _ : Fin n => false) ≤ x.1 := fun _ => Bool.false_le _
                  have htrue := le_antisymm (Bool.le_true _) (h0 ▸ hm i hle)
                  simp [fh, sliceRestrict, htrue]
                have hμ1 : μ 1 = 1 := by
                  simp only [μ, sliceDensity_eq_card_div]
                  have hfilt : (Finset.univ.filter fun x : Slice n 1 => fh 1 x = -1) =
                    Finset.univ := by
                    ext x; simp [hall]
                  rw [hfilt, Finset.card_univ, card_slice]
                  exact div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))
                rw [hμ1]; exact sliceDensity_le_one _
              · have hfalse : m i (fun _ => false) = false := Bool.eq_false_iff.mpr h0
                have hμ0 : μ 0 = 0 := by
                  simp only [μ, sliceDensity_eq_card_div]
                  have hemp : (Finset.univ.filter fun x : Slice n 0 => fh 0 x = -1) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro x _
                    have hx0 : x.1 = fun _ => false := funext fun q => by
                      by_contra hne
                      have hq : x.1 q = true := by cases hx : x.1 q <;> simp_all
                      have : 1 ≤ weight x.1 := Finset.card_pos.mpr ⟨q, by simp [hq]⟩
                      rw [x.2] at this; omega
                    simp [fh, sliceRestrict, hx0, hfalse]
                    norm_num
                  simp [hemp]
                rw [hμ0]; exact sliceDensity_nonneg _
            | succ r' =>
              have hr0 : 0 < r' + 1 := Nat.succ_pos r'
              have hrn : r' + 1 < n := hidx ▸ hlt
              have hstep := (monotone_slice_influence_step hr0 hrn (hm i)).1
              have hnonneg : 0 ≤ (1 / (n : ℝ)) * sliceTotalInfluence (fh (r' + 1)) :=
                mul_nonneg (by positivity) (sliceTotalInfluence_nonneg _)
              have hEq1 : L + j = r' + 1 + 1 := by omega
              rw [hEq1]
              linarith
          · exact le_rfl
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hterm : ∀ j ∈ Finset.range M,
            (1 / (n : ℝ)) * sliceTotalInfluence (fh (L + j)) ≤ min (a j) (a (j + 1)) := by
          intro j hj
          have hjM : j < M := Finset.mem_range.mp hj
          have hstep := monotone_slice_influence_step (by omega : 0 < L + j) (by omega : L +
            j < n) (hm i)
          have ha_j : a j = μ (L + j) - μ (L + j - 1) := by simp [a, le_of_lt hjM]
          have ha_j1 : a (j + 1) = μ (L + j + 1) - μ (L + j) := by
            have hj1 : j + 1 ≤ M := hjM
            simp only [a, hj1, ↓reduceIte, show L + (j + 1) =
              L + j + 1 by omega, Nat.add_sub_cancel]
          rw [ha_j, ha_j1]
          exact le_min hstep.2 hstep.1
        have hsum_a : ∑ j ∈ Finset.range (M + 1), a j ≤ 1 := by
          have htele : ∑ j ∈ Finset.range (M + 1), a j = μ (L + M) - μ (L - 1) := by
            have hcongr : ∑ j ∈ Finset.range (M + 1), a j =
                ∑ j ∈ Finset.range (M + 1), (μ (L - 1 + (j + 1)) - μ (L - 1 + j)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have h1 : L + j = L - 1 + (j + 1) := by omega
              have h2 : L + j - 1 = L - 1 + j := by omega
              simp only [a, hjM, ↓reduceIte]
              rw [h2, h1]
            rw [hcongr, Finset.sum_range_sub (fun j => μ (L - 1 + j)) (M + 1)]
            simp only [add_zero, show L - 1 + (M + 1) = L + M by omega]
          rw [htele]
          have h1 := sliceDensity_le_one (Finset.univ.filter fun x : Slice n (L + M) => fh (L +
            M) x = -1)
          have h2 := sliceDensity_nonneg (Finset.univ.filter fun x : Slice n (L - 1) => fh (L -
            1) x = -1)
          dsimp only [μ] at *
          linarith
        have hbound := (Finset.sum_le_sum hterm).trans ((sum_min_adjacent_le a).trans
          (mul_le_mul_of_nonneg_left hsum_a (by positivity)))
        rw [← Finset.mul_sum, mul_one] at hbound
        have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hn_pos)
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hn_pos), one_mul, mul_comm] at hmul
        exact hmul
    _ = ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((k : ℝ) * (n : ℝ)) := by simp; ring

/-- **Lemma 3.2** (`lm:main`, `paper.tex:359-362`): for any `k`-monotone function
`f : {0, 1}ⁿ → {±1}`, any real `1 < t ≤ n`, any `d ≥ 0`, and any `ε > 0` with
`d * ε ≥ 2 k n / t`, `f` is `(t, ⌊d⌋₊, ε)`-concentrated. -/
theorem kMonotone_isConcentrated {n k : ℕ} {t d ε : ℝ} {f : BitString n → ℝ}
    (hf : IsKMonotoneSign k f) (ht1 : 1 < t) (htn : t ≤ (n : ℝ))
    (hd : 0 ≤ d) (hε : 0 < ε) (hde : 2 * (k : ℝ) * (n : ℝ) / t ≤ d * ε) :
    IsConcentrated t ⌊d⌋₊ ε f := by
  have hn_pos : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_lt_of_le ht1 htn
    exact_mod_cast le_of_lt this
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have ht_pos : 0 < t := by linarith
  have hf_val : ∀ x, f x = 1 ∨ f x = -1 := by
    obtain ⟨m, _, hEq⟩ := (isKMonotoneSign_iff k f).mp hf
    intro x
    rw [hEq x]
    have hprod : ∀ S : Finset (Fin k),
        (∏ i ∈ S, signVal (m i x)) = 1 ∨ (∏ i ∈ S, signVal (m i x)) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => left; simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha]
        cases hma : m a x <;> rcases ih with hS | hS <;> simp [signVal_false, signVal_true, hS]
    exact hprod Finset.univ
  -- Define the integer slice window `[L, U]` inside `[n/2 - t/2, n/2 + t/2]`.
  let L : ℕ := ⌈(n : ℝ) / 2 - t / 2⌉₊
  let U : ℕ := ⌊(n : ℝ) / 2 + t / 2⌋₊
  have hL_ge : (n : ℝ) / 2 - t / 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) < (n : ℝ) / 2 - t / 2 + 1 := by
    have hnn : 0 ≤ (n : ℝ) / 2 - t / 2 := by linarith
    exact Nat.ceil_lt_add_one hnn
  have hU_le : (U : ℝ) ≤ (n : ℝ) / 2 + t / 2 := Nat.floor_le (by linarith)
  have hU_gt : (n : ℝ) / 2 + t / 2 - 1 < (U : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) / 2 + t / 2)
    linarith
  have hU_le_n : U ≤ n := by
    have : (U : ℝ) ≤ (n : ℝ) := hU_le.trans (by linarith)
    exact_mod_cast this
  have hLU : L ≤ U := by
    have : (L : ℝ) < (U : ℝ) + 1 := by linarith
    have : L < U + 1 := by exact_mod_cast this
    omega
  -- If `L = 0` or `U = n`, then `r = 0` or `r = n` lies in the window and has `W^{> d} = 0 < ε`.
  by_cases hbdry : L = 0 ∨ U = n
  · rcases hbdry with hL0 | hUn
    · refine ⟨0, Nat.zero_le n, hL0 ▸ hL_ge, by linarith, ?_⟩
      rw [sliceWeightGt_eq_sum]
      have hemp : ((Finset.range (min 0 (n - 0) + 1)).filter fun d' => ⌊d⌋₊ < d') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d' hd'
        simp only [min_eq_left (Nat.zero_le _), zero_add, Finset.mem_range, Nat.lt_one_iff] at hd'
        omega
      rw [hemp, Finset.sum_empty]
      exact hε
    · refine ⟨n, le_rfl, by linarith, hUn ▸ hU_le, ?_⟩
      rw [sliceWeightGt_eq_sum]
      have hemp : ((Finset.range (min n (n - n) + 1)).filter fun d' => ⌊d⌋₊ < d') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d' hd'
        simp only [Nat.sub_self, min_eq_right (Nat.zero_le _), zero_add, Finset.mem_range,
          Nat.lt_one_iff] at hd'
        omega
      rw [hemp, Finset.sum_empty]
      exact hε
  · push Not at hbdry
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hbdry.1
    have hUn : U < n := lt_of_le_of_ne hU_le_n hbdry.2
    set M := U - L + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hLM : L + M ≤ n := by omega
    have hM1_gt_t : t < ((M + 1 : ℕ) : ℝ) := by
      have hM_cast : (M : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
        rw [show M = U - L + 1 from rfl, Nat.cast_add, Nat.cast_sub hLU, Nat.cast_one]
      push_cast
      linarith
    -- By averaging over the `M` consecutive slices `L, …, U`, some slice `r` has `I[f|_r] ≤ k n /
    -- (M + 1)`.
    have hsum_le := sum_sliceTotalInfluence_Ico_le hL1 hLM hf
    have hex_min : ∃ j ∈ Finset.range M,
        sliceTotalInfluence (sliceRestrict f (L + j)) ≤
          ((k : ℝ) * (n : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : (M : ℝ) * (((k : ℝ) * (n : ℝ)) / ((M + 1 : ℕ) : ℝ)) <
          ∑ j ∈ Finset.range M, sliceTotalInfluence (sliceRestrict f (L + j)) := by
        calc (M : ℝ) * (((k : ℝ) * (n : ℝ)) / ((M + 1 : ℕ) : ℝ))
            = ∑ _j ∈ Finset.range M, (((k : ℝ) * (n : ℝ)) / ((M + 1 : ℕ) : ℝ)) := by simp
          _ < ∑ j ∈ Finset.range M, sliceTotalInfluence (sliceRestrict f (L + j)) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (ne_of_gt hM_pos)) hall
      have heq : (M : ℝ) * (((k : ℝ) * (n : ℝ)) / ((M + 1 : ℕ) : ℝ)) =
          ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((k : ℝ) * (n : ℝ)) := by ring
      linarith
    obtain ⟨j, hjM, hj_le⟩ := hex_min
    set r := L + j
    have hr_le : r ≤ n := by have := Finset.mem_range.mp hjM; omega
    have hr_ge_L : (n : ℝ) / 2 - t / 2 ≤ (r : ℝ) := by
      have : (L : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_add_right L j
      linarith
    have hr_le_U : (r : ℝ) ≤ (n : ℝ) / 2 + t / 2 := by
      have h1 : r ≤ U := by have := Finset.mem_range.mp hjM; omega
      have h2 : (r : ℝ) ≤ (U : ℝ) := by exact_mod_cast h1
      linarith
    refine ⟨r, hr_le, hr_ge_L, hr_le_U, ?_⟩
    by_contra hnot
    push Not at hnot
    -- Apply Filmus's influence formula on slice `r`.
    have hinf_eq := filmus_slice_influence_formula hr_le (sliceRestrict f r)
      (fun x => hf_val x.1)
    have hinf_lb : (d / 2) * sliceWeightGt (sliceRestrict f r) ⌊d⌋₊ <
        sliceTotalInfluence (sliceRestrict f r) := by
      rw [hinf_eq]
      have hsub : ((Finset.range (min r (n - r) + 1)).filter fun d' => ⌊d⌋₊ < d') ⊆
          Finset.range (min r (n - r) + 1) := Finset.filter_subset _ _
      have hge1 :
          ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => ⌊d⌋₊ < d'),
            ((d' : ℝ) * ((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ)) *
              sliceLevelWeight (sliceRestrict f r) d' ≤
          ∑ d' ∈ Finset.range (min r (n - r) + 1),
            ((d' : ℝ) * ((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ)) *
              sliceLevelWeight (sliceRestrict f r) d' := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d' hd' _ => ?_
        have hd'_le : d' ≤ min r (n - r) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
        have hd'_n : (d' : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (hd'_le.trans (min_le_left _ _)).trans hr_le
        refine mul_nonneg
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (le_of_lt hn_r))
          (sliceLevelWeight_nonneg _ _)
      have hne_empty : ((Finset.range (min r (n - r) +
        1)).filter (fun d' => ⌊d⌋₊ < d')).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [sliceWeightGt_eq_sum, hemp, Finset.sum_empty] at hnot
        linarith
      -- Every term in the filtered sum has coefficient strictly larger than `d / 2`,
      -- and at least one term has strictly positive weight (since their sum is `≥ ε > 0`).
      have hex_pos : ∃ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => ⌊d⌋₊ < d'),
          0 < sliceLevelWeight (sliceRestrict f r) d' := by
        by_contra hall0
        push Not at hall0
        have hzero : sliceWeightGt (sliceRestrict f r) ⌊d⌋₊ ≤ 0 := by
          rw [sliceWeightGt_eq_sum]
          exact Finset.sum_nonpos fun d' hd' => hall0 d' hd'
        linarith
      have hcoeff_gt : ∀ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => ⌊d⌋₊ < d'),
          d / 2 < (d' : ℝ) * ((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ) := by
        intro d' hd'
        have hd'1 : d' ≤ min r (n - r) :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd').1)
        have hd'2 : ⌊d⌋₊ < d' := (Finset.mem_filter.mp hd').2
        have hd'_gt_d : d < (d' : ℝ) := (Nat.floor_lt hd).mp hd'2
        have h2d'_le : 2 * d' ≤ n := by omega
        have h2d'_r : 2 * (d' : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2d'_le
        have hfrac : (1 : ℝ) / 2 < ((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ) := by
          rw [div_lt_div_iff₀ (by norm_num) hn_r]
          linarith
        have hd'_pos : (0 : ℝ) < (d' : ℝ) := by linarith
        calc d / 2 = d * (1 / 2) := by ring
          _ < (d' : ℝ) * (((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ)) := by nlinarith
          _ = (d' : ℝ) * ((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ) := by ring
      have hlt_sum :
          ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => ⌊d⌋₊ < d'),
            (d / 2) * sliceLevelWeight (sliceRestrict f r) d' <
          ∑ d' ∈ (Finset.range (min r (n - r) + 1)).filter (fun d' => ⌊d⌋₊ < d'),
            ((d' : ℝ) * ((n + 1 : ℝ) - (d' : ℝ)) / (n : ℝ)) *
              sliceLevelWeight (sliceRestrict f r) d' := by
        obtain ⟨d₀, hd₀, hpos₀⟩ := hex_pos
        exact Finset.sum_lt_sum
          (fun d' hd' => mul_le_mul_of_nonneg_right (le_of_lt (hcoeff_gt d' hd'))
            (sliceLevelWeight_nonneg _ _))
          ⟨d₀, hd₀, mul_lt_mul_of_pos_right (hcoeff_gt d₀ hd₀) hpos₀⟩
      rw [← Finset.mul_sum, ← sliceWeightGt_eq_sum] at hlt_sum
      exact lt_of_lt_of_le hlt_sum hge1
    have hkn_le : ((k : ℝ) * (n : ℝ)) / ((M + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) / t := by
      exact div_le_div_of_nonneg_left (by positivity) ht_pos (le_of_lt hM1_gt_t)
    have hde_half : (k : ℝ) * (n : ℝ) / t ≤ (d / 2) * ε := by
      have h1 : 2 * ((k : ℝ) * (n : ℝ) / t) = 2 * (k : ℝ) * (n : ℝ) / t := by ring
      have h2 : 2 * ((d / 2) * ε) = d * ε := by ring
      linarith
    have hde_w : (d / 2) * ε ≤ (d / 2) * sliceWeightGt (sliceRestrict f r) ⌊d⌋₊ :=
      mul_le_mul_of_nonneg_left hnot (by linarith)
    linarith

end Papers.arxiv_2203_12246
