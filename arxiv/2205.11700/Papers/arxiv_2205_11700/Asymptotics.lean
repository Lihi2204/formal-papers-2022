module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Young, "Modeling Asymptotic
   Complexity Using ACL2", arXiv:2205.11700, https://arxiv.org/abs/2205.11700, DOI:
   https://doi.org/10.4204/EPTCS.359.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Size
public import Papers.arxiv_2205_11700.Language

/-!
# Big-O Definitions, Integer Binary Logarithms, and Logarithmic Complexity Predicates

This module formalizes the positive-integer big-O definition and polynomial example from
Section 1, together with the integer binary logarithm (`acl2Log2` / `ilog2`) and first-order
logarithmic complexity predicates (`FunctionLogarithmic1`, `FunctionLogarithmic2`) from
Section 4.2 of William D. Young, *Modeling Asymptotic Complexity Using ACL2*
(`arXiv:2205.11700`).

## Main definitions

- **Big-O**: `Papers.arxiv_2205_11700.IsBigOPosInt`.
- **Integer binary logarithm**:
  `Papers.arxiv_2205_11700.acl2Log2`, `Papers.arxiv_2205_11700.ilog2`.
- **Logarithmic program complexity**:
  `Papers.arxiv_2205_11700.FunctionLogarithmic1`,
  `Papers.arxiv_2205_11700.FunctionLogarithmic2`.

## Main results

- `Papers.arxiv_2205_11700.IsBigOPosInt.isBigO`,
  `Papers.arxiv_2205_11700.isBigOPosInt_of_isBigO`: equivalence with Mathlib's
  `Asymptotics.IsBigO`.
- `Papers.arxiv_2205_11700.poly_example_isBigOPosInt`,
  `Papers.arxiv_2205_11700.poly_example_isBigO`: `3 n^3 + 7 n^2 - 5 = O(n^3)` (`c = 4, n₀ = 7`).
- `Papers.arxiv_2205_11700.acl2Log2_eq_size`,
  `Papers.arxiv_2205_11700.acl2Log2_eq_ilog2_add_one`,
  `Papers.arxiv_2205_11700.acl2Log2_isBigO_logb`,
  `Papers.arxiv_2205_11700.logb_isBigO_acl2Log2`: exact identities and asymptotic equivalence
  with `Nat.size`, `Nat.log 2`, and `Real.logb 2`.
- `Papers.arxiv_2205_11700.halving_calls_bound`,
  `Papers.arxiv_2205_11700.halving_succ_calls_bound`,
  `Papers.arxiv_2205_11700.costIsBigO_logb_of_le_add_mul_acl2Log2`: halving recurrence bounds
  and `Cslib.CostIsBigO` bridge.

## Source correspondence

- `modeling-asymptotic-complexity-in-acl2.tex`,
  Section 1 (lines 77–91, Footnote 2 lines 126–131): `IsBigOPosInt`, `poly_example_bound`,
  `poly_example_isBigOPosInt`, and `acl2Log2_eq_ilog2_add_one`.
- Section 4.2 (lines 802–856, ): `acl2Log2`, `ilog2`, `FunctionLogarithmic1`,
  and `FunctionLogarithmic2`.
-/

public section

open Filter

namespace Papers.arxiv_2205_11700

/-- Positive-integer witness formulation of big-O from Section 1 (lines 77–80):
`f(n) = O(g(n))` iff there exist positive integers `c > 0` and `n₀ > 0` such that
`f n ≤ c * g n` for all `n ≥ n₀`. -/
def IsBigOPosInt (f g : ℕ → ℝ) : Prop :=
  ∃ c n₀ : ℕ, 0 < c ∧ 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → f n ≤ (c : ℝ) * g n

theorem isBigOPosInt_iff (f g : ℕ → ℝ) :
    IsBigOPosInt f g ↔
      ∃ c n₀ : ℕ, 0 < c ∧ 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → f n ≤ (c : ℝ) * g n := by
  rfl

/-- `IsBigOPosInt` implies Mathlib's `Asymptotics.IsBigO` along `Filter.atTop` whenever `f` and
`g` are eventually non-negative. -/
theorem IsBigOPosInt.isBigO {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n)
    (h : IsBigOPosInt f g) :
    f =O[atTop] g := by
  obtain ⟨c, n₀, _, _, hle⟩ := h
  refine Asymptotics.IsBigO.of_bound (c : ℝ) ?_
  filter_upwards [hf, hg, eventually_ge_atTop n₀] with n hfn hgn hn
  rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]
  exact hle n hn

/-- Conversely, Mathlib's `f =O[atTop] g` implies `IsBigOPosInt f g` whenever `g` is eventually
non-negative. -/
theorem isBigOPosInt_of_isBigO {f g : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, 0 ≤ g n) (h : f =O[atTop] g) :
    IsBigOPosInt f g := by
  obtain ⟨C, hC⟩ := h.bound
  rw [eventually_atTop] at hg hC
  obtain ⟨n₁, hn₁⟩ := hg
  obtain ⟨n₂, hn₂⟩ := hC
  let c : ℕ := max ⌈C⌉₊ 1
  let n₀ : ℕ := max (max n₁ n₂) 1
  refine ⟨c, n₀, by omega, by omega, fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hgn : 0 ≤ g n := hn₁ n hn1
  have hbound : ‖f n‖ ≤ C * ‖g n‖ := hn₂ n hn2
  rw [Real.norm_of_nonneg hgn] at hbound
  have hc : C ≤ (c : ℝ) :=
    (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_left _ _))
  calc
    f n ≤ ‖f n‖ := le_abs_self (f n)
    _ ≤ C * g n := hbound
    _ ≤ (c : ℝ) * g n := mul_le_mul_of_nonneg_right hc hgn

/-- Natural-number big-O bounds lift to `IsBigOPosInt`. -/
theorem isBigOPosInt_of_nat_bound {f g : ℕ → ℕ}
    (h : ∃ c n₀ : ℕ, 0 < c ∧ 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → f n ≤ c * g n) :
    IsBigOPosInt (fun n ↦ (f n : ℝ)) (fun n ↦ (g n : ℝ)) := by
  obtain ⟨c, n₀, hc, hn₀, hle⟩ := h
  refine ⟨c, n₀, hc, hn₀, fun n hn ↦ ?_⟩
  dsimp only
  exact_mod_cast hle n hn

/-- Inequality for the Section 1 polynomial example (lines 89–91):
`3 n^3 + 7 n^2 - 5 ≤ 4 n^3` for all `n ≥ 7`. -/
theorem poly_example_bound (n : ℕ) (hn : 7 ≤ n) :
    3 * (n : ℝ) ^ 3 + 7 * (n : ℝ) ^ 2 - 5 ≤ 4 * (n : ℝ) ^ 3 := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg (n : ℝ)]

/-- Section 1 polynomial example (lines 89–91): `3 n^3 + 7 n^2 - 5 = O(n^3)` with explicit
witnesses `c = 4` and `n₀ = 7`. -/
theorem poly_example_isBigOPosInt :
    IsBigOPosInt (fun n ↦ 3 * (n : ℝ) ^ 3 + 7 * (n : ℝ) ^ 2 - 5) (fun n ↦ (n : ℝ) ^ 3) := by
  exact ⟨4, 7, by decide, by decide, poly_example_bound⟩

/-- Mathlib `Asymptotics.IsBigO` formulation of the Section 1 polynomial example. -/
theorem poly_example_isBigO :
    (fun n : ℕ ↦ 3 * (n : ℝ) ^ 3 + 7 * (n : ℝ) ^ 2 - 5) =O[atTop] fun n ↦ (n : ℝ) ^ 3 := by
  refine poly_example_isBigOPosInt.isBigO ?_ (Eventually.of_forall fun n ↦ by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg (n : ℝ)]

/-- Integer approximation `log2` from Section 4.2 (lines 802–805): counts how many times `n`
can be halved by integer division before reaching `0`. -/
def acl2Log2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + acl2Log2 ((n + 1) / 2)

/-- Standard base-2 floor logarithm `ilog2` stopping at `n ≤ 1`, discussed in Footnotes 2 and 5
(lines 126–131 and 808–813). -/
def ilog2 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + ilog2 ((n + 2) / 2)

@[simp]
theorem acl2Log2_zero : acl2Log2 0 = 0 := by rw [acl2Log2]

@[simp]
theorem acl2Log2_one : acl2Log2 1 = 1 := by simp [acl2Log2]

theorem acl2Log2_of_pos {n : ℕ} (hn : 0 < n) : acl2Log2 n = 1 + acl2Log2 (n / 2) := by
  cases n with
  | zero => omega
  | succ k => rw [acl2Log2]

@[simp]
theorem ilog2_zero : ilog2 0 = 0 := by rw [ilog2]

@[simp]
theorem ilog2_one : ilog2 1 = 0 := by rw [ilog2]

theorem ilog2_of_two_le {n : ℕ} (hn : 2 ≤ n) : ilog2 n = 1 + ilog2 (n / 2) := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 => rw [ilog2]

/-- `acl2Log2 n` equals Mathlib's binary bit-length `Nat.size n`. -/
theorem acl2Log2_eq_size (n : ℕ) : acl2Log2 n = n.size := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [acl2Log2_of_pos (Nat.succ_pos k), ih _ hdiv, Nat.add_comm]
      have hle : (k + 1).size ≤ ((k + 1) / 2).size + 1 := by
        rw [Nat.size_le]
        have h1 : (k + 1) / 2 < 2 ^ ((k + 1) / 2).size := Nat.lt_size_self _
        omega
      have hge : ((k + 1) / 2).size + 1 ≤ (k + 1).size := by
        by_cases h0 : (k + 1) / 2 = 0
        · rw [h0, Nat.size_zero, Nat.zero_add]
          exact Nat.size_pos.mpr (Nat.succ_pos k)
        · have hpos : 0 < ((k + 1) / 2).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h0)
          have h2 : 2 ^ (((k + 1) / 2).size - 1) ≤ (k + 1) / 2 :=
            Nat.lt_size.mp (Nat.pred_lt hpos.ne')
          have h3 : 2 ^ ((k + 1) / 2).size ≤ k + 1 := by
            calc
              2 ^ ((k + 1) / 2).size = 2 * 2 ^ (((k + 1) / 2).size - 1) := by
                rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
              _ ≤ 2 * ((k + 1) / 2) := Nat.mul_le_mul_left 2 h2
              _ ≤ k + 1 := Nat.mul_div_le (k + 1) 2
          exact Nat.lt_size.mpr h3
      omega

/-- `acl2Log2 n = Nat.log 2 n + 1` for every positive `n`. -/
theorem acl2Log2_eq_log_add_one {n : ℕ} (hn : 0 < n) : acl2Log2 n = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hlt | hge
    · obtain rfl : n = 1 := by omega
      simp
    · have hdiv_pos : 0 < n / 2 := Nat.div_pos hge (by decide)
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hn (by decide)
      rw [acl2Log2_of_pos hn, ih (n / 2) hdiv_lt hdiv_pos, Nat.log_of_one_lt_of_le (by decide) hge]
      omega

/-- `ilog2 n` agrees identically with `Nat.log 2 n`. -/
theorem ilog2_eq_log (n : ℕ) : ilog2 n = Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hge : 2 ≤ k + 2 := by omega
      have hdiv_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      rw [ilog2_of_two_le hge, ih ((k + 2) / 2) hdiv_lt, Nat.log_of_one_lt_of_le (by decide) hge]
      omega

/-- Footnotes 2 and 5 (lines 126–131, 808–813): `acl2Log2` is off by 1 from `ilog2` for `n > 0`. -/
theorem acl2Log2_eq_ilog2_add_one {n : ℕ} (hn : 0 < n) : acl2Log2 n = ilog2 n + 1 := by
  rw [acl2Log2_eq_log_add_one hn, ilog2_eq_log]

theorem acl2Log2_pos {n : ℕ} (hn : 0 < n) : 0 < acl2Log2 n := by
  rw [acl2Log2_eq_size]
  exact Nat.size_pos.mpr hn

theorem acl2Log2_mono : Monotone acl2Log2 := by
  intro a b hab
  simp only [acl2Log2_eq_size]
  exact Nat.size_le_size hab

theorem two_pow_pred_acl2Log2_le {n : ℕ} (hn : 0 < n) : 2 ^ (acl2Log2 n - 1) ≤ n := by
  rw [acl2Log2_eq_size]
  exact Nat.lt_size.mp (Nat.pred_lt (Nat.ne_zero_iff_zero_lt.mpr (Nat.size_pos.mpr hn)))

theorem lt_two_pow_acl2Log2 (n : ℕ) : n < 2 ^ acl2Log2 n := by
  rw [acl2Log2_eq_size]
  exact Nat.lt_size_self n

/-- For `n ≥ 2`, `acl2Log2 n ≤ 2 * Real.logb 2 n`. -/
theorem acl2Log2_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (acl2Log2 n : ℝ) ≤ 2 * Real.logb 2 n := by
  have hpos : 0 < n := by omega
  rw [acl2Log2_eq_log_add_one hpos]
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hpos)]
    simpa [Real.rpow_natCast] using hpow
  have h1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hpos)]
    norm_num
    exact_mod_cast hn
  push_cast
  linarith

/-- Equivalence between `acl2Log2` and `Real.logb 2` in big-O notation. -/
theorem acl2Log2_isBigO_logb :
    (fun n : ℕ ↦ (acl2Log2 n : ℝ)) =O[atTop] fun n ↦ Real.logb 2 n := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
  exact acl2Log2_le_two_mul_logb hn

/-- Converse bound: `Real.logb 2 n = O(acl2Log2 n)`. -/
theorem logb_isBigO_acl2Log2 :
    (fun n : ℕ ↦ Real.logb 2 n) =O[atTop] fun n ↦ (acl2Log2 n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < n := by omega
  have hlog_nonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hlt : (n : ℝ) < (2 : ℝ) ^ acl2Log2 n := by
    exact_mod_cast lt_two_pow_acl2Log2 n
  have hbound : Real.logb 2 n ≤ (acl2Log2 n : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos)]
    simpa [Real.rpow_natCast] using hlt.le
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact hbound

/-- First-order logarithmic bound predicate `(function-logarithmic1 program log-of c n0 vars count)`
from Section 4.2 (, lines 836–849). -/
def FunctionLogarithmic1
    (program : Stmt) (logOf : Value) (c n₀ : ℕ) (vars : Env) (count : ℕ) : Prop :=
  ∀ n : ℕ, n = logOf.len → n₀ ≤ n →
    (run program .ok vars 0 count).steps ≤ c * acl2Log2 n

/-- Existentially quantified logarithmic complexity predicate
`(function-logarithmic2 program log-of vars count)` from Section 4.2 (,
lines 851–855). -/
def FunctionLogarithmic2
    (program : Stmt) (logOf : Value) (vars : Env) (count : ℕ) : Prop :=
  ∃ c n₀ : ℕ, 0 < c ∧ 0 < n₀ ∧ FunctionLogarithmic1 program logOf c n₀ vars count

theorem functionLogarithmic1_iff
    (program : Stmt) (logOf : Value) (c n₀ : ℕ) (vars : Env) (count : ℕ) :
    FunctionLogarithmic1 program logOf c n₀ vars count ↔
      ∀ n : ℕ, n = logOf.len → n₀ ≤ n →
        (run program .ok vars 0 count).steps ≤ c * acl2Log2 n := by
  rfl

theorem functionLogarithmic2_iff
    (program : Stmt) (logOf : Value) (vars : Env) (count : ℕ) :
    FunctionLogarithmic2 program logOf vars count ↔
      ∃ c n₀ : ℕ, 0 < c ∧ 0 < n₀ ∧ FunctionLogarithmic1 program logOf c n₀ vars count := by
  rfl

/-- General halving recurrence bound for non-returning calls (`calls ≤ acl2Log2 w`):
if `calls 0 = 0` and each step shrinks width `w > 0` to `w' ≤ w / 2`, then
`calls w ≤ acl2Log2 w`. -/
theorem halving_calls_bound {f : ℕ → ℕ}
    (hf₀ : f 0 = 0)
    (hf_step : ∀ w : ℕ, 0 < w → ∃ w' ≤ w / 2, f w ≤ 1 + f w') :
    ∀ w : ℕ, f w ≤ acl2Log2 w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    cases w with
    | zero => simp [hf₀]
    | succ k =>
      obtain ⟨w', hw', hstep⟩ := hf_step (k + 1) (Nat.succ_pos k)
      have hw'_lt : w' < k + 1 := lt_of_le_of_lt hw' (Nat.div_lt_self (Nat.succ_pos k) (by decide))
      have ihw' : f w' ≤ acl2Log2 w' := ih w' hw'_lt
      have hmono : acl2Log2 w' ≤ acl2Log2 ((k + 1) / 2) := acl2Log2_mono hw'
      rw [acl2Log2_of_pos (Nat.succ_pos k), Nat.succ_eq_add_one]
      omega

/-- General halving recurrence bound for returning iterations (`calls + 1 ≤ acl2Log2 w` when
`w > 0`): stopping early contributes `0` while continuing shrinks width `w` to `w' ≤ w / 2`. -/
theorem halving_succ_calls_bound {f : ℕ → ℕ}
    (hf_step : ∀ w : ℕ, 0 < w → f w = 0 ∨ ∃ w' : ℕ, 0 < w' ∧ w' ≤ w / 2 ∧ f w ≤ 1 + f w') :
    ∀ w : ℕ, 0 < w → f w + 1 ≤ acl2Log2 w := by
  intro w hw
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases hf_step w hw with hzero | ⟨w', hw'_pos, hw'_le, hstep⟩
    · rw [hzero, zero_add]
      exact acl2Log2_pos hw
    · have hw'_lt : w' < w := lt_of_le_of_lt hw'_le (Nat.div_lt_self hw (by decide))
      have ihw' : f w' + 1 ≤ acl2Log2 w' := ih w' hw'_lt hw'_pos
      have hmono : acl2Log2 w' ≤ acl2Log2 (w / 2) := acl2Log2_mono hw'_le
      rw [acl2Log2_of_pos hw]
      omega

/-- Any cost function bounded by `a + b * acl2Log2 (size x)` satisfies `Cslib.CostIsBigO` with
respect to `Real.logb 2` along `Filter.atTop`. -/
theorem costIsBigO_logb_of_le_add_mul_acl2Log2 {α : Type*} {size : α → ℕ} {cost : α → ℕ}
    (a b : ℕ) (h : ∀ x, cost x ≤ a + b * acl2Log2 (size x)) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ Real.logb 2 n) size cost := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦ a + b * acl2Log2 n) ?_ ?_ h
  · intro m n hmn
    exact Nat.add_le_add_left (Nat.mul_le_mul_left b (acl2Log2_mono hmn)) a
  · have h1 : (fun n : ℕ ↦ ((a + b * acl2Log2 n : ℕ) : ℝ)) =O[atTop]
        fun n ↦ (acl2Log2 n : ℝ) := by
      refine Asymptotics.IsBigO.of_bound ((a + b : ℕ) : ℝ) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog : 1 ≤ acl2Log2 n := acl2Log2_pos hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hnat : a + b * acl2Log2 n ≤ (a + b) * acl2Log2 n := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a hlog) _
      exact_mod_cast hnat
    exact h1.trans acl2Log2_isBigO_logb

end Papers.arxiv_2205_11700
