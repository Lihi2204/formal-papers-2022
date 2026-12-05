module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Maffei, A. W. Roscoe, "Delay Encryption
   by Cubing", arXiv:2205.05594, https://arxiv.org/abs/2205.05594. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2205_05594.SafePrime
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Algorithms and Post-Quantum Analysis (Sections 4.1–4.3 & 5)

This module formalizes the mathematical algorithms and identities in Sections 4.1–4.3 and
Section 5 of Ivo Maffei and A. W. Roscoe, *Delay Encryption by Cubing*
(`arXiv:2205.05594`, `main.tex`).

## Main definitions

* `Papers.arxiv_2205_05594.windowDigit`, `slidingWindowExp`: sliding-window exponentiation
  (`Figure 8`, `main.tex:519-538`).
* `Papers.arxiv_2205_05594.barrettReduce`: single-subtraction Barrett modular reduction
  (`Figure 9`, `main.tex:620-652`).
* `Papers.arxiv_2205_05594.montgomeryRedc`: Montgomery reduction `REDC` (`Figure 10`,
  `main.tex:633-662`).
* `Papers.arxiv_2205_05594.delayedReductionCost`: delayed vs. interleaved modular reduction
  cost (`main.tex:675-683`).
* `Papers.arxiv_2205_05594.dlogBitsizeProb`: bitsize distribution of a uniform discrete
  logarithm in `{1, ..., p - 1}` (`main.tex:928-935`).

## Main results

* `Papers.arxiv_2205_05594.slidingWindowExp_eq_pow`: correctness of sliding-window
  exponentiation (`main.tex:520-538`).
* `Papers.arxiv_2205_05594.barrettReduce_eq_mod`: exact correctness and single-subtraction
  bound `0 ≤ r < 2 * b` for Barrett's algorithm (`main.tex:620-652`), plus
  `barrett_strict_gt_counterexample` noting `r ≥ b` vs. `r > b` at `main.tex:625`.
* `Papers.arxiv_2205_05594.montgomeryRedc_spec`: correctness of Montgomery `REDC` and
  Montgomery-form squaring (`main.tex:655-660`).
* `Papers.arxiv_2205_05594.delayedReductionCost_min_at_one`: optimality of `m = 1` for linear
  multiplication cost (`main.tex:679-683`).
* `Papers.arxiv_2205_05594.toomCook_eval_eq_mul`: correctness of Toom-`k` polynomial
  evaluation/interpolation multiplication (`Figure 11`, `main.tex:696-710`).
* `Papers.arxiv_2205_05594.dlog_oracle_recovers_plaintext`,
  `dlog_expected_bitsize_eq`, `dlog_saving_prob_eq`, `binary_tree_pow_eq`: post-quantum discrete
  logarithm oracle attack and exact bitsize expectation (`main.tex:925-937`).
-/

public section

namespace Papers.arxiv_2205_05594

open Polynomial

/-! ### Section 4.1: Sliding Window Exponentiation (`Figure 8`, `main.tex:519-540`) -/

/-- The `i`-th base-`2^w` digit (window) of `b` from the least significant end. -/
def windowDigit (w b i : ℕ) : ℕ :=
  (b / 2 ^ (i * w)) % 2 ^ w

/-- Base-`2^w` digit expansion (`main.tex:520`): for `b < 2 ^ (N * w)`,
`b = ∑ i ∈ range N, windowDigit w b i * 2 ^ (i * w)`. -/
theorem sum_windowDigit_eq (w N b : ℕ) (hb : b < 2 ^ (N * w)) :
    ∑ i ∈ Finset.range N, windowDigit w b i * 2 ^ (i * w) = b := by
  induction N generalizing b with
  | zero =>
    simp only [Nat.zero_mul, pow_zero] at hb
    simp [Nat.lt_one_iff.mp hb]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hlow : windowDigit w b 0 * 2 ^ (0 * w) = b % 2 ^ w := by
      simp [windowDigit]
    rw [hlow]
    have hdiv_lt : b / 2 ^ w < 2 ^ (N * w) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
      simpa [Nat.succ_mul, Nat.add_comm] using hb
    have hshift : ∀ i : ℕ,
        windowDigit w b (i + 1) * 2 ^ ((i + 1) * w) =
          (windowDigit w (b / 2 ^ w) i * 2 ^ (i * w)) * 2 ^ w := by
      intro i
      unfold windowDigit
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w + i * w = (i + 1) * w by ring,
        mul_assoc, ← pow_add, show i * w + w = (i + 1) * w by ring]
    simp_rw [hshift]
    rw [← Finset.sum_mul, ih (b / 2 ^ w) hdiv_lt]
    have := Nat.div_add_mod b (2 ^ w)
    linarith

/-- Horner-style sliding-window exponentiation loop (`Figure 8`, `main.tex:523-537`): processes
`N` windows of width `w` from most significant (`N - 1`) to least significant (`0`), performing
`w` squarings and one table multiplication per window. -/
def slidingWindowExp {M : Type*} [CommMonoid M] (a : M) (w b : ℕ) : ℕ → M
  | 0 => 1
  | N + 1 =>
    (slidingWindowExp a w (b / 2 ^ w) N) ^ (2 ^ w) * a ^ (b % 2 ^ w)

/-- Correctness of sliding-window exponentiation (`Figure 8`, `main.tex:520-538`): for any
commutative monoid `M` (in particular `ZMod m`) and `b < 2 ^ (N * w)`,
`slidingWindowExp a w b N = a ^ b`. -/
theorem slidingWindowExp_eq_pow {M : Type*} [CommMonoid M] (a : M) (w N b : ℕ)
    (hb : b < 2 ^ (N * w)) :
    slidingWindowExp a w b N = a ^ b := by
  induction N generalizing b with
  | zero =>
    simp only [Nat.zero_mul, pow_zero] at hb
    simp [slidingWindowExp, Nat.lt_one_iff.mp hb]
  | succ N ih =>
    have hdiv_lt : b / 2 ^ w < 2 ^ (N * w) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
      simpa [Nat.succ_mul, Nat.add_comm] using hb
    rw [slidingWindowExp, ih (b / 2 ^ w) hdiv_lt, ← pow_mul, ← pow_add]
    congr 1
    have := Nat.div_add_mod b (2 ^ w)
    linarith

/-- Product decomposition for parallelized sliding-window exponentiation (`main.tex:520,545-546`):
`a ^ b = ∏ i ∈ range N, a ^ (windowDigit w b i * 2 ^ (i * w))`. -/
theorem pow_eq_prod_windowDigit {M : Type*} [CommMonoid M] (a : M) (w N b : ℕ)
    (hb : b < 2 ^ (N * w)) :
    a ^ b = ∏ i ∈ Finset.range N, a ^ (windowDigit w b i * 2 ^ (i * w)) := by
  rw [Finset.prod_pow_eq_pow_sum, sum_windowDigit_eq w N b hb]

/-! ### Section 4.2: Barrett and Montgomery Reduction (`Figures 9–10`, `main.tex:617-684`) -/

/-- Pre-subtraction remainder in Barrett's reduction (`Figure 9`, `main.tex:623-624`):
`q = ⌊2^(m+1) / b⌋` and `r = a - ⌊(a * q) / 2^(m+1)⌋ * b`. -/
def barrettRaw (m a b : ℕ) : ℕ :=
  let q := 2 ^ (m + 1) / b
  a - ((a * q) / 2 ^ (m + 1)) * b

/-- Single-subtraction Barrett reduction (`Figure 9`, `main.tex:620-628`, with `r ≥ b` in place of
the strict `r > b` typo at `main.tex:625`). -/
def barrettReduce (m a b : ℕ) : ℕ :=
  let r := barrettRaw m a b
  if b ≤ r then r - b else r

/-- Unfolding equation for `barrettRaw`. -/
theorem barrettRaw_eq (m a b : ℕ) :
    barrettRaw m a b = a - ((a * (2 ^ (m + 1) / b)) / 2 ^ (m + 1)) * b := by
  unfold barrettRaw
  rfl

/-- Unfolding equation for `barrettReduce`. -/
theorem barrettReduce_eq (m a b : ℕ) :
    barrettReduce m a b =
      if b ≤ barrettRaw m a b then barrettRaw m a b - b else barrettRaw m a b := by
  unfold barrettReduce
  rfl

/-- Key single-subtraction invariant for Barrett's algorithm (`main.tex:648-649`): for `0 < b`
and `a < 2 ^ m`, the pre-subtraction value `r = barrettRaw m a b` satisfies
`r = a - ((a * q) / 2^(m+1)) * b` without underflow, `r < 2 * b`, and `r % b = a % b`. -/
theorem barrettRaw_spec {m a b : ℕ} (hb : 0 < b) (ha : a < 2 ^ m) :
    ((a * (2 ^ (m + 1) / b)) / 2 ^ (m + 1)) * b ≤ a ∧
    barrettRaw m a b < 2 * b ∧
    barrettRaw m a b ≡ a [MOD b] := by
  set P := 2 ^ (m + 1)
  have hP_pos : 0 < P := Nat.two_pow_pos (m + 1)
  set q := P / b
  set u := (a * q) / P
  have hqb_le : q * b ≤ P := Nat.div_mul_le_self P b
  have hP_lt : P < (q + 1) * b := by
    have h1 : P % b < b := Nat.mod_lt P hb
    have h2 : b * q + P % b = P := Nat.div_add_mod P b
    nlinarith
  have hub_le : u * b ≤ a := by
    have h1 : u * P ≤ a * q := Nat.div_mul_le_self (a * q) P
    have h2 : u * P * b ≤ a * q * b := Nat.mul_le_mul_right b h1
    have h3 : a * (q * b) ≤ a * P := Nat.mul_le_mul_left a hqb_le
    have h4 : (u * b) * P ≤ a * P := by nlinarith
    exact Nat.le_of_mul_le_mul_right h4 hP_pos
  have haq_lt : a * q < (u + 1) * P := by
    have h1 : (a * q) % P < P := Nat.mod_lt (a * q) hP_pos
    have h2 : P * u + (a * q) % P = a * q := Nat.div_add_mod (a * q) P
    nlinarith
  have hr_lt : a - u * b < 2 * b := by
    have haP : 2 * a < P := by
      change 2 * a < 2 ^ (m + 1)
      rw [pow_succ']
      omega
    by_cases ha0 : a = 0
    · subst ha0; simp; omega
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have hstep1 : a * P < a * ((q + 1) * b) := Nat.mul_lt_mul_of_pos_left hP_lt ha_pos
      have hstep2 : a * q * b < (u + 1) * P * b := Nat.mul_lt_mul_of_pos_right haq_lt hb
      have hstep3 : a * b < P * b := Nat.mul_lt_mul_of_pos_right (by omega) hb
      have htotal : a * P < (u * b + 2 * b) * P := by nlinarith
      have hlt : a < u * b + 2 * b := Nat.lt_of_mul_lt_mul_right htotal
      omega
  refine ⟨hub_le, hr_lt, ?_⟩
  have hmod : barrettRaw m a b + u * b = a := Nat.sub_add_cancel hub_le
  rw [Nat.ModEq]
  conv_rhs => rw [← hmod]
  rw [Nat.add_mul_mod_self_right]

/-- Exact correctness of single-subtraction Barrett reduction (`Figure 9`, `main.tex:620-652`):
for `0 < b` and `a < 2 ^ m`, `barrettReduce m a b = a % b`. -/
theorem barrettReduce_eq_mod {m a b : ℕ} (hb : 0 < b) (ha : a < 2 ^ m) :
    barrettReduce m a b = a % b := by
  have ⟨_, hr_lt, hr_mod⟩ := barrettRaw_spec hb ha
  unfold barrettReduce
  by_cases hge : b ≤ barrettRaw m a b
  · simp only [hge, ↓reduceIte]
    have hlt : barrettRaw m a b - b < b := by omega
    have hmod : (barrettRaw m a b - b) % b = barrettRaw m a b % b := by
      have hadd : (barrettRaw m a b - b) + b = barrettRaw m a b := Nat.sub_add_cancel hge
      conv_rhs => rw [← hadd]
      rw [Nat.add_mod_right]
    rw [← Nat.mod_eq_of_lt hlt, hmod]
    exact hr_mod
  · simp only [hge, ↓reduceIte]
    rw [← Nat.mod_eq_of_lt (by omega : barrettRaw m a b < b)]
    exact hr_mod

/-- Boundary note for `Figure 9` (`main.tex:625`): with strict `r > b` instead of `r ≥ b`,
at `m = 2, a = 3, b = 3`, `barrettRaw 2 3 3 = 3 = b`, so `if 3 < r then r - 3 else r` returns
`3 ≠ 0 = 3 % 3`. -/
theorem barrett_strict_gt_counterexample :
    barrettRaw 2 3 3 = 3 ∧
      (if 3 < barrettRaw 2 3 3 then barrettRaw 2 3 3 - 3 else barrettRaw 2 3 3) ≠ 3 % 3 := by
  decide

/-- Montgomery reduction `REDC` (`Figure 10`, `main.tex:633-645`, using the standard inverse
`b' ≡ -b⁻¹ [MOD R]`, i.e., `b * b' + 1 ≡ 0 [MOD R]`, and final subtraction `t ≥ b`). -/
def montgomeryRedc (a b R b' : ℕ) : ℕ :=
  let m := ((a % R) * b') % R
  let t := (a + m * b) / R
  if b ≤ t then t - b else t

/-- Correctness of Montgomery reduction `REDC` (`main.tex:654-661`): if `0 < b`, `0 < R`,
`a < R * b`, and `R ∣ b * b' + 1` (i.e. `b' ≡ -b⁻¹ [MOD R]`), then
`montgomeryRedc a b R b' < b` and `montgomeryRedc a b R b' * R ≡ a [MOD b]`. -/
theorem montgomeryRedc_spec {a b R b' : ℕ} (hb : 0 < b) (hR : 0 < R) (ha : a < R * b)
    (hb' : R ∣ b * b' + 1) :
    montgomeryRedc a b R b' < b ∧ montgomeryRedc a b R b' * R ≡ a [MOD b] := by
  set m := ((a % R) * b') % R
  have hm_lt : m < R := Nat.mod_lt _ hR
  have hdvd : R ∣ a + m * b := by
    have h1 : a + m * b ≡ a + (a * b') * b [MOD R] := by
      have hm1 : m ≡ a * b' [MOD R] := by
        calc m ≡ (a % R) * b' [MOD R] := Nat.mod_modEq _ R
          _ ≡ a * b' [MOD R] := (Nat.mod_modEq a R).mul_right b'
      exact Nat.ModEq.add_left a (hm1.mul_right b)
    have h2 : a + (a * b') * b = a * (b * b' + 1) := by ring
    have h3 : R ∣ a * (b * b' + 1) := dvd_mul_of_dvd_right hb' a
    rw [← Nat.modEq_zero_iff_dvd] at h3 ⊢
    exact h1.trans (h2 ▸ h3)
  set t := (a + m * b) / R
  have htR : t * R = a + m * b := Nat.div_mul_cancel hdvd
  have ht_lt : t < 2 * b := by
    have hsum : a + m * b < 2 * b * R := by nlinarith
    have : t * R < (2 * b) * R := htR.symm ▸ hsum
    exact Nat.lt_of_mul_lt_mul_right this
  have ht_mod : t * R ≡ a [MOD b] := by
    rw [htR, Nat.ModEq, Nat.add_mul_mod_self_right]
  unfold montgomeryRedc
  change (if b ≤ t then t - b else t) < b ∧ (if b ≤ t then t - b else t) * R ≡ a [MOD b]
  by_cases hge : b ≤ t
  · simp only [hge, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    have hsub : (t - b) * R + b * R = t * R := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    have h1 : (t - b) * R ≡ t * R [MOD b] := by
      rw [Nat.ModEq]
      conv_rhs => rw [← hsub]
      rw [Nat.add_mul_mod_self_left]
    exact h1.trans ht_mod
  · simp only [hge, ↓reduceIte]
    exact ⟨by omega, ht_mod⟩

/-- Montgomery-form squaring identity (`main.tex:657-658`): if `cM ≡ c * R [MOD b]` and
`y * R ≡ cM ^ 2 [MOD b]`, then `y ≡ c ^ 2 * R [MOD b]` whenever `Nat.Coprime R b`. -/
theorem montgomery_square_modEq {c cM y b R : ℕ} (hcop : Nat.Coprime R b)
    (hcM : cM ≡ c * R [MOD b]) (hy : y * R ≡ cM ^ 2 [MOD b]) :
    y ≡ c ^ 2 * R [MOD b] := by
  have h1 : y * R ≡ (c ^ 2 * R) * R [MOD b] := by
    have hsq : cM ^ 2 ≡ (c * R) ^ 2 [MOD b] := hcM.pow 2
    have hring : (c * R) ^ 2 = (c ^ 2 * R) * R := by ring
    exact hy.trans (hring ▸ hsq)
  exact Nat.ModEq.cancel_right_of_coprime hcop.symm h1

/-- Delayed modular-reduction cost formula (`main.tex:679`): reducing every `m` multiplications
costs `(k / m) * (∑ i < m, M (2^i * n) + R (2^m * n))`. -/
noncomputable def delayedReductionCost (M R : ℕ → ℝ) (k n m : ℕ) : ℝ :=
  ((k : ℝ) / (m : ℝ)) * ((∑ i ∈ Finset.range m, M (2 ^ i * n)) + R (2 ^ m * n))

/-- Optimality of interleaved reduction `m = 1` for linear multiplication and reduction costs
(`main.tex:683`): when `M(x) = α * x` and `R(x) = c * α * x` with `α ≥ 0`, `c ≥ 0`, `k ≥ 0`,
`delayedReductionCost M R k n 1 ≤ delayedReductionCost M R k n m` for all `m ≥ 1`. -/
theorem delayedReductionCost_min_at_one {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    (k n m : ℕ) (hm : 1 ≤ m) :
    delayedReductionCost (fun x => α * (x : ℝ)) (fun x => c * (α * (x : ℝ))) k n 1 ≤
      delayedReductionCost (fun x => α * (x : ℝ)) (fun x => c * (α * (x : ℝ))) k n m := by
  unfold delayedReductionCost
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsum : ∑ i ∈ Finset.range m, α * ((2 ^ i * n : ℕ) : ℝ) =
      α * (n : ℝ) * ((2 : ℝ) ^ m - 1) := by
    have hgeom : (∑ i ∈ Finset.range m, (2 : ℝ) ^ i) = (2 : ℝ) ^ m - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m
      linarith
    calc ∑ i ∈ Finset.range m, α * ((2 ^ i * n : ℕ) : ℝ)
        = ∑ i ∈ Finset.range m, (α * (n : ℝ)) * (2 : ℝ) ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
      _ = (α * (n : ℝ)) * ∑ i ∈ Finset.range m, (2 : ℝ) ^ i := by rw [← Finset.mul_sum]
      _ = α * (n : ℝ) * ((2 : ℝ) ^ m - 1) := by rw [hgeom]
  have h1 : ∑ i ∈ Finset.range 1, α * ((2 ^ i * n : ℕ) : ℝ) = α * (n : ℝ) := by
    simp
  rw [h1, hsum]
  push_cast
  have hpow_ge : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    have hnat : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hpow_ge2 : 2 * (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : ∀ t : ℕ, 1 ≤ t → 2 * t ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ s ih =>
        cases s with
        | zero => norm_num
        | succ s' =>
          have hih := ih (by omega)
          have hpow : 2 ^ (s' + 2) = 2 * 2 ^ (s' + 1) := pow_succ' 2 (s' + 1)
          have hpos : 2 ≤ 2 ^ (s' + 1) := by
            have := Nat.lt_two_pow_self (n := s' + 1); omega
          omega
    exact_mod_cast hnat m hm
  have hfactor : (m : ℝ) * (1 + 2 * c) ≤ ((2 : ℝ) ^ m - 1) + c * (2 : ℝ) ^ m := by
    nlinarith
  have hnonneg : 0 ≤ (k : ℝ) * (α * (n : ℝ)) := by positivity
  rw [div_one, div_mul_eq_mul_div, le_div_iff₀ hm_pos]
  nlinarith

/-! ### Section 4.3: Toom-Cook Interpolation Identity (`Figure 11`, `main.tex:696-712`) -/

/-- Correctness of Toom-`k` polynomial interpolation multiplication (`Figure 11`,
`main.tex:696-710`): if `A, B` are degree-`< k` polynomials over a field `K` (e.g. `ℚ`) with
`A.eval λ = a` and `B.eval λ = b`, and `P` is the Lagrange interpolant of `A * B` at `2 * k - 1`
distinct evaluation points `pts`, then `P = A * B` and `P.eval λ = a * b`. -/
theorem toomCook_eval_eq_mul {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (A B : Polynomial K) (hA : A.natDegree < k) (hB : B.natDegree < k)
    (pts : Fin (2 * k - 1) → K) (hpts : Function.Injective pts) (lam : K) :
    (Lagrange.interpolate Finset.univ pts (fun i => A.eval (pts i) * B.eval (pts i))).eval lam =
      A.eval lam * B.eval lam := by
  have hdeg_lt : (A * B).degree < (Finset.univ : Finset (Fin (2 * k - 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases h0 : A * B = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      have hA0 : A ≠ 0 := left_ne_zero_of_mul h0
      have hB0 : B ≠ 0 := right_ne_zero_of_mul h0
      have hnat : (A * B).natDegree < 2 * k - 1 := by
        rw [Polynomial.natDegree_mul hA0 hB0]
        omega
      exact_mod_cast hnat
  have hpoly : Lagrange.interpolate Finset.univ pts
      (fun i => (A * B).eval (pts i)) = A * B :=
    (Lagrange.eq_interpolate hpts.injOn hdeg_lt).symm
  have hfun : (fun i => A.eval (pts i) * B.eval (pts i)) = fun i => (A * B).eval (pts i) := by
    funext i
    simp [Polynomial.eval_mul]
  rw [hfun, hpoly, Polynomial.eval_mul]

/-! ### Section 5.1: Post-Quantum Discrete Logarithm Oracle Attack (`main.tex:918-938`) -/

/-- Discrete logarithm oracle attack (`main.tex:925`): if `p ≠ 7` is a safe prime, `h = g ^ 3`,
and `h ^ x = m ^ 3` in `ZMod p`, then `g ^ x = m`. -/
theorem dlog_oracle_recovers_plaintext {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7)
    (g m : ZMod p) (x : ℕ) (hlog : (g ^ 3) ^ x = m ^ 3) :
    g ^ x = m := by
  have hcube : (g ^ x) ^ 3 = m ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact hlog
  exact pow_three_injective hp h7 hcube

/-- Helper identity: `∑ k ∈ range m, (k + 1) * 2^k = (m - 1) * 2^m + 1` for `m ≥ 1`. -/
private lemma sum_succ_mul_two_pow (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k =
      ((m : ℝ) - 1) * (2 : ℝ) ^ m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Shift-by-one reindexing between `Finset.Icc 1 m` and `Finset.range m`. -/
private lemma sum_Icc_one_eq_sum_range (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ j ∈ Finset.range m, f (j + 1) := by
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    congr 1; omega

/-- Bitsize probability distribution (`main.tex:928-932`) of a uniform random `x ∈ {1, ..., p-1}`
for an `n`-bit prime `p` (`2^(n-1) ≤ p < 2^n`). -/
noncomputable def dlogBitsizeProb (p n k : ℕ) : ℝ :=
  if k < n then (2 : ℝ) ^ (k - 1) / ((p : ℝ) - 1)
  else ((p : ℝ) - (2 : ℝ) ^ (n - 1)) / ((p : ℝ) - 1)

/-- The bitsize probabilities over `k ∈ {1, ..., n}` sum to `1` (`main.tex:928-932`). -/
theorem sum_dlogBitsizeProb_eq_one {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, dlogBitsizeProb p n k = 1 := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have hlast : dlogBitsizeProb p n n = ((p : ℝ) - (2 : ℝ) ^ (n - 1)) / ((p : ℝ) - 1) := by
    simp [dlogBitsizeProb]
  rw [hlast]
  have hlow : ∑ k ∈ Finset.Icc 1 (n - 1), dlogBitsizeProb p n k =
      ((2 : ℝ) ^ (n - 1) - 1) / ((p : ℝ) - 1) := by
    rw [sum_Icc_one_eq_sum_range]
    have hcongr : ∑ j ∈ Finset.range (n - 1), dlogBitsizeProb p n (j + 1) =
        (∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ j) / ((p : ℝ) - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp [dlogBitsizeProb, show j + 1 < n by omega]
    rw [hcongr]
    have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (n - 1)
    have h2 : ∑ j ∈ Finset.range (n - 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (n - 1) - 1 := by linarith
    rw [h2]
  rw [hlow]
  field_simp [hp1]
  ring

/-- Exact expected bitsize of a uniform discrete logarithm (`main.tex:934`):
`∑ k ∈ Icc 1 n, k * P(x is k bits long) = n - 2 + (2 * (p - 2^(n-1)) + n - 1) / (p - 1)`. -/
theorem dlog_expected_bitsize_eq {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * dlogBitsizeProb p n k =
      (n : ℝ) - 2 + (2 * ((p : ℝ) - (2 : ℝ) ^ (n - 1)) + (n : ℝ) - 1) / ((p : ℝ) - 1) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have hlast : (n : ℝ) * dlogBitsizeProb p n n =
      (n : ℝ) * ((p : ℝ) - (2 : ℝ) ^ (n - 1)) / ((p : ℝ) - 1) := by
    simp [dlogBitsizeProb, mul_div_assoc]
  rw [hlast]
  have hlow : ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ) * dlogBitsizeProb p n k =
      ((((n - 1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (n - 1) + 1) / ((p : ℝ) - 1) := by
    rw [sum_Icc_one_eq_sum_range]
    have hcongr : ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℕ) : ℝ) * dlogBitsizeProb p n (j + 1) =
        (∑ j ∈ Finset.range (n - 1), ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) / ((p : ℝ) - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp [dlogBitsizeProb, show j + 1 < n by omega, mul_div_assoc]
    rw [hcongr, sum_succ_mul_two_pow]
  rw [hlow]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn_cast]
  field_simp [hp1]
  ring

/-- Probability that a uniform `x ∈ {1, ..., p-1}` has bitsize at most `n - 1 - N` (saving at
least `N` multiplications, `main.tex:935`): equals `(2^(n - 1 - N) - 1) / (p - 1)`. -/
theorem dlog_saving_prob_eq {p n N : ℕ} (hN : N + 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1 - N), dlogBitsizeProb p n k =
      ((2 : ℝ) ^ (n - 1 - N) - 1) / ((p : ℝ) - 1) := by
  rw [sum_Icc_one_eq_sum_range]
  have hcongr : ∑ j ∈ Finset.range (n - 1 - N), dlogBitsizeProb p n (j + 1) =
      (∑ j ∈ Finset.range (n - 1 - N), (2 : ℝ) ^ j) / ((p : ℝ) - 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp [dlogBitsizeProb, show j + 1 < n by omega]
  rw [hcongr]
  have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (n - 1 - N)
  have h2 : ∑ j ∈ Finset.range (n - 1 - N), (2 : ℝ) ^ j = (2 : ℝ) ^ (n - 1 - N) - 1 := by linarith
  rw [h2]

/-- Precomputed powers-of-2 binary-tree exponentiation identity (`main.tex:936-937`):
given precomputed `g ^ (2 ^ i)` for `i < n`,
`g ^ x = ∏ i ∈ range n, if x.testBit i then g^(2^i) else 1` for every `x < 2 ^ n`. -/
theorem binary_tree_pow_eq {M : Type*} [CommMonoid M] (g : M) (n x : ℕ) (hx : x < 2 ^ n) :
    g ^ x = ∏ i ∈ Finset.range n, if x.testBit i then g ^ (2 ^ i) else 1 := by
  have h1 : x = ∑ i ∈ Finset.range n, (x.testBit i).toNat * 2 ^ i := by
    have hw := sum_windowDigit_eq 1 n x (by simpa using hx)
    conv_lhs => rw [← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [windowDigit, mul_one, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  conv_lhs => rw [h1]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x.testBit i <;> simp

end Papers.arxiv_2205_05594
