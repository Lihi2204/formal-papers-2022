module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Algebraic Identities for `arXiv:2206.03561`

This module introduces the binomial identities, fractional-power conventions, difference operators,
and functional equations studied by Idir Sadani in *"Stability of a new generalized reciprocal
type functional equation"* (`arXiv:2206.03561`).

## Main declarations

- `Papers.arxiv_2206_03561.evenChooseTwoPowSum`,
  `Papers.arxiv_2206_03561.two_mul_evenChooseTwoPowSum`,
  `Papers.arxiv_2206_03561.sum_even_choose_two_pow_div`:
  combinatorial identity $\sum_{k \equiv 0 \pmod 2} 2^{l-k} \binom{l}{k} = \frac{3^l + 1}{2}$.
- `Papers.arxiv_2206_03561.rationalRecip_eq_add_of_pow`,
  `Papers.arxiv_2206_03561.rationalRecip_self_eq`:
  exact algebraic decomposition of the generalized reciprocal kernel in any field.
- `Papers.arxiv_2206_03561.realRatPow`, `Papers.arxiv_2206_03561.diffOpReal`,
  `Papers.arxiv_2206_03561.IsReciprocalEqReal`:
  real fractional powers, the difference operator $\Lambda(x, y)$, and the generalized reciprocal
  functional equation on $\mathbb{R}^* = \mathbb{R} \setminus \{0\}$, together with scaling
  covariance (`three_neg_pow_mul_diffOpReal`, `three_pow_mul_diffOpReal`), diagonal reduction
  (`diffOpReal_self_of_pos`), and exact solutions (`isReciprocalEqReal_const_div_pow`,
  `isReciprocalEqReal_const_div_pow_of_not_four_dvd`).
- `Papers.arxiv_2206_03561.nonarchRatPow`, `Papers.arxiv_2206_03561.diffOpNonarch`,
  `Papers.arxiv_2206_03561.IsReciprocalEqNonarch`:
  rational powers, difference operator, and generalized reciprocal functional equation over
  non-Archimedean fields, with diagonal reduction and exact solutions.
- `Papers.arxiv_2206_03561.piecewiseQuadWitness`:
  explicit positive non-reciprocal function on $\mathbb{R}^*$ with globally non-vanishing
  denominator whose difference operator vanishes for $|x|, |y| < 1/3$.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`):
  - Eq. (1.10) (Section 1, line 120): `IsReciprocalEqReal`, `IsReciprocalEqNonarch`.
  - Eq. (2.1) (Section 2, line 137): `evenChooseTwoPowSum`,
    `two_mul_evenChooseTwoPowSum`, `sum_even_choose_two_pow_div`.
  - Difference operator $\Lambda(x,y)$ (Section 3, lines 156–158): `diffOpReal`, `diffOpNonarch`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md` for side conditions and
divergences in Sections 2–5.
-/

public section

namespace Papers.arxiv_2206_03561

open Finset

/-! ### Combinatorial & Field Kernel Identities -/

/-- Sum over even `k ≤ l` of `2 ^ (l - k) * Nat.choose l k`. -/
@[expose] def evenChooseTwoPowSum (l : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (l + 1)).filter Even, 2 ^ (l - k) * Nat.choose l k

theorem evenChooseTwoPowSum_def (l : ℕ) :
    evenChooseTwoPowSum l =
      ∑ k ∈ (Finset.range (l + 1)).filter Even, 2 ^ (l - k) * Nat.choose l k :=
  rfl

/-- Binomial identity `2 * ∑_{k even} 2^(l-k) * choose l k = (2*u + v)^l + (2*u - v)^l`
in any commutative ring. -/
theorem two_mul_sum_even_choose_pow {R : Type*} [CommRing R] (u v : R) (l : ℕ) :
    2 * ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (Nat.choose l k : R) * (2 * u) ^ (l - k) * v ^ k =
      (2 * u + v) ^ l + (2 * u - v) ^ l := by
  have h1 : (2 * u + v) ^ l =
      ∑ k ∈ Finset.range (l + 1), (2 * u) ^ (l - k) * v ^ k * (Nat.choose l k : R) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 : (2 * u - v) ^ l =
      ∑ k ∈ Finset.range (l + 1), (2 * u) ^ (l - k) * (-v) ^ k * (Nat.choose l k : R) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (l + 1)) Even]
  have hodd : ∑ k ∈ (Finset.range (l + 1)).filter (fun k ↦ ¬ Even k),
      ((2 * u) ^ (l - k) * v ^ k * (Nat.choose l k : R) +
        (2 * u) ^ (l - k) * (-v) ^ k * (Nat.choose l k : R)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, Nat.not_even_iff_odd] at hk
    rw [hk.2.neg_pow]
    ring
  rw [hodd, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  rw [hk.2.neg_pow]
  ring

/-- Combinatorial identity `2 * evenChooseTwoPowSum l = 3 ^ l + 1` for all `l : ℕ`. -/
theorem two_mul_evenChooseTwoPowSum (l : ℕ) :
    2 * evenChooseTwoPowSum l = 3 ^ l + 1 := by
  have h := two_mul_sum_even_choose_pow (1 : ℤ) (1 : ℤ) l
  have h3 : (2 * (1 : ℤ) + 1) ^ l + (2 * (1 : ℤ) - 1) ^ l = (3 : ℤ) ^ l + 1 := by
    norm_num
  rw [h3] at h
  have hl : (2 : ℤ) * (evenChooseTwoPowSum l : ℤ) =
      2 * ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (Nat.choose l k : ℤ) * (2 * (1 : ℤ)) ^ (l - k) * (1 : ℤ) ^ k := by
    rw [evenChooseTwoPowSum_def]
    push_cast
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    ring
  rw [← hl] at h
  exact_mod_cast h

/-- Division form of the even-binomial sum identity `((3 : K) ^ l + 1) / 2` in any field `K`
with `(2 : K) ≠ 0`. -/
theorem sum_even_choose_two_pow_div {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (l : ℕ) :
    (∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : K) ^ (l - k) * (Nat.choose l k : K)) = ((3 : K) ^ l + 1) / 2 := by
  have h : (2 : K) * ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : K) ^ (l - k) * (Nat.choose l k : K) = (3 : K) ^ l + 1 := by
    have hnat := congrArg (Nat.cast (R := K)) (two_mul_evenChooseTwoPowSum l)
    rw [evenChooseTwoPowSum_def] at hnat
    push_cast at hnat
    exact hnat
  exact (eq_div_iff_mul_eq h2).mpr (by rw [mul_comm]; exact h)

/-- Pure field identity decomposing the generalized reciprocal kernel into two `l`-th powers. -/
theorem rationalRecip_eq_add_of_pow {K : Type*} [Field K] (l : ℕ) {a b : K}
    (hplus : 2 * b + a ≠ 0) (hminus : 2 * b - a ≠ 0) :
    (2 * a ^ l * b ^ l *
        ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : K) ^ (l - k) * (Nat.choose l k : K) * a ^ k * b ^ (l - k)) /
        (4 * b ^ 2 - a ^ 2) ^ l =
      (a * b / (2 * b + a)) ^ l + (a * b / (2 * b - a)) ^ l := by
  have hsum : 2 * ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : K) ^ (l - k) * (Nat.choose l k : K) * a ^ k * b ^ (l - k) =
      (2 * b + a) ^ l + (2 * b - a) ^ l := by
    have h := two_mul_sum_even_choose_pow b a l
    rw [← h]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    calc
      (2 : K) ^ (l - k) * (Nat.choose l k : K) * a ^ k * b ^ (l - k)
          = (Nat.choose l k : K) * ((2 : K) ^ (l - k) * b ^ (l - k)) * a ^ k := by ring
      _ = (Nat.choose l k : K) * (2 * b) ^ (l - k) * a ^ k := by rw [mul_pow]
  have hnum : 2 * a ^ l * b ^ l *
      ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : K) ^ (l - k) * (Nat.choose l k : K) * a ^ k * b ^ (l - k) =
      (a * b) ^ l * ((2 * b + a) ^ l + (2 * b - a) ^ l) := by
    calc
      2 * a ^ l * b ^ l *
          ∑ k ∈ (Finset.range (l + 1)).filter Even,
            (2 : K) ^ (l - k) * (Nat.choose l k : K) * a ^ k * b ^ (l - k)
          = a ^ l * b ^ l * (2 * ∑ k ∈ (Finset.range (l + 1)).filter Even,
              (2 : K) ^ (l - k) * (Nat.choose l k : K) * a ^ k * b ^ (l - k)) := by ring
      _ = (a * b) ^ l * ((2 * b + a) ^ l + (2 * b - a) ^ l) := by rw [hsum, mul_pow]
  have hden : (4 * b ^ 2 - a ^ 2) ^ l = (2 * b + a) ^ l * (2 * b - a) ^ l := by
    have h4 : 4 * b ^ 2 - a ^ 2 = (2 * b + a) * (2 * b - a) := by ring
    rw [h4, mul_pow]
  have hp : (2 * b + a) ^ l ≠ 0 := pow_ne_zero l hplus
  have hm : (2 * b - a) ^ l ≠ 0 := pow_ne_zero l hminus
  rw [hnum, hden, div_pow, div_pow, div_add_div _ _ hp hm]
  ring

/-- Diagonal (`a = b`) simplification of the generalized reciprocal kernel in any field. -/
theorem rationalRecip_self_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (l : ℕ) {b : K}
    (hb : b ≠ 0) :
    (2 * b ^ l * b ^ l *
        ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : K) ^ (l - k) * (Nat.choose l k : K) * b ^ k * b ^ (l - k)) /
        (4 * b ^ 2 - b ^ 2) ^ l =
      (1 + 1 / (3 : K) ^ l) * b ^ l := by
  have hsum : ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : K) ^ (l - k) * (Nat.choose l k : K) * b ^ k * b ^ (l - k) =
      b ^ l * ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : K) ^ (l - k) * (Nat.choose l k : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hkl : k + (l - k) = l := by omega
    calc
      (2 : K) ^ (l - k) * (Nat.choose l k : K) * b ^ k * b ^ (l - k)
          = (b ^ k * b ^ (l - k)) * ((2 : K) ^ (l - k) * (Nat.choose l k : K)) := by ring
      _ = b ^ l * ((2 : K) ^ (l - k) * (Nat.choose l k : K)) := by rw [← pow_add, hkl]
  have htwo : (2 : K) * ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : K) ^ (l - k) * (Nat.choose l k : K) = (3 : K) ^ l + 1 := by
    have hnat := congrArg (Nat.cast (R := K)) (two_mul_evenChooseTwoPowSum l)
    rw [evenChooseTwoPowSum_def] at hnat
    push_cast at hnat
    exact hnat
  have hden : (4 * b ^ 2 - b ^ 2) ^ l = (3 : K) ^ l * (b ^ l) ^ 2 := by
    have h4 : 4 * b ^ 2 - b ^ 2 = 3 * b ^ 2 := by ring
    rw [h4, mul_pow, ← pow_mul, mul_comm 2 l, pow_mul]
  rw [hsum]
  have hnum : 2 * b ^ l * b ^ l * (b ^ l * ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : K) ^ (l - k) * (Nat.choose l k : K)) =
      (b ^ l) ^ 2 * b ^ l * ((3 : K) ^ l + 1) := by
    calc
      2 * b ^ l * b ^ l * (b ^ l * ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : K) ^ (l - k) * (Nat.choose l k : K))
          = (b ^ l) ^ 2 * b ^ l * (2 * ∑ k ∈ (Finset.range (l + 1)).filter Even,
              (2 : K) ^ (l - k) * (Nat.choose l k : K)) := by ring
      _ = (b ^ l) ^ 2 * b ^ l * ((3 : K) ^ l + 1) := by rw [htwo]
  rw [hnum, hden]
  have hbl : b ^ l ≠ 0 := pow_ne_zero l hb
  have h3l : (3 : K) ^ l ≠ 0 := pow_ne_zero l h3
  field_simp

/-! ### Real Fractional Powers, Difference Operator, and Functional Equation -/

/-- Real rational power `u ^ (p / q)` using principal `Real.rpow` for `u ≥ 0` and exact signed
real roots when the reduced denominator `q / Nat.gcd p q` is odd. -/
@[expose] noncomputable def realRatPow (u : ℝ) (p q : ℕ) : ℝ :=
  let g := Nat.gcd p q
  let p' := p / g
  let q' := q / g
  if 0 ≤ u then u ^ ((p : ℝ) / (q : ℝ))
  else if Odd q' then
    if Even p' then (-u) ^ ((p : ℝ) / (q : ℝ)) else -((-u) ^ ((p : ℝ) / (q : ℝ)))
  else 0

theorem realRatPow_def (u : ℝ) (p q : ℕ) :
    realRatPow u p q =
      let g := Nat.gcd p q
      let p' := p / g
      let q' := q / g
      if 0 ≤ u then u ^ ((p : ℝ) / (q : ℝ))
      else if Odd q' then
        if Even p' then (-u) ^ ((p : ℝ) / (q : ℝ)) else -((-u) ^ ((p : ℝ) / (q : ℝ)))
      else 0 :=
  rfl

@[simp]
theorem realRatPow_of_nonneg {u : ℝ} (hu : 0 ≤ u) (p q : ℕ) :
    realRatPow u p q = u ^ ((p : ℝ) / (q : ℝ)) := by
  rw [realRatPow_def]
  simp [hu]

theorem realRatPow_of_pos {u : ℝ} (hu : 0 < u) (p q : ℕ) :
    realRatPow u p q = u ^ ((p : ℝ) / (q : ℝ)) :=
  realRatPow_of_nonneg hu.le p q

@[simp]
theorem realRatPow_zero_left (u : ℝ) {q : ℕ} (hq : 0 < q) : realRatPow u 0 q = 1 := by
  have hq' : Odd (q / q) := by
    rw [Nat.div_self hq]
    exact odd_one
  have hp' : Even 0 := Even.zero
  by_cases hu : 0 ≤ u
  · simp [hu]
  · simp [realRatPow_def, hu, hq', hp']

@[simp]
theorem realRatPow_self {u : ℝ} {l : ℕ} (hl : 0 < l) : realRatPow u l l = u := by
  have hdiv : ((l : ℝ) / (l : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr hl.ne')
  have hq' : Odd (l / l) := by
    rw [Nat.div_self hl]
    exact odd_one
  have hp' : ¬ Even (l / l) := by
    rw [Nat.div_self hl, Nat.not_even_iff_odd]
    exact odd_one
  by_cases hu : 0 ≤ u
  · simp [hu, hdiv]
  · rw [realRatPow_def]
    simp [hu, hq', hp', hdiv]

theorem realRatPow_two_two (u : ℝ) : realRatPow u 2 2 = u :=
  realRatPow_self (by norm_num)

theorem realRatPow_pow_eq_of_pos {u : ℝ} (hu : 0 < u) (p l : ℕ) :
    (realRatPow u 1 l) ^ p = realRatPow u p l := by
  rw [realRatPow_of_pos hu, realRatPow_of_pos hu, ← Real.rpow_natCast,
    ← Real.rpow_mul hu.le]
  congr 1
  ring

theorem realRatPow_two_eq_sq_of_pos {u : ℝ} (hu : 0 < u) (l : ℕ) :
    (realRatPow u 1 l) ^ 2 = realRatPow u 2 l :=
  realRatPow_pow_eq_of_pos hu 2 l

theorem realRatPow_pow_cancel_of_pos {u : ℝ} (hu : 0 < u) (l : ℕ) (hl : 0 < l) :
    (realRatPow u 1 l) ^ l = u := by
  rw [realRatPow_pow_eq_of_pos hu l l, realRatPow_self hl]

theorem realRatPow_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) (p l : ℕ) (hl : 0 < l) :
    realRatPow (a ^ l) p l = a ^ p := by
  rw [realRatPow_of_nonneg (pow_nonneg ha l), ← Real.rpow_natCast a l,
    ← Real.rpow_mul ha]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hexp : (l : ℝ) * ((p : ℝ) / (l : ℝ)) = (p : ℝ) := by
    field_simp
  rw [hexp, Real.rpow_natCast]

private theorem odd_div_gcd_of_not_four_dvd {p l : ℕ} (h4 : ¬ 4 ∣ l)
    (hpl : Even p ∨ Odd l) : Odd (l / Nat.gcd p l) := by
  by_contra hne
  rw [Nat.not_odd_iff_even] at hne
  obtain ⟨k, hk⟩ := hne
  have hdvd : Nat.gcd p l * (l / Nat.gcd p l) = l :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right p l)
  rw [hk] at hdvd
  have h2l : 2 ∣ l := by
    refine ⟨Nat.gcd p l * k, ?_⟩
    calc
      l = Nat.gcd p l * (k + k) := hdvd.symm
      _ = 2 * (Nat.gcd p l * k) := by ring
  rcases hpl with hp | hl_odd
  · have h2p : 2 ∣ p := even_iff_two_dvd.mp hp
    have h2g : 2 ∣ Nat.gcd p l := Nat.dvd_gcd h2p h2l
    obtain ⟨g0, hg0⟩ := h2g
    have h4l : 4 ∣ l := by
      refine ⟨g0 * k, ?_⟩
      calc
        l = Nat.gcd p l * (k + k) := hdvd.symm
        _ = (2 * g0) * (k + k) := by rw [hg0]
        _ = 4 * (g0 * k) := by ring
    exact h4 h4l
  · exact (Nat.not_even_iff_odd.mpr hl_odd) (even_iff_two_dvd.mpr h2l)

theorem realRatPow_pow_of_not_four_dvd {a : ℝ} {p l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (hpl : Even p ∨ Odd l) : realRatPow (a ^ l) p l = a ^ p := by
  by_cases ha : 0 ≤ a
  · exact realRatPow_pow_of_nonneg ha p l hl
  have haneg : a < 0 := lt_of_not_ge ha
  by_cases hal : 0 ≤ a ^ l
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact False.elim (ha le_rfl)
    have hle : Even l := by
      by_contra hlodd
      rw [Nat.not_even_iff_odd] at hlodd
      have : a ^ l < 0 := hlodd.pow_neg haneg
      linarith
    rw [realRatPow_of_nonneg hal]
    have habs : a ^ l = (-a) ^ l := by rw [hle.neg_pow]
    rw [habs, ← Real.rpow_natCast (-a) l, ← Real.rpow_mul (by linarith)]
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    have hexp : (l : ℝ) * ((p : ℝ) / (l : ℝ)) = (p : ℝ) := by field_simp
    rw [hexp, Real.rpow_natCast]
    rcases hpl with hp | hlodd
    · exact hp.neg_pow a
    · exact False.elim ((Nat.not_even_iff_odd.mpr hlodd) hle)
  have hal_neg : a ^ l < 0 := lt_of_not_ge hal
  have hl_odd : Odd l := by
    by_contra hle
    rw [Nat.not_odd_iff_even] at hle
    exact hal (hle.pow_nonneg a)
  have hodd_q : Odd (l / Nat.gcd p l) := odd_div_gcd_of_not_four_dvd h4 hpl
  have hg_odd : Odd (Nat.gcd p l) :=
    Odd.of_dvd_nat hl_odd (Nat.gcd_dvd_right p l)
  have hp_iff : Even (p / Nat.gcd p l) ↔ Even p := by
    have hmul : Nat.gcd p l * (p / Nat.gcd p l) = p :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left p l)
    conv_rhs => rw [← hmul]
    rw [Nat.even_mul]
    simp [Nat.not_even_iff_odd.mpr hg_odd]
  have hrpow : (-(a ^ l)) ^ ((p : ℝ) / (l : ℝ)) = (-a) ^ p := by
    have hneg : -(a ^ l) = (-a) ^ l := by rw [hl_odd.neg_pow]
    rw [hneg, ← Real.rpow_natCast (-a) l, ← Real.rpow_mul (by linarith)]
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    have hexp : (l : ℝ) * ((p : ℝ) / (l : ℝ)) = (p : ℝ) := by field_simp
    rw [hexp, Real.rpow_natCast]
  rw [realRatPow_def]
  dsimp only
  rw [ite_eq_right hal, ite_eq_left hodd_q]
  split_ifs with hp'
  · have hp : Even p := hp_iff.mp hp'
    rw [hrpow, hp.neg_pow]
  · have hp : Odd p := Nat.not_even_iff_odd.mp (fun h ↦ hp' (hp_iff.mpr h))
    rw [hrpow, hp.neg_pow, neg_neg]

theorem continuousAt_realRatPow_of_pos {u : ℝ} (hu : 0 < u) (p q : ℕ) :
    ContinuousAt (fun t ↦ realRatPow t p q) u := by
  have hev : (fun t ↦ realRatPow t p q) =ᶠ[nhds u] fun t ↦ t ^ ((p : ℝ) / (q : ℝ)) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact realRatPow_of_pos ht p q
  exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hu.ne')).congr hev.symm

/-- Helper constructing a unit in `ℝˣ` from a nonzero real number. -/
@[expose] noncomputable def nzReal (x : ℝ) (hx : x ≠ 0) : ℝˣ :=
  Units.mk0 x hx

@[simp]
theorem coe_nzReal (x : ℝ) (hx : x ≠ 0) : ((nzReal x hx : ℝˣ) : ℝ) = x :=
  rfl

/-- Real generalized reciprocal difference operator `Λ(x, y)` of order `l` on `ℝˣ`, returning
`0` on singular sum/difference arguments `2 * x + y = 0` or `2 * x - y = 0`. -/
@[expose] noncomputable def diffOpReal (l : ℕ) (f : ℝˣ → ℝ) (x y : ℝˣ) : ℝ :=
  let sumTerm := ∑ k ∈ (Finset.range (l + 1)).filter Even,
    (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
      realRatPow (f x) k l * realRatPow (f y) (l - k) l
  let denTerm := (4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l) ^ l
  (if hplus : 2 * (x : ℝ) + (y : ℝ) = 0 then 0 else f (nzReal (2 * x + y) hplus)) +
    (if hminus : 2 * (x : ℝ) - (y : ℝ) = 0 then 0 else f (nzReal (2 * x - y) hminus)) -
    (2 * f x * f y * sumTerm) / denTerm

theorem diffOpReal_def (l : ℕ) (f : ℝˣ → ℝ) (x y : ℝˣ) :
    diffOpReal l f x y =
      (if hplus : 2 * (x : ℝ) + (y : ℝ) = 0 then 0 else f (nzReal (2 * x + y) hplus)) +
        (if hminus : 2 * (x : ℝ) - (y : ℝ) = 0 then 0 else f (nzReal (2 * x - y) hminus)) -
        (2 * f x * f y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
            realRatPow (f x) k l * realRatPow (f y) (l - k) l) /
          (4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l) ^ l :=
  rfl

theorem diffOpReal_eq_of_ne (l : ℕ) (f : ℝˣ → ℝ) {x y : ℝˣ}
    (hplus : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hminus : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal l f x y =
      f (nzReal (2 * x + y) hplus) + f (nzReal (2 * x - y) hminus) -
        (2 * f x * f y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
            realRatPow (f x) k l * realRatPow (f y) (l - k) l) /
          (4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l) ^ l := by
  rw [diffOpReal_def, dite_eq_right hplus, dite_eq_right hminus]

/-- The generalized reciprocal functional equation of order `l` for `f : ℝˣ → ℝ` on its
non-singular domain (`2 * x + y ≠ 0`, `2 * x - y ≠ 0`, and `4 * f(y)^(2/l) - f(x)^(2/l) ≠ 0`). -/
@[expose] def IsReciprocalEqReal (l : ℕ) (f : ℝˣ → ℝ) : Prop :=
  ∀ x y : ℝˣ,
    2 * (x : ℝ) + (y : ℝ) ≠ 0 →
    2 * (x : ℝ) - (y : ℝ) ≠ 0 →
    4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
    diffOpReal l f x y = 0

theorem isReciprocalEqReal_def (l : ℕ) (f : ℝˣ → ℝ) :
    IsReciprocalEqReal l f ↔
      ∀ x y : ℝˣ,
        2 * (x : ℝ) + (y : ℝ) ≠ 0 →
        2 * (x : ℝ) - (y : ℝ) ≠ 0 →
        4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
        diffOpReal l f x y = 0 :=
  Iff.rfl

theorem isReciprocalEqReal_iff (l : ℕ) (f : ℝˣ → ℝ) :
    IsReciprocalEqReal l f ↔
      ∀ (x y : ℝˣ) (hplus : 2 * (x : ℝ) + (y : ℝ) ≠ 0)
        (hminus : 2 * (x : ℝ) - (y : ℝ) ≠ 0),
        4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
        f (nzReal (2 * x + y) hplus) + f (nzReal (2 * x - y) hminus) =
          (2 * f x * f y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
            (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
              realRatPow (f x) k l * realRatPow (f y) (l - k) l) /
            (4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l) ^ l := by
  refine ⟨fun h x y hp hm hd ↦ sub_eq_zero.mp ?_, fun h x y hp hm hd ↦ ?_⟩
  · simpa only [diffOpReal_eq_of_ne l f hp hm] using h x y hp hm hd
  · rw [diffOpReal_eq_of_ne l f hp hm, sub_eq_zero]
    exact h x y hp hm hd

/-- Diagonal evaluation `\Lambda(x, x) = f(3x) - 3^(-l) * f(x)` for positive `f(x)` (`l ≥ 1`). -/
theorem diffOpReal_self_of_pos {l : ℕ} (hl : 0 < l) (f : ℝˣ → ℝ) {x : ℝˣ}
    (hfx : 0 < f x) :
    diffOpReal l f x x = f (nzReal 3 (by norm_num) * x) - (1 / (3 : ℝ) ^ l) * f x := by
  have hp : 2 * (x : ℝ) + (x : ℝ) ≠ 0 := by
    have : 2 * (x : ℝ) + (x : ℝ) = 3 * (x : ℝ) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) x.ne_zero
  have hm : 2 * (x : ℝ) - (x : ℝ) ≠ 0 := by
    have : 2 * (x : ℝ) - (x : ℝ) = (x : ℝ) := by ring
    rw [this]
    exact x.ne_zero
  have hnzp : nzReal (2 * (x : ℝ) + (x : ℝ)) hp = nzReal 3 (by norm_num) * x := by
    ext
    simp
    ring
  have hnzm : nzReal (2 * (x : ℝ) - (x : ℝ)) hm = x := by
    ext
    simp
    ring
  rw [diffOpReal_eq_of_ne l f hp hm, hnzp, hnzm]
  set b := realRatPow (f x) 1 l
  have hb_pos : 0 < b := by
    change 0 < realRatPow (f x) 1 l
    rw [realRatPow_of_pos hfx]
    exact Real.rpow_pos_of_pos hfx _
  have hbl : b ^ l = f x := realRatPow_pow_cancel_of_pos hfx l hl
  have hsum : ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
        realRatPow (f x) k l * realRatPow (f x) (l - k) l =
      ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * b ^ k * b ^ (l - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← realRatPow_pow_eq_of_pos hfx k l, ← realRatPow_pow_eq_of_pos hfx (l - k) l]
  have h2l : realRatPow (f x) 2 l = b ^ 2 :=
    (realRatPow_two_eq_sq_of_pos hfx l).symm
  rw [hsum, h2l, ← hbl]
  have hker := rationalRecip_self_eq (K := ℝ) (by norm_num) l hb_pos.ne'
  rw [hker]
  ring

private theorem realRatPow_mul_of_pos {c : ℝ} (hc : 0 < c) (u : ℝ) (p q : ℕ) :
    realRatPow (c * u) p q = c ^ ((p : ℝ) / (q : ℝ)) * realRatPow u p q := by
  rw [realRatPow_def, realRatPow_def]
  dsimp only
  have hcu : 0 ≤ c * u ↔ 0 ≤ u := mul_nonneg_iff_of_pos_left hc
  by_cases hu : 0 ≤ u
  · have hcu' : 0 ≤ c * u := hcu.mpr hu
    rw [ite_eq_left hcu', ite_eq_left hu, Real.mul_rpow hc.le hu]
  · have hcu' : ¬ 0 ≤ c * u := fun h ↦ hu (hcu.mp h)
    rw [ite_eq_right hcu', ite_eq_right hu]
    split_ifs with hodd heven
    · have hneg : -(c * u) = c * (-u) := by ring
      rw [hneg, Real.mul_rpow hc.le (by linarith)]
    · have hneg : -(c * u) = c * (-u) := by ring
      rw [hneg, Real.mul_rpow hc.le (by linarith)]
      ring
    · ring

/-- Scaling covariance of `\Lambda` on `ℝˣ`: `3^(-l*m) * \Lambda_f(3^(-m)*x, 3^(-m)*y)` equals
`\Lambda_{g_m}(x, y)` where `g_m(z) = 3^(-l*m) * f(3^(-m)*z)`. -/
theorem three_neg_pow_mul_diffOpReal {l : ℕ} (hl : 0 < l) (f : ℝˣ → ℝ) (m : ℕ)
    (x y : ℝˣ) :
    (1 / (3 : ℝ) ^ (l * m)) *
        diffOpReal l f ((nzReal 3 (by norm_num))⁻¹ ^ m * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ m * y) =
      diffOpReal l
        (fun z ↦ (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * z)) x y := by
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  set c : ℝ := 1 / (3 : ℝ) ^ (l * m)
  have hc_pos : 0 < c := by positivity
  have h3m_ne : ((u3⁻¹ ^ m : ℝˣ) : ℝ) ≠ 0 := (u3⁻¹ ^ m).ne_zero
  have hplus_iff : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) + ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) = 0 ↔
      2 * (x : ℝ) + (y : ℝ) = 0 := by
    have heq : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) + ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) =
        ((u3⁻¹ ^ m : ℝˣ) : ℝ) * (2 * (x : ℝ) + (y : ℝ)) := by
      simp only [Units.val_mul]
      ring
    rw [heq, mul_eq_zero, or_iff_right h3m_ne]
  have hminus_iff : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) - ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) = 0 ↔
      2 * (x : ℝ) - (y : ℝ) = 0 := by
    have heq : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) - ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) =
        ((u3⁻¹ ^ m : ℝˣ) : ℝ) * (2 * (x : ℝ) - (y : ℝ)) := by
      simp only [Units.val_mul]
      ring
    rw [heq, mul_eq_zero, or_iff_right h3m_ne]
  have hrat_pow : ∀ (u : ℝ) (p : ℕ),
      realRatPow (c * u) p l = (1 / (3 : ℝ) ^ (m * p)) * realRatPow u p l := by
    intro u p
    rw [realRatPow_mul_of_pos hc_pos u p l]
    have hrpow : c ^ ((p : ℝ) / (l : ℝ)) = 1 / (3 : ℝ) ^ (m * p) := by
      have hc3 : c = (3 : ℝ) ^ (-((l : ℝ) * (m : ℝ))) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num),
          Real.rpow_natCast, Real.rpow_natCast, ← pow_mul]
        simp only [c, one_div]
      rw [hc3, ← Real.rpow_mul (by norm_num)]
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
      have hexp : (-((l : ℝ) * (m : ℝ))) * ((p : ℝ) / (l : ℝ)) = -((m * p : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [hrpow]
  rw [diffOpReal_def, diffOpReal_def]
  have hp_eq : (if hplus : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) + ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) = 0
      then (0 : ℝ) else
      f (nzReal (2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) + ((u3⁻¹ ^ m * y : ℝˣ) : ℝ)) hplus)) =
      (if hplus : 2 * (x : ℝ) + (y : ℝ) = 0 then 0 else
        f (u3⁻¹ ^ m * nzReal (2 * x + y) hplus)) := by
    by_cases h2 : 2 * (x : ℝ) + (y : ℝ) = 0
    · have h1 : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) + ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) = 0 :=
        hplus_iff.mpr h2
      rw [dite_eq_left h1, dite_eq_left h2]
    · have h1 : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) + ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) ≠ 0 :=
        fun h ↦ h2 (hplus_iff.mp h)
      rw [dite_eq_right h1, dite_eq_right h2]
      congr 1
      ext
      simp only [coe_nzReal, Units.val_mul]
      ring
  have hm_eq : (if hminus : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) - ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) = 0
      then (0 : ℝ) else
      f (nzReal (2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) - ((u3⁻¹ ^ m * y : ℝˣ) : ℝ)) hminus)) =
      (if hminus : 2 * (x : ℝ) - (y : ℝ) = 0 then 0 else
        f (u3⁻¹ ^ m * nzReal (2 * x - y) hminus)) := by
    by_cases h2 : 2 * (x : ℝ) - (y : ℝ) = 0
    · have h1 : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) - ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) = 0 :=
        hminus_iff.mpr h2
      rw [dite_eq_left h1, dite_eq_left h2]
    · have h1 : 2 * ((u3⁻¹ ^ m * x : ℝˣ) : ℝ) - ((u3⁻¹ ^ m * y : ℝˣ) : ℝ) ≠ 0 :=
        fun h ↦ h2 (hminus_iff.mp h)
      rw [dite_eq_right h1, dite_eq_right h2]
      congr 1
      ext
      simp only [coe_nzReal, Units.val_mul]
      ring
  rw [hp_eq, hm_eq]
  set x' := u3⁻¹ ^ m * x
  set y' := u3⁻¹ ^ m * y
  have hsum_scaled : (∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
        realRatPow (c * f x') k l * realRatPow (c * f y') (l - k) l) =
      c * (∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          realRatPow (f x') k l * realRatPow (f y') (l - k) l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [hrat_pow (f x') k, hrat_pow (f y') (l - k)]
    have hkl0 : k + (l - k) = l := by omega
    have hkl : m * k + m * (l - k) = l * m := by
      rw [← mul_add, hkl0, mul_comm]
    have hpow3 : (1 / (3 : ℝ) ^ (m * k)) * (1 / (3 : ℝ) ^ (m * (l - k))) = c := by
      rw [one_div_mul_one_div, ← pow_add, hkl]
    calc
      (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          ((1 / (3 : ℝ) ^ (m * k)) * realRatPow (f x') k l) *
          ((1 / (3 : ℝ) ^ (m * (l - k))) * realRatPow (f y') (l - k) l)
          = ((1 / (3 : ℝ) ^ (m * k)) * (1 / (3 : ℝ) ^ (m * (l - k)))) *
              ((2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
                realRatPow (f x') k l * realRatPow (f y') (l - k) l) := by ring
      _ = c *
            ((2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
              realRatPow (f x') k l * realRatPow (f y') (l - k) l) := by rw [hpow3]
  have hden_scaled :
      (4 * realRatPow (c * f y') 2 l - realRatPow (c * f x') 2 l) ^ l =
        (c * c) *
          (4 * realRatPow (f y') 2 l - realRatPow (f x') 2 l) ^ l := by
    rw [hrat_pow (f y') 2, hrat_pow (f x') 2]
    have hsub : 4 * ((1 / (3 : ℝ) ^ (m * 2)) * realRatPow (f y') 2 l) -
        (1 / (3 : ℝ) ^ (m * 2)) * realRatPow (f x') 2 l =
        (1 / (3 : ℝ) ^ (m * 2)) * (4 * realRatPow (f y') 2 l - realRatPow (f x') 2 l) := by
      ring
    rw [hsub, mul_pow, one_div_pow, ← pow_mul]
    have hexp : m * 2 * l = l * m + l * m := by ring
    rw [hexp, pow_add, one_div_mul_one_div]
  rw [hsum_scaled, hden_scaled]
  have hmul_dite : ∀ (P : Prop) [Decidable P] (t : ¬ P → ℝ),
      c * (if h : P then (0 : ℝ) else t h) = if h : P then 0 else c * t h := by
    intro P _ t
    split_ifs <;> ring
  rw [mul_sub, mul_add, hmul_dite, hmul_dite]
  congr 1
  have hc0 : c ≠ 0 := hc_pos.ne'
  field_simp

/-- Forward-scaling covariance of `\Lambda` on `ℝˣ`: `3^(l*m) * \Lambda_f(3^m*x, 3^m*y)` equals
`\Lambda_{h_m}(x, y)` where `h_m(z) = 3^(l*m) * f(3^m*z)`. -/
theorem three_pow_mul_diffOpReal {l : ℕ} (hl : 0 < l) (f : ℝˣ → ℝ) (m : ℕ)
    (x y : ℝˣ) :
    (3 : ℝ) ^ (l * m) *
        diffOpReal l f (nzReal 3 (by norm_num) ^ m * x) (nzReal 3 (by norm_num) ^ m * y) =
      diffOpReal l
        (fun z ↦ (3 : ℝ) ^ (l * m) * f (nzReal 3 (by norm_num) ^ m * z)) x y := by
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  have h := three_neg_pow_mul_diffOpReal hl
    (fun z ↦ (3 : ℝ) ^ (l * m) * f (u3 ^ m * z)) m (u3 ^ m * x) (u3 ^ m * y)
  have hux : (nzReal 3 (by norm_num))⁻¹ ^ m * (u3 ^ m * x) = x := by
    rw [← mul_assoc, ← mul_pow]
    have hinv : (nzReal 3 (by norm_num))⁻¹ * u3 = 1 := by
      ext
      simp [u3]
    rw [hinv, one_pow, one_mul]
  have huy : (nzReal 3 (by norm_num))⁻¹ ^ m * (u3 ^ m * y) = y := by
    rw [← mul_assoc, ← mul_pow]
    have hinv : (nzReal 3 (by norm_num))⁻¹ * u3 = 1 := by
      ext
      simp [u3]
    rw [hinv, one_pow, one_mul]
  have hid : (fun z : ℝˣ ↦ (1 / (3 : ℝ) ^ (l * m)) *
      ((3 : ℝ) ^ (l * m) * f (u3 ^ m * ((nzReal 3 (by norm_num))⁻¹ ^ m * z)))) = f := by
    ext z
    have hmul : u3 ^ m * ((nzReal 3 (by norm_num))⁻¹ ^ m * z) = z := by
      rw [← mul_assoc, ← mul_pow]
      have hinv : u3 * (nzReal 3 (by norm_num))⁻¹ = 1 := by
        ext
        simp [u3]
      rw [hinv, one_pow, one_mul]
    rw [hmul]
    have h3ne : (3 : ℝ) ^ (l * m) ≠ 0 := by positivity
    field_simp
  rw [hux, huy, hid] at h
  have h3ne : (3 : ℝ) ^ (l * m) ≠ 0 := by positivity
  rw [← h]
  field_simp

private theorem const_div_pow_ker_eq {l : ℕ} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hpow : ∀ (z : ℝˣ) (p : ℕ), Even p ∨ Odd l →
      realRatPow (c₀ ^ l / (z : ℝ) ^ l) p l = (c₀ / (z : ℝ)) ^ p)
    {x y : ℝˣ} (hplus : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hminus : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    (2 * (c₀ ^ l / (x : ℝ) ^ l) * (c₀ ^ l / (y : ℝ) ^ l) *
        ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
            realRatPow (c₀ ^ l / (x : ℝ) ^ l) k l *
            realRatPow (c₀ ^ l / (y : ℝ) ^ l) (l - k) l) /
        (4 * realRatPow (c₀ ^ l / (y : ℝ) ^ l) 2 l -
          realRatPow (c₀ ^ l / (x : ℝ) ^ l) 2 l) ^ l =
      c₀ ^ l / (2 * (x : ℝ) + (y : ℝ)) ^ l + c₀ ^ l / (2 * (x : ℝ) - (y : ℝ)) ^ l := by
  set a : ℝ := c₀ / (x : ℝ)
  set b : ℝ := c₀ / (y : ℝ)
  have hfx : c₀ ^ l / (x : ℝ) ^ l = a ^ l := by rw [div_pow]
  have hfy : c₀ ^ l / (y : ℝ) ^ l = b ^ l := by rw [div_pow]
  have hsum : ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
        realRatPow (c₀ ^ l / (x : ℝ) ^ l) k l *
        realRatPow (c₀ ^ l / (y : ℝ) ^ l) (l - k) l =
      ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * a ^ k * b ^ (l - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hlk : Even (l - k) ∨ Odd l := by
      by_cases hl_even : Even l
      · exact Or.inl (Nat.even_sub (Nat.lt_succ_iff.mp hk.1) |>.mpr (iff_of_true hl_even hk.2))
      · exact Or.inr (Nat.not_even_iff_odd.mp hl_even)
    rw [hpow x k (Or.inl hk.2), hpow y (l - k) hlk]
  rw [hpow y 2 (Or.inl even_two), hpow x 2 (Or.inl even_two), hsum, hfx, hfy]
  have hpab : 2 * b + a ≠ 0 := by
    have heq : 2 * b + a = c₀ * (2 * (x : ℝ) + (y : ℝ)) / ((x : ℝ) * (y : ℝ)) := by
      simp only [a, b]
      field_simp
    rw [heq]
    exact div_ne_zero (mul_ne_zero hc₀ hplus) (mul_ne_zero x.ne_zero y.ne_zero)
  have hmab : 2 * b - a ≠ 0 := by
    have heq : 2 * b - a = c₀ * (2 * (x : ℝ) - (y : ℝ)) / ((x : ℝ) * (y : ℝ)) := by
      simp only [a, b]
      field_simp
    rw [heq]
    exact div_ne_zero (mul_ne_zero hc₀ hminus) (mul_ne_zero x.ne_zero y.ne_zero)
  rw [rationalRecip_eq_add_of_pow l hpab hmab]
  have habp : a * b / (2 * b + a) = c₀ / (2 * (x : ℝ) + (y : ℝ)) := by
    simp only [a, b]
    field_simp
  have habm : a * b / (2 * b - a) = c₀ / (2 * (x : ℝ) - (y : ℝ)) := by
    simp only [a, b]
    field_simp
  rw [habp, habm, div_pow, div_pow]

/-- Exact reciprocal functions `f(x) = c / x ^ l` (`c > 0`, `l ≥ 1`) satisfy
`IsReciprocalEqReal`. -/
theorem isReciprocalEqReal_const_div_pow {l : ℕ} (hl : 0 < l) {c : ℝ} (hc : 0 < c) :
    IsReciprocalEqReal l (fun x : ℝˣ ↦ c / (x : ℝ) ^ l) := by
  rw [isReciprocalEqReal_iff]
  intro x y hplus hminus _
  by_cases hl_even : Even l
  · set c0 : ℝ := c ^ (1 / (l : ℝ))
    have hc0 : 0 < c0 := Real.rpow_pos_of_pos hc _
    have hc0l : c0 ^ l = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
      simp [hl0]
    have hpow : ∀ (z : ℝˣ) (p : ℕ), Even p ∨ Odd l →
        realRatPow (c0 ^ l / (z : ℝ) ^ l) p l = (c0 / (z : ℝ)) ^ p := by
      intro z p hpl
      rcases hpl with hp | hl_odd
      · have hdiv : (c0 / |(z : ℝ)|) ^ l = c0 ^ l / (z : ℝ) ^ l := by
          rw [div_pow, hl_even.pow_abs]
        have hdivp : (c0 / |(z : ℝ)|) ^ p = (c0 / (z : ℝ)) ^ p := by
          rw [div_pow, div_pow, hp.pow_abs]
        rw [← hdiv, ← hdivp]
        exact realRatPow_pow_of_nonneg (div_nonneg hc0.le (abs_nonneg _)) p l hl
      · exact False.elim ((Nat.not_even_iff_odd.mpr hl_odd) hl_even)
    have hker := const_div_pow_ker_eq hc0.ne' hpow hplus hminus
    simpa only [hc0l, coe_nzReal] using hker.symm
  · have hl_odd : Odd l := Nat.not_even_iff_odd.mp hl_even
    have h4 : ¬ 4 ∣ l := fun ⟨k, hk⟩ ↦ hl_even ⟨2 * k, by omega⟩
    set c0 : ℝ := c ^ (1 / (l : ℝ))
    have hc0 : 0 < c0 := Real.rpow_pos_of_pos hc _
    have hc0l : c0 ^ l = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
      simp [hl0]
    have hpow : ∀ (z : ℝˣ) (p : ℕ), Even p ∨ Odd l →
        realRatPow (c0 ^ l / (z : ℝ) ^ l) p l = (c0 / (z : ℝ)) ^ p := by
      intro z p hpl
      rw [← div_pow]
      exact realRatPow_pow_of_not_four_dvd hl h4 hpl
    have hker := const_div_pow_ker_eq hc0.ne' hpow hplus hminus
    simpa only [hc0l, coe_nzReal] using hker.symm

/-- When `¬ 4 ∣ l`, `f(x) = c / x ^ l` satisfies `IsReciprocalEqReal` for every `c ≠ 0`
(including negative constants `c < 0`). -/
theorem isReciprocalEqReal_const_div_pow_of_not_four_dvd {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    {c : ℝ} (hc : c ≠ 0) :
    IsReciprocalEqReal l (fun x : ℝˣ ↦ c / (x : ℝ) ^ l) := by
  rcases lt_trichotomy c 0 with hcneg | rfl | hcpos
  · rw [isReciprocalEqReal_iff]
    intro x y hplus hminus _
    by_cases hl_odd : Odd l
    · set c0 : ℝ := -((-c) ^ (1 / (l : ℝ)))
      have hc0 : c0 ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hcneg) _).ne'
      have hc0l : c0 ^ l = c := by
        rw [hl_odd.neg_pow ((-c) ^ (1 / (l : ℝ))),
          ← Real.rpow_natCast ((-c) ^ (1 / (l : ℝ))) l, ← Real.rpow_mul (by linarith)]
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
        simp [hl0]
      have hpow : ∀ (z : ℝˣ) (p : ℕ), Even p ∨ Odd l →
          realRatPow (c0 ^ l / (z : ℝ) ^ l) p l = (c0 / (z : ℝ)) ^ p := by
        intro z p hpl
        rw [← div_pow]
        exact realRatPow_pow_of_not_four_dvd hl h4 hpl
      have hker := const_div_pow_ker_eq hc0 hpow hplus hminus
      simpa only [hc0l, coe_nzReal] using hker.symm
    · have hl_even : Even l := Nat.not_odd_iff_even.mp hl_odd
      obtain ⟨m, rfl⟩ := hl_even
      have hm_pos : 0 < m := by omega
      have hm_odd : Odd m := by
        by_contra hme
        rw [Nat.not_odd_iff_even] at hme
        obtain ⟨k, rfl⟩ := hme
        exact h4 ⟨k, by ring⟩
      set c0 : ℝ := -((-c) ^ (1 / (m : ℝ)))
      have hc0 : c0 ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hcneg) _).ne'
      have hc0m : c0 ^ m = c := by
        rw [hm_odd.neg_pow ((-c) ^ (1 / (m : ℝ))),
          ← Real.rpow_natCast ((-c) ^ (1 / (m : ℝ))) m, ← Real.rpow_mul (by linarith)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        simp [hm0]
      have hrat_even : ∀ (u : ℝ) (j : ℕ),
          realRatPow u (2 * j) (m + m) = realRatPow u j m := by
        intro u j
        have hg2 : Nat.gcd (2 * j) (2 * m) = 2 * Nat.gcd j m := Nat.gcd_mul_left 2 j m
        have hp2 : (2 * j) / Nat.gcd (2 * j) (m + m) = j / Nat.gcd j m := by
          rw [← two_mul m, hg2, Nat.mul_div_mul_left j (Nat.gcd j m) (by norm_num)]
        have hq2 : (m + m) / Nat.gcd (2 * j) (m + m) = m / Nat.gcd j m := by
          rw [← two_mul m, hg2, Nat.mul_div_mul_left m (Nat.gcd j m) (by norm_num)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hexp : ((2 * j : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = (j : ℝ) / (m : ℝ) := by
          push_cast
          field_simp
          ring
        simp only [realRatPow_def, hp2, hq2, hexp]
      have hpow_m : ∀ (z : ℝˣ) (j : ℕ),
          realRatPow (c / (z : ℝ) ^ (m + m)) (2 * j) (m + m) = (c0 / (z : ℝ) ^ 2) ^ j := by
        intro z j
        rw [hrat_even, ← hc0m]
        have hdiv : c0 ^ m / (z : ℝ) ^ (m + m) = (c0 / (z : ℝ) ^ 2) ^ m := by
          rw [div_pow, ← pow_mul, two_mul]
        rw [hdiv]
        exact realRatPow_pow_of_not_four_dvd hm_pos
          (fun ⟨k, hk⟩ ↦ (Nat.not_even_iff_odd.mpr hm_odd) ⟨2 * k, by omega⟩) (Or.inr hm_odd)
      have hsum : ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
          (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
            realRatPow (c / (x : ℝ) ^ (m + m)) k (m + m) *
            realRatPow (c / (y : ℝ) ^ (m + m)) (m + m - k) (m + m) =
          ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
            (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
              (c0 / (x : ℝ) ^ 2) ^ (k / 2) * (c0 / (y : ℝ) ^ 2) ^ ((m + m - k) / 2) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        obtain ⟨j, rfl⟩ := hk.2
        have h2j : (2 * j) / 2 = j := by omega
        have hsub : m + m - 2 * j = 2 * (m - j) := by omega
        have h2sub : (2 * (m - j)) / 2 = m - j := by omega
        rw [← two_mul j, hpow_m x j, hsub, hpow_m y (m - j), h2j, h2sub]
      have h2x : realRatPow (c / (x : ℝ) ^ (m + m)) 2 (m + m) = c0 / (x : ℝ) ^ 2 := by
        simpa using hpow_m x 1
      have h2y : realRatPow (c / (y : ℝ) ^ (m + m)) 2 (m + m) = c0 / (y : ℝ) ^ 2 := by
        simpa using hpow_m y 1
      rw [h2x, h2y]
      have hxne : (x : ℝ) ≠ 0 := x.ne_zero
      have hyne : (y : ℝ) ≠ 0 := y.ne_zero
      have hnum_eq : 2 * (c / (x : ℝ) ^ (m + m)) * (c / (y : ℝ) ^ (m + m)) *
          ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
            (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
              (c0 / (x : ℝ) ^ 2) ^ (k / 2) * (c0 / (y : ℝ) ^ 2) ^ ((m + m - k) / 2) =
          (c0 ^ 3 / ((x : ℝ) * (y : ℝ)) ^ 4) ^ m *
            ((2 * (x : ℝ) + (y : ℝ)) ^ (m + m) + (2 * (x : ℝ) - (y : ℝ)) ^ (m + m)) := by
        have hid2 : 2 * ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
            (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
              (c0 / (x : ℝ) ^ 2) ^ (k / 2) * (c0 / (y : ℝ) ^ 2) ^ ((m + m - k) / 2) =
            (c0 / ((x : ℝ) * (y : ℝ)) ^ 2) ^ m *
              ((2 * (x : ℝ) + (y : ℝ)) ^ (m + m) + (2 * (x : ℝ) - (y : ℝ)) ^ (m + m)) := by
          have hbin := two_mul_sum_even_choose_pow (x : ℝ) (y : ℝ) (m + m)
          rw [← hbin]
          conv_lhs => rw [Finset.mul_sum]
          conv_rhs => rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_filter, Finset.mem_range] at hk
          have hlt : k < m + m + 1 := hk.1
          obtain ⟨j, rfl⟩ := hk.2
          have hj_le : j ≤ m := by omega
          have h2j : (j + j) / 2 = j := by omega
          have h2sub : (m + m - (j + j)) / 2 = m - j := by omega
          rw [h2j, h2sub]
          have hpow_c0 : (c0 / (x : ℝ) ^ 2) ^ j * (c0 / (y : ℝ) ^ 2) ^ (m - j) =
              c0 ^ m / (((x : ℝ) ^ 2) ^ j * ((y : ℝ) ^ 2) ^ (m - j)) := by
            rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hj_le]
          have hpow_xy : (c0 / ((x : ℝ) * (y : ℝ)) ^ 2) ^ m =
              c0 ^ m / (((x : ℝ) ^ 2) ^ m * ((y : ℝ) ^ 2) ^ m) := by
            rw [div_pow, mul_pow, mul_pow]
          have hxm : ((x : ℝ) ^ 2) ^ m = ((x : ℝ) ^ 2) ^ j * ((x : ℝ) ^ 2) ^ (m - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hj_le]
          have hym : ((y : ℝ) ^ 2) ^ m = ((y : ℝ) ^ 2) ^ j * ((y : ℝ) ^ 2) ^ (m - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hj_le]
          have hxr : ((x : ℝ) ^ 2) ^ (m - j) = (x : ℝ) ^ (m + m - (j + j)) := by
            rw [← pow_mul]
            congr 1
            omega
          have hyr : ((y : ℝ) ^ 2) ^ j = (y : ℝ) ^ (j + j) := by
            rw [← pow_mul]
            congr 1
            omega
          rw [mul_assoc _ ((c0 / (x : ℝ) ^ 2) ^ j), hpow_c0, hpow_xy, hxm, hym, hxr, hyr,
            mul_pow (2 : ℝ) (x : ℝ)]
          have hne_den : ((x : ℝ) ^ 2) ^ j * ((y : ℝ) ^ 2) ^ (m - j) ≠ 0 := by positivity
          have hne_rem : (x : ℝ) ^ (m + m - (j + j)) * (y : ℝ) ^ (j + j) ≠ 0 := by positivity
          field_simp
        calc
          2 * (c / (x : ℝ) ^ (m + m)) * (c / (y : ℝ) ^ (m + m)) *
              ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
                (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
                  (c0 / (x : ℝ) ^ 2) ^ (k / 2) * (c0 / (y : ℝ) ^ 2) ^ ((m + m - k) / 2)
              = (c / (x : ℝ) ^ (m + m)) * (c / (y : ℝ) ^ (m + m)) *
                  (2 * ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
                    (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
                      (c0 / (x : ℝ) ^ 2) ^ (k / 2) *
                      (c0 / (y : ℝ) ^ 2) ^ ((m + m - k) / 2)) := by ring
          _ = (c / (x : ℝ) ^ (m + m)) * (c / (y : ℝ) ^ (m + m)) *
                ((c0 / ((x : ℝ) * (y : ℝ)) ^ 2) ^ m *
                  ((2 * (x : ℝ) + (y : ℝ)) ^ (m + m) +
                    (2 * (x : ℝ) - (y : ℝ)) ^ (m + m))) := by rw [hid2]
          _ = (c0 ^ 3 / ((x : ℝ) * (y : ℝ)) ^ 4) ^ m *
                ((2 * (x : ℝ) + (y : ℝ)) ^ (m + m) +
                  (2 * (x : ℝ) - (y : ℝ)) ^ (m + m)) := by
                rw [← hc0m]
                have h3 : (c0 ^ 3 / ((x : ℝ) * (y : ℝ)) ^ 4) ^ m =
                    c0 ^ m * c0 ^ m * c0 ^ m /
                      ((x : ℝ) ^ (m + m) * (y : ℝ) ^ (m + m) * (((x : ℝ) * (y : ℝ)) ^ 2) ^ m) := by
                  rw [div_pow, ← pow_mul c0 3 m, ← pow_mul ((x : ℝ) * (y : ℝ)) 4 m,
                    ← pow_mul ((x : ℝ) * (y : ℝ)) 2 m]
                  have he1 : 3 * m = m + m + m := by omega
                  have he2 : 4 * m = (m + m) + 2 * m := by omega
                  rw [he1, pow_add, pow_add, he2, pow_add, mul_pow (x : ℝ) (y : ℝ)]
                rw [h3, div_pow]
                ring
      have hden_eq : (4 * (c0 / (y : ℝ) ^ 2) - c0 / (x : ℝ) ^ 2) ^ (m + m) =
          (c0 ^ 2 / ((x : ℝ) * (y : ℝ)) ^ 4) ^ m *
            ((2 * (x : ℝ) + (y : ℝ)) ^ (m + m) * (2 * (x : ℝ) - (y : ℝ)) ^ (m + m)) := by
        have h4 : 4 * (c0 / (y : ℝ) ^ 2) - c0 / (x : ℝ) ^ 2 =
            (c0 / ((x : ℝ) * (y : ℝ)) ^ 2) *
              ((2 * (x : ℝ) + (y : ℝ)) * (2 * (x : ℝ) - (y : ℝ))) := by
          field_simp
          ring
        rw [h4, mul_pow, mul_pow (2 * (x : ℝ) + (y : ℝ))]
        congr 1
        rw [← two_mul m, pow_mul, div_pow]
        congr 2
        ring
      rw [hsum, hnum_eq, hden_eq, coe_nzReal, coe_nzReal]
      have hp_ne : (2 * (x : ℝ) + (y : ℝ)) ^ (m + m) ≠ 0 := pow_ne_zero _ hplus
      have hm_ne : (2 * (x : ℝ) - (y : ℝ)) ^ (m + m) ≠ 0 := pow_ne_zero _ hminus
      have hfrac : (c0 ^ 3 / ((x : ℝ) * (y : ℝ)) ^ 4) ^ m /
          (c0 ^ 2 / ((x : ℝ) * (y : ℝ)) ^ 4) ^ m = c := by
        rw [← div_pow, div_div_div_cancel_right₀ (pow_ne_zero 4 (mul_ne_zero hxne hyne))]
        have hcc : c0 ^ 3 / c0 ^ 2 = c0 := by field_simp
        rw [hcc, hc0m]
      rw [mul_div_mul_comm, hfrac]
      field_simp
      ring
  · exact False.elim (hc rfl)
  · exact isReciprocalEqReal_const_div_pow hl hcpos

/-! ### Non-Archimedean Rational Powers, Difference Operator, and Functional Equation -/

/-- Rational power `b ^ (p / q)` in a field `B` equipped with an `l`-th root map `root : B → B`,
reducing directly to `b ^ (p / q)` whenever `q ∣ p` (so `l = 2` requires no root extraction). -/
@[expose] def nonarchRatPow {B : Type*} [Field B] (root : B → B) (b : B) (p q : ℕ) : B :=
  if q ∣ p then b ^ (p / q) else (root b) ^ p

theorem nonarchRatPow_def {B : Type*} [Field B] (root : B → B) (b : B) (p q : ℕ) :
    nonarchRatPow root b p q = if q ∣ p then b ^ (p / q) else (root b) ^ p :=
  rfl

@[simp]
theorem nonarchRatPow_of_dvd {B : Type*} [Field B] (root : B → B) (b : B) {p q : ℕ}
    (h : q ∣ p) : nonarchRatPow root b p q = b ^ (p / q) :=
  ite_eq_left h

theorem nonarchRatPow_self {B : Type*} [Field B] (root : B → B) (b : B) {l : ℕ}
    (hl : 0 < l) : nonarchRatPow root b l l = b := by
  rw [nonarchRatPow_of_dvd root b dvd_rfl, Nat.div_self hl, pow_one]

theorem nonarchRatPow_two_two {B : Type*} [Field B] (root : B → B) (b : B) :
    nonarchRatPow root b 2 2 = b :=
  nonarchRatPow_self root b (by norm_num)

theorem nonarchRatPow_eq_root_pow {B : Type*} [Field B] (root : B → B) {b : B} {l : ℕ}
    (hroot : (root b) ^ l = b) (p : ℕ) :
    nonarchRatPow root b p l = (root b) ^ p := by
  rw [nonarchRatPow_def]
  split_ifs with hdvd
  · rcases eq_or_ne l 0 with rfl | hl0
    · obtain ⟨k, rfl⟩ := hdvd
      simp
    · obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hl0), pow_mul, hroot]
  · rfl

/-- Difference operator `\Lambda(x, y)` on `Aˣ → B` for fields `A, B`. -/
@[expose] noncomputable def diffOpNonarch {A B : Type*} [Field A] [Field B]
    (l : ℕ) (root : B → B) (f : Aˣ → B) (x y : Aˣ) : B := by
  classical
  exact
    (if hplus : 2 * (x : A) + (y : A) = 0 then 0 else f (Units.mk0 (2 * x + y) hplus)) +
      (if hminus : 2 * (x : A) - (y : A) = 0 then 0 else f (Units.mk0 (2 * x - y) hminus)) -
      (2 * f x * f y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : B) ^ (l - k) * (Nat.choose l k : B) *
          nonarchRatPow root (f x) k l * nonarchRatPow root (f y) (l - k) l) /
        (4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l) ^ l

theorem diffOpNonarch_def {A B : Type*} [Field A] [Field B]
    (l : ℕ) (root : B → B) (f : Aˣ → B) (x y : Aˣ) :
    diffOpNonarch l root f x y = by
      classical
      exact
        (if hplus : 2 * (x : A) + (y : A) = 0 then 0 else f (Units.mk0 (2 * x + y) hplus)) +
          (if hminus : 2 * (x : A) - (y : A) = 0 then 0 else f (Units.mk0 (2 * x - y) hminus)) -
          (2 * f x * f y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
            (2 : B) ^ (l - k) * (Nat.choose l k : B) *
              nonarchRatPow root (f x) k l * nonarchRatPow root (f y) (l - k) l) /
            (4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l) ^ l := by
  classical
  unfold diffOpNonarch
  simp only

theorem diffOpNonarch_eq_of_ne {A B : Type*} [Field A] [Field B]
    (l : ℕ) (root : B → B) (f : Aˣ → B) {x y : Aˣ}
    (hplus : 2 * (x : A) + (y : A) ≠ 0) (hminus : 2 * (x : A) - (y : A) ≠ 0) :
    diffOpNonarch l root f x y =
      f (Units.mk0 (2 * x + y) hplus) + f (Units.mk0 (2 * x - y) hminus) -
        (2 * f x * f y * ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : B) ^ (l - k) * (Nat.choose l k : B) *
            nonarchRatPow root (f x) k l * nonarchRatPow root (f y) (l - k) l) /
          (4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l) ^ l := by
  classical
  unfold diffOpNonarch
  rw [dite_eq_right hplus, dite_eq_right hminus]

/-- Non-Archimedean generalized reciprocal functional equation of order `l` for `f : Aˣ → B` on
its non-singular domain. -/
@[expose] def IsReciprocalEqNonarch {A B : Type*} [Field A] [Field B]
    (l : ℕ) (root : B → B) (f : Aˣ → B) : Prop :=
  ∀ x y : Aˣ,
    2 * (x : A) + (y : A) ≠ 0 →
    2 * (x : A) - (y : A) ≠ 0 →
    4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
    diffOpNonarch l root f x y = 0

theorem isReciprocalEqNonarch_def {A B : Type*} [Field A] [Field B]
    (l : ℕ) (root : B → B) (f : Aˣ → B) :
    IsReciprocalEqNonarch l root f ↔
      ∀ x y : Aˣ,
        2 * (x : A) + (y : A) ≠ 0 →
        2 * (x : A) - (y : A) ≠ 0 →
        4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
        diffOpNonarch l root f x y = 0 :=
  Iff.rfl

/-- Diagonal evaluation `\Lambda(x, x) = f(3x) - 3^(-l) * f(x)` over fields `A, B`. -/
theorem diffOpNonarch_self {A B : Type*} [Field A] [Field B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0) {l : ℕ} (hl : 0 < l)
    (root : B → B) (f : Aˣ → B) {x : Aˣ}
    (hfx : f x ≠ 0) (hroot : (root (f x)) ^ l = f x) :
    diffOpNonarch l root f x x =
      f (Units.mk0 (3 : A) h3A * x) - (1 / (3 : B) ^ l) * f x := by
  have hp : 2 * (x : A) + (x : A) ≠ 0 := by
    have : 2 * (x : A) + (x : A) = 3 * (x : A) := by ring
    rw [this]
    exact mul_ne_zero h3A x.ne_zero
  have hm : 2 * (x : A) - (x : A) ≠ 0 := by
    have : 2 * (x : A) - (x : A) = (x : A) := by ring
    rw [this]
    exact x.ne_zero
  have hnzp : Units.mk0 (2 * (x : A) + (x : A)) hp = Units.mk0 (3 : A) h3A * x := by
    ext
    simp
    ring
  have hnzm : Units.mk0 (2 * (x : A) - (x : A)) hm = x := by
    ext
    simp
    ring
  rw [diffOpNonarch_eq_of_ne l root f hp hm, hnzp, hnzm]
  set b := root (f x)
  have hb0 : b ≠ 0 := fun hb ↦ hfx (by rw [← hroot, hb, zero_pow hl.ne'])
  have hsum : ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : B) ^ (l - k) * (Nat.choose l k : B) *
        nonarchRatPow root (f x) k l * nonarchRatPow root (f x) (l - k) l =
      ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : B) ^ (l - k) * (Nat.choose l k : B) * b ^ k * b ^ (l - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nonarchRatPow_eq_root_pow root hroot k, nonarchRatPow_eq_root_pow root hroot (l - k)]
  rw [hsum, nonarchRatPow_eq_root_pow root hroot 2]
  have hker := rationalRecip_self_eq h3B l hb0
  have h1 : (4 * root (f x) ^ 2 - root (f x) ^ 2) ^ l = (4 * b ^ 2 - b ^ 2) ^ l := rfl
  have h2 : f x = b ^ l := hroot.symm
  rw [h1, h2, hker]
  ring

/-- Quadratic reciprocal solutions `f(x) = c / x ^ 2` satisfy `IsReciprocalEqNonarch 2`
for every `c : B` and any `root : B → B`. -/
theorem isReciprocalEqNonarch_const_div_sq {B : Type*} [Field B] (root : B → B) (c : B) :
    IsReciprocalEqNonarch 2 root (fun x : Bˣ ↦ c / (x : B) ^ 2) := by
  rw [isReciprocalEqNonarch_def]
  intro x y hplus hminus hden
  rw [diffOpNonarch_eq_of_ne 2 root _ hplus hminus]
  have heven : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [heven, Finset.sum_pair (by decide)]
  have hsub20 : 2 - 0 = 2 := rfl
  rw [hsub20, Nat.sub_self]
  simp only [nonarchRatPow_of_dvd root _ (by decide : 2 ∣ 0),
    nonarchRatPow_of_dvd root _ (by decide : 2 ∣ 2),
    Nat.zero_div, Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Units.val_mk0]
  have hxne : (x : B) ≠ 0 := x.ne_zero
  have hyne : (y : B) ≠ 0 := y.ne_zero
  have hden' : 4 * (c / (y : B) ^ 2) - c / (x : B) ^ 2 ≠ 0 := by
    simpa only [nonarchRatPow_two_two] using hden
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hden'
  have h4 : 4 * (c / (y : B) ^ 2) - c / (x : B) ^ 2 =
      c * (2 * (x : B) + (y : B)) * (2 * (x : B) - (y : B)) / ((x : B) ^ 2 * (y : B) ^ 2) := by
    field_simp
    ring
  rw [h4]
  field_simp
  ring

/-! ### Non-Degenerate Piecewise Quadratic Witness on `ℝˣ` -/

/-- Explicit positive non-reciprocal function `f(x) = 1/x^2` (`|x| < 1`), `1/8` (`|x| ≥ 1`)
on `ℝˣ` with globally non-vanishing denominator whose difference operator vanishes for
`|x|, |y| < 1/3`. -/
@[expose] noncomputable def piecewiseQuadWitness (x : ℝˣ) : ℝ :=
  if |(x : ℝ)| < 1 then 1 / (x : ℝ) ^ 2 else 1 / 8

theorem piecewiseQuadWitness_def (x : ℝˣ) :
    piecewiseQuadWitness x = if |(x : ℝ)| < 1 then 1 / (x : ℝ) ^ 2 else 1 / 8 :=
  rfl

theorem piecewiseQuadWitness_pos (x : ℝˣ) : 0 < piecewiseQuadWitness x := by
  rw [piecewiseQuadWitness_def]
  split_ifs
  · exact div_pos one_pos (sq_pos_of_ne_zero x.ne_zero)
  · norm_num

theorem piecewiseQuadWitness_le_one_of_ge {x : ℝˣ} (hx : 1 ≤ |(x : ℝ)|) :
    1 / (x : ℝ) ^ 2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_ne_zero x.ne_zero), ← sq_abs (x : ℝ)]
  nlinarith [abs_nonneg (x : ℝ)]

theorem piecewiseQuadWitness_den_ne_zero {x y : ℝˣ}
    (hplus : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hminus : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    4 * realRatPow (piecewiseQuadWitness y) 2 2 -
      realRatPow (piecewiseQuadWitness x) 2 2 ≠ 0 := by
  rw [realRatPow_two_two, realRatPow_two_two, piecewiseQuadWitness_def, piecewiseQuadWitness_def]
  split_ifs with hy hx
  · have h4 : 4 * (1 / (y : ℝ) ^ 2) - 1 / (x : ℝ) ^ 2 =
        ((2 * (x : ℝ) + (y : ℝ)) * (2 * (x : ℝ) - (y : ℝ))) /
          ((x : ℝ) ^ 2 * (y : ℝ) ^ 2) := by
      have hxne : (x : ℝ) ≠ 0 := x.ne_zero
      have hyne : (y : ℝ) ≠ 0 := y.ne_zero
      field_simp
      ring
    rw [h4]
    exact div_ne_zero (mul_ne_zero hplus hminus)
      (mul_ne_zero (sq_pos_of_ne_zero x.ne_zero).ne' (sq_pos_of_ne_zero y.ne_zero).ne')
  · have h1 : (1 : ℝ) < 1 / (y : ℝ) ^ 2 :=
      one_lt_one_div (sq_pos_of_ne_zero y.ne_zero)
        (by rw [← sq_abs (y : ℝ)]; nlinarith [abs_nonneg (y : ℝ)])
    linarith
  · have h1 : (1 : ℝ) < 1 / (x : ℝ) ^ 2 :=
      one_lt_one_div (sq_pos_of_ne_zero x.ne_zero)
        (by rw [← sq_abs (x : ℝ)]; nlinarith [abs_nonneg (x : ℝ)])
    linarith
  · norm_num

theorem not_isReciprocalEqReal_piecewiseQuadWitness :
    ¬ IsReciprocalEqReal 2 piecewiseQuadWitness := by
  intro h
  have h1 := h 1 1 (by norm_num) (by norm_num)
    (piecewiseQuadWitness_den_ne_zero (x := 1) (y := 1) (by norm_num) (by norm_num))
  rw [diffOpReal_eq_of_ne 2 piecewiseQuadWitness (by norm_num) (by norm_num)] at h1
  have heven : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [heven, Finset.sum_pair (by decide)] at h1
  simp only [realRatPow_two_two, realRatPow_zero_left _ (by decide : 0 < 2)] at h1
  have hv1 : piecewiseQuadWitness 1 = 1 / 8 := by
    rw [piecewiseQuadWitness_def]
    simp
  have hv3 : piecewiseQuadWitness (nzReal (2 * ((1 : ℝˣ) : ℝ) + ((1 : ℝˣ) : ℝ)) (by norm_num)) =
      1 / 8 := by
    rw [piecewiseQuadWitness_def]
    split_ifs with hlt
    · norm_num at hlt
    · rfl
  have hv1m : piecewiseQuadWitness (nzReal (2 * ((1 : ℝˣ) : ℝ) - ((1 : ℝˣ) : ℝ)) (by norm_num)) =
      1 / 8 := by
    rw [piecewiseQuadWitness_def]
    split_ifs with hlt
    · norm_num at hlt
    · rfl
  rw [hv3, hv1m, hv1] at h1
  norm_num at h1

theorem diffOpReal_piecewiseQuadWitness_eq_zero_of_lt {x y : ℝˣ}
    (hx : |(x : ℝ)| < 1 / 3) (hy : |(y : ℝ)| < 1 / 3)
    (hplus : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hminus : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal 2 piecewiseQuadWitness x y = 0 := by
  rw [diffOpReal_eq_of_ne 2 piecewiseQuadWitness hplus hminus]
  have heven : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [heven, Finset.sum_pair (by decide)]
  have hsub20 : 2 - 0 = 2 := rfl
  rw [hsub20, Nat.sub_self]
  have hx1 : |(x : ℝ)| < 1 := by linarith
  have hy1 : |(y : ℝ)| < 1 := by linarith
  have hp1 : |(nzReal (2 * (x : ℝ) + (y : ℝ)) hplus : ℝ)| < 1 := by
    simp only [coe_nzReal]
    calc
      |2 * (x : ℝ) + (y : ℝ)| ≤ |2 * (x : ℝ)| + |(y : ℝ)| := abs_add_le _ _
      _ = 2 * |(x : ℝ)| + |(y : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ < 2 * (1 / 3) + 1 / 3 := by linarith
      _ = 1 := by norm_num
  have hm1 : |(nzReal (2 * (x : ℝ) - (y : ℝ)) hminus : ℝ)| < 1 := by
    simp only [coe_nzReal]
    calc
      |2 * (x : ℝ) - (y : ℝ)| ≤ |2 * (x : ℝ)| + |(y : ℝ)| := abs_sub _ _
      _ = 2 * |(x : ℝ)| + |(y : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ < 2 * (1 / 3) + 1 / 3 := by linarith
      _ = 1 := by norm_num
  simp only [piecewiseQuadWitness_def]
  rw [ite_eq_left hx1, ite_eq_left hy1, ite_eq_left hp1, ite_eq_left hm1]
  simp only [realRatPow_two_two, realRatPow_zero_left _ (by decide : 0 < 2),
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul,
    coe_nzReal]
  have hxne : (x : ℝ) ≠ 0 := x.ne_zero
  have hyne : (y : ℝ) ≠ 0 := y.ne_zero
  have h4 : 4 * (1 / (y : ℝ) ^ 2) - 1 / (x : ℝ) ^ 2 =
      ((2 * (x : ℝ) + (y : ℝ)) * (2 * (x : ℝ) - (y : ℝ))) / ((x : ℝ) ^ 2 * (y : ℝ) ^ 2) := by
    field_simp
    ring
  rw [h4]
  field_simp
  ring

/-- Continuity of `t ↦ realRatPow t p l` on all of `ℝ` when `¬ 4 ∣ l` and `Even p ∨ Odd l`. -/
theorem continuousAt_realRatPow_of_not_four_dvd {p l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (hpl : Even p ∨ Odd l) (u : ℝ) :
    ContinuousAt (fun t ↦ realRatPow t p l) u := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hodd_q : Odd (l / Nat.gcd p l) := odd_div_gcd_of_not_four_dvd h4 hpl
    by_cases hp' : Even (p / Nat.gcd p l)
    · have hev : (fun t ↦ realRatPow t p l) =ᶠ[nhds u]
          fun t ↦ (-t) ^ ((p : ℝ) / (l : ℝ)) := by
        filter_upwards [eventually_lt_nhds hu_neg] with t ht
        have hnt : ¬ 0 ≤ t := not_le.mpr ht
        rw [realRatPow_def]
        dsimp only
        rw [ite_eq_right hnt, ite_eq_left hodd_q, ite_eq_left hp']
      exact (ContinuousAt.rpow continuousAt_id.neg continuousAt_const
        (Or.inl (neg_pos.mpr hu_neg).ne')).congr hev.symm
    · have hev : (fun t ↦ realRatPow t p l) =ᶠ[nhds u]
          fun t ↦ -((-t) ^ ((p : ℝ) / (l : ℝ))) := by
        filter_upwards [eventually_lt_nhds hu_neg] with t ht
        have hnt : ¬ 0 ≤ t := not_le.mpr ht
        rw [realRatPow_def]
        dsimp only
        rw [ite_eq_right hnt, ite_eq_left hodd_q, ite_eq_right hp']
      exact (ContinuousAt.rpow continuousAt_id.neg continuousAt_const
        (Or.inl (neg_pos.mpr hu_neg).ne')).neg.congr hev.symm
  · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · have heq : (fun t ↦ realRatPow t 0 l) = fun _ ↦ 1 := by
        ext t
        exact realRatPow_zero_left t hl
      rw [heq]
      exact continuousAt_const
    · have h0 : realRatPow 0 p l = 0 := by
        rw [realRatPow_of_nonneg le_rfl]
        exact Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hp_pos.ne')
          (Nat.cast_ne_zero.mpr hl.ne'))
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      set r : ℝ := (p : ℝ) / (l : ℝ)
      have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hl)
      have hbound : ∀ t : ℝ, ‖realRatPow t p l‖ ≤ |t| ^ r := by
        intro t
        rw [Real.norm_eq_abs]
        by_cases ht : 0 ≤ t
        · rw [realRatPow_of_nonneg ht, abs_of_nonneg ht,
            abs_of_nonneg (Real.rpow_nonneg ht r)]
        · have ht_neg : t < 0 := lt_of_not_ge ht
          have habs : |t| = -t := abs_of_neg ht_neg
          rw [realRatPow_def]
          dsimp only
          rw [ite_eq_right ht]
          split_ifs with hodd heven
          · rw [habs, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht_neg.le) r)]
          · rw [abs_neg, habs, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht_neg.le) r)]
          · rw [abs_zero]
            exact Real.rpow_nonneg (abs_nonneg t) r
      have htend : Filter.Tendsto (fun t : ℝ ↦ |t| ^ r) (nhds 0) (nhds 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ r) 0 :=
          ContinuousAt.rpow continuous_abs.continuousAt continuousAt_const (Or.inr hr_pos)
        simpa [Real.zero_rpow hr_pos.ne'] using hcont.tendsto
      exact squeeze_zero (fun t ↦ norm_nonneg _) hbound htend
  · exact continuousAt_realRatPow_of_pos hu_pos p l

/-- Diagonal evaluation `\Lambda(x, x) = f(3x) - 3^(-l) * f(x)` for arbitrary `f : ℝˣ → ℝ`
whenever `¬ 4 ∣ l` (`l ≥ 1`). -/
theorem diffOpReal_self_of_not_four_dvd {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (f : ℝˣ → ℝ) (x : ℝˣ) :
    diffOpReal l f x x = f (nzReal 3 (by norm_num) * x) - (1 / (3 : ℝ) ^ l) * f x := by
  by_cases hfx : 0 < f x
  · exact diffOpReal_self_of_pos hl f hfx
  have hp : 2 * (x : ℝ) + (x : ℝ) ≠ 0 := by
    have : 2 * (x : ℝ) + (x : ℝ) = 3 * (x : ℝ) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) x.ne_zero
  have hm : 2 * (x : ℝ) - (x : ℝ) ≠ 0 := by
    have : 2 * (x : ℝ) - (x : ℝ) = (x : ℝ) := by ring
    rw [this]
    exact x.ne_zero
  have hnzp : nzReal (2 * (x : ℝ) + (x : ℝ)) hp = nzReal 3 (by norm_num) * x := by
    ext
    simp
    ring
  have hnzm : nzReal (2 * (x : ℝ) - (x : ℝ)) hm = x := by
    ext
    simp
    ring
  rcases lt_trichotomy (f x) 0 with hneg | hzero | hpos
  · by_cases hl_odd : Odd l
    · set b : ℝ := -((-f x) ^ (1 / (l : ℝ)))
      have hb_neg : b < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hneg) _)
      have hbl : b ^ l = f x := by
        rw [hl_odd.neg_pow ((-f x) ^ (1 / (l : ℝ))),
          ← Real.rpow_natCast ((-f x) ^ (1 / (l : ℝ))) l, ← Real.rpow_mul (by linarith)]
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
        simp [hl0]
      have hpow : ∀ p : ℕ, realRatPow (f x) p l = b ^ p := by
        intro p
        rw [← hbl]
        exact realRatPow_pow_of_not_four_dvd hl h4 (Or.inr hl_odd)
      rw [diffOpReal_eq_of_ne l f hp hm, hnzp, hnzm]
      have hsum : ∑ k ∈ (Finset.range (l + 1)).filter Even,
          (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
            realRatPow (f x) k l * realRatPow (f x) (l - k) l =
          ∑ k ∈ (Finset.range (l + 1)).filter Even,
            (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * b ^ k * b ^ (l - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hpow k, hpow (l - k)]
      rw [hsum, hpow 2, ← hbl, rationalRecip_self_eq (K := ℝ) (by norm_num) l hb_neg.ne]
      ring
    · have hl_even : Even l := Nat.not_odd_iff_even.mp hl_odd
      obtain ⟨m, rfl⟩ := hl_even
      have hm_pos : 0 < m := by omega
      have hm_odd : Odd m := by
        by_contra hme
        rw [Nat.not_odd_iff_even] at hme
        obtain ⟨k, rfl⟩ := hme
        exact h4 ⟨k, by ring⟩
      set b : ℝ := -((-f x) ^ (1 / (m : ℝ)))
      have hb_neg : b < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hneg) _)
      have hbm : b ^ m = f x := by
        rw [hm_odd.neg_pow ((-f x) ^ (1 / (m : ℝ))),
          ← Real.rpow_natCast ((-f x) ^ (1 / (m : ℝ))) m, ← Real.rpow_mul (by linarith)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        simp [hm0]
      have hrat_even : ∀ (u : ℝ) (j : ℕ),
          realRatPow u (2 * j) (m + m) = realRatPow u j m := by
        intro u j
        have hg2 : Nat.gcd (2 * j) (2 * m) = 2 * Nat.gcd j m := Nat.gcd_mul_left 2 j m
        have hp2 : (2 * j) / Nat.gcd (2 * j) (m + m) = j / Nat.gcd j m := by
          rw [← two_mul m, hg2, Nat.mul_div_mul_left j (Nat.gcd j m) (by norm_num)]
        have hq2 : (m + m) / Nat.gcd (2 * j) (m + m) = m / Nat.gcd j m := by
          rw [← two_mul m, hg2, Nat.mul_div_mul_left m (Nat.gcd j m) (by norm_num)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hexp : ((2 * j : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = (j : ℝ) / (m : ℝ) := by
          push_cast
          field_simp
          ring
        simp only [realRatPow_def, hp2, hq2, hexp]
      have hpow_m : ∀ j : ℕ, realRatPow (f x) (2 * j) (m + m) = b ^ j := by
        intro j
        rw [hrat_even, ← hbm]
        exact realRatPow_pow_of_not_four_dvd hm_pos
          (fun ⟨k, hk⟩ ↦ (Nat.not_even_iff_odd.mpr hm_odd) ⟨2 * k, by omega⟩) (Or.inr hm_odd)
      rw [diffOpReal_eq_of_ne (m + m) f hp hm, hnzp, hnzm]
      have h2x : realRatPow (f x) 2 (m + m) = b := by simpa using hpow_m 1
      have hsum : ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
          (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) *
            realRatPow (f x) k (m + m) * realRatPow (f x) (m + m - k) (m + m) =
          f x * ∑ k ∈ (Finset.range (m + m + 1)).filter Even,
            (2 : ℝ) ^ (m + m - k) * (Nat.choose (m + m) k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have hlt : k < m + m + 1 := hk.1
        obtain ⟨j, rfl⟩ := hk.2
        have hj_le : j ≤ m := by omega
        have hsub2 : m + m - 2 * j = 2 * (m - j) := by omega
        rw [← two_mul j, hpow_m j, hsub2, hpow_m (m - j)]
        have hbj : b ^ j * b ^ (m - j) = f x := by
          rw [← pow_add, Nat.add_sub_cancel' hj_le, hbm]
        calc
          (2 : ℝ) ^ (2 * (m - j)) * (Nat.choose (m + m) (2 * j) : ℝ) * b ^ j * b ^ (m - j)
              = (b ^ j * b ^ (m - j)) *
                  ((2 : ℝ) ^ (2 * (m - j)) * (Nat.choose (m + m) (2 * j) : ℝ)) := by ring
          _ = f x * ((2 : ℝ) ^ (2 * (m - j)) * (Nat.choose (m + m) (2 * j) : ℝ)) := by rw [hbj]
      rw [h2x, hsum, sum_even_choose_two_pow_div (K := ℝ) (by norm_num) (m + m)]
      have hden : (4 * b - b) ^ (m + m) = (3 : ℝ) ^ (m + m) * (f x) ^ 2 := by
        have h3b : 4 * b - b = 3 * b := by ring
        rw [h3b, mul_pow, ← two_mul m, pow_mul' b 2 m, hbm]
      rw [hden]
      have hfx_ne : f x ≠ 0 := hneg.ne
      have h3_ne : (3 : ℝ) ^ (m + m) ≠ 0 := by positivity
      field_simp
      ring
  · rw [diffOpReal_eq_of_ne l f hp hm, hnzp, hnzm, hzero]
    simp
  · exact False.elim (hfx hpos)

end Papers.arxiv_2206_03561


