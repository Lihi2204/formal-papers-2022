module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_38.ModCircuits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Prime-Power Digit Polynomials, CRT Polynomials, and Modular Program Combinators

This module provides the polynomial and modular-circuit infrastructure for Section 3 of
*Smaller ACC0 Circuits for Symmetric Functions*:

* **Proposition 17** (`proposition17_prime_pow_mod_poly`, `proposition17_mod2`,
  `proposition17_mod3`): prime-power digit-testing polynomials `primeDigitPoly q t n T` of degree
  at most `q ^ t - 1`.
* **Theorem 16** (`theorem16_emaj_mod6_poly`): exact-majority polynomials modulo `6` of degree
  at most `3 * √n`.
* General CRT exact-majority polynomials (`crtEmajPoly`) over an arbitrary finite set of distinct
  primes `Q`.
* Multilinear reduction on `{0, 1}^v` and composable `Program modSignature` combinators
  (`appendModProgram`, `addModLayer`, `rewireModProgram`, `weightedModLine`,
  `exists_concatModPrograms`, and block-partition helpers).
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Prime-Power Digit Polynomials (Proposition 17 & Theorem 16) -/

/-- Prime-power digit-testing polynomial `p_q(x) = 1 - ∏_{j < t} (1 - (c_j - e_{q^j}(x))^{q-1})`
over `ℤ`, where `c_j = (T / q ^ j) % q` is the `j`-th base-`q` digit of `T`. -/
@[expose] noncomputable def primeDigitPoly (q t n T : ℕ) : MvPolynomial (Fin n) ℤ :=
  1 - ∏ j ∈ Finset.range t,
    (1 - ((((T / q ^ j) % q : ℕ) : MvPolynomial (Fin n) ℤ) -
      MvPolynomial.esymm (Fin n) ℤ (q ^ j)) ^ (q - 1))

private lemma totalDegree_sub_le {σ : Type*} (a b : MvPolynomial σ ℤ) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add a (-b)).trans ?_
  have hneg : (-b).totalDegree ≤ b.totalDegree := by
    have := MvPolynomial.totalDegree_smul_le (-1 : ℤ) b
    simpa using this
  exact max_le_max le_rfl hneg

private lemma totalDegree_natCast_eq_zero {σ : Type*} (k : ℕ) :
    ((k : MvPolynomial σ ℤ)).totalDegree = 0 := by
  have : (k : MvPolynomial σ ℤ) = MvPolynomial.C (k : ℤ) := by simp
  rw [this, MvPolynomial.totalDegree_C]

private lemma totalDegree_esymm_le (n k : ℕ) :
    (MvPolynomial.esymm (Fin n) ℤ k).totalDegree ≤ k := by
  rw [MvPolynomial.esymm_eq_sum_subtype]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s _
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.1, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ).totalDegree
      ≤ ∑ _i ∈ s.1, 1 := Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_X i).le
    _ = #s.1 := by simp
    _ = k := s.2

/-- Degree bound for `primeDigitPoly`: `totalDegree ≤ q ^ t - 1`. -/
theorem totalDegree_primeDigitPoly_le {q : ℕ} (hq : 1 ≤ q) (t n T : ℕ) :
    (primeDigitPoly q t n T).totalDegree ≤ q ^ t - 1 := by
  unfold primeDigitPoly
  refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range t,
      ((1 - ((((T / q ^ j) % q : ℕ) : MvPolynomial (Fin n) ℤ) -
        MvPolynomial.esymm (Fin n) ℤ (q ^ j)) ^ (q - 1))).totalDegree ≤ (q - 1) * q ^ j := by
    intro j _
    refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    refine (totalDegree_sub_le _ _).trans (max_le ?_ (totalDegree_esymm_le n (q ^ j)))
    rw [totalDegree_natCast_eq_zero]; exact Nat.zero_le _
  refine (Finset.sum_le_sum hterm).trans ?_
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (q - 1) * q ^ j = q ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
      have h2 : (q - 1) * q ^ m + q ^ m = q ^ (m + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq, pow_succ']
      omega
  exact (hgeom t).le

theorem base_digits_eq_iff_mod_pow {q : ℕ} (hq : 2 ≤ q) (t a b : ℕ) :
    (∀ j < t, (a / q ^ j) % q = (b / q ^ j) % q) ↔ a % q ^ t = b % q ^ t := by
  induction t generalizing a b with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    have hq_pos : 0 < q := by omega
    have hpow : q ^ (t + 1) = q * q ^ t := pow_succ' q t
    constructor
    · intro h
      have h0 : a % q = b % q := by simpa using h 0 (Nat.zero_lt_succ t)
      have hrest : ∀ j < t, ((a / q) / q ^ j) % q = ((b / q) / q ^ j) % q := by
        intro j hj
        have hstep := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using hstep
      have hdiv : (a / q) % q ^ t = (b / q) % q ^ t := (ih (a / q) (b / q)).1 hrest
      rw [hpow, Nat.mod_mul, Nat.mod_mul, h0, hdiv]
    · intro h j hj
      rw [hpow, Nat.mod_mul, Nat.mod_mul] at h
      have h0 : a % q = b % q := by
        have := congrArg (· % q) h
        simpa [Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have hdiv : (a / q) % q ^ t = (b / q) % q ^ t := by
        have := congrArg (· / q) h
        rw [Nat.add_mul_div_left _ _ hq_pos, Nat.add_mul_div_left _ _ hq_pos,
          Nat.div_eq_of_lt (Nat.mod_lt a hq_pos), Nat.div_eq_of_lt (Nat.mod_lt b hq_pos),
          zero_add, zero_add] at this
        exact this
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := (ih (a / q) (b / q)).2 hdiv j (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using this

/-- Evaluation of `primeDigitPoly q t n T` in `ZMod q` on a binary vector `x`: equals `0` iff
`weight x ≡ T [MOD q ^ t]`, and `1` otherwise. -/
theorem eval_primeDigitPoly_zmod {q : ℕ} (hq : q.Prime) (t n T : ℕ) (x : BitString n) :
    ((MvPolynomial.eval (fun i => ((x i).toNat : ℤ)) (primeDigitPoly q t n T) : ℤ) : ZMod q) =
      if BitString.weight x % q ^ t = T % q ^ t then 0 else 1 := by
  have : Fact q.Prime := ⟨hq⟩
  unfold primeDigitPoly
  rw [map_sub, map_one, map_prod, Int.cast_sub, Int.cast_one, Int.cast_prod]
  have hfac : ∀ j ∈ Finset.range t,
      ((MvPolynomial.eval (fun i => ((x i).toNat : ℤ))
        (1 - ((((T / q ^ j) % q : ℕ) : MvPolynomial (Fin n) ℤ) -
          MvPolynomial.esymm (Fin n) ℤ (q ^ j)) ^ (q - 1)) : ℤ) : ZMod q) =
        if (BitString.weight x / q ^ j) % q = (T / q ^ j) % q then 1 else 0 := by
    intro j _
    rw [map_sub, map_one, map_pow, map_sub, map_natCast, eval_esymm_bool,
      Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hluc : (((BitString.weight x).choose (q ^ j) : ℕ) : ZMod q) =
        (((BitString.weight x / q ^ j) % q : ℕ) : ZMod q) := by
      rw [← ZMod.natCast_mod, theorem11_lucas_prime_pow hq]
    rw [hluc]
    by_cases hdig : (BitString.weight x / q ^ j) % q = (T / q ^ j) % q
    · simp only [hdig, ↓reduceIte, sub_self]
      rw [zero_pow (Nat.sub_ne_zero_of_lt hq.one_lt), sub_zero]
    · simp only [hdig, ↓reduceIte]
      have hne : (((T / q ^ j) % q : ℕ) : ZMod q) -
          (((BitString.weight x / q ^ j) % q : ℕ) : ZMod q) ≠ 0 := by
        intro hzero
        have heq : (((T / q ^ j) % q : ℕ) : ZMod q) =
            (((BitString.weight x / q ^ j) % q : ℕ) : ZMod q) := sub_eq_zero.mp hzero
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos)] at hval
        exact hdig hval.symm
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
  rw [Finset.prod_congr rfl hfac]
  by_cases hmod : BitString.weight x % q ^ t = T % q ^ t
  · simp only [hmod, ↓reduceIte]
    have hall := (base_digits_eq_iff_mod_pow hq.two_le t (BitString.weight x) T).2 hmod
    have hprod : ∏ j ∈ Finset.range t,
        (if (BitString.weight x / q ^ j) % q = (T / q ^ j) % q then (1 : ZMod q) else 0) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have h := hall j (Finset.mem_range.1 hj)
        simp [h]
    rw [hprod, sub_self]
  · simp only [hmod, ↓reduceIte]
    have hex : ∃ j < t, (BitString.weight x / q ^ j) % q ≠ (T / q ^ j) % q := by
      by_contra hall
      push Not at hall
      exact hmod ((base_digits_eq_iff_mod_pow hq.two_le t (BitString.weight x) T).1 hall)
    obtain ⟨j, hjt, hjne⟩ := hex
    have hprod : ∏ j ∈ Finset.range t,
        (if (BitString.weight x / q ^ j) % q = (T / q ^ j) % q then (1 : ZMod q) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hjt) (by simp [hjne])
    rw [hprod, sub_zero]

/-- **Proposition 17 (general prime `q`)**: For every prime `q`, `t`, `n`, `T`, and binary vector
`a : BitString n`, `primeDigitPoly q t n T` evaluates to `0` or `1` modulo `q`, and vanishes
modulo `q` iff `weight a ≡ T [MOD q ^ t]` (equivalently, their last `t` base-`q` digits agree). -/
theorem proposition17_prime_pow_mod_poly {q : ℕ} (hq : q.Prime) (t n T : ℕ) (a : BitString n) :
    (MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly q t n T) % (q : ℤ) = 0 ∨
      MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly q t n T) % (q : ℤ) = 1) ∧
    (MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly q t n T) % (q : ℤ) = 0 ↔
      BitString.weight a ≡ T [MOD q ^ t]) := by
  have : Fact q.Prime := ⟨hq⟩
  have hev := eval_primeDigitPoly_zmod hq t n T a
  have h0_iff : ∀ z : ℤ, ((z : ZMod q) = 0) ↔ z % (q : ℤ) = 0 := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  have h1_iff : ∀ z : ℤ, ((z : ZMod q) = 1) → z % (q : ℤ) = 1 := fun z hz => by
    have hdvd : (q : ℤ) ∣ (z - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 1) q).1 (by
      rw [Int.cast_sub, Int.cast_one, hz, sub_self])
    obtain ⟨k, hk⟩ := hdvd
    have hz1 : z = 1 + (q : ℤ) * k := by linarith
    rw [hz1, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hq.one_lt)]
  constructor
  · by_cases h : BitString.weight a % q ^ t = T % q ^ t
    · left; rw [← h0_iff, hev]; simp [h]
    · right; exact h1_iff _ (by rw [hev]; simp [h])
  · rw [← h0_iff, hev, Nat.ModEq]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h10 => absurd h10 one_ne_zero, fun hh => absurd hh h⟩

/-- **Proposition 17 (modulo 2 specialization)**: `p₂(a) ≡ 0 (mod 2)` iff the last `s` binary
digits of `weight a` and `T` agree. -/
theorem proposition17_mod2 (s n T : ℕ) (a : BitString n) :
    MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly 2 s n T) % 2 = 0 ↔
      ∀ j < s, (BitString.weight a / 2 ^ j) % 2 = (T / 2 ^ j) % 2 := by
  have h := (proposition17_prime_pow_mod_poly Nat.prime_two s n T a).2
  rw [Nat.ModEq, ← base_digits_eq_iff_mod_pow le_rfl] at h
  simpa using h

/-- **Proposition 17 (modulo 3 specialization)**: `p₃(a) ∈ {0, 1} (mod 3)`, and
`p₃(a) ≡ 0 (mod 3)` iff the last `t` ternary digits of `weight a` and `T` agree. -/
theorem proposition17_mod3 (t n T : ℕ) (a : BitString n) :
    (MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly 3 t n T) % 3 = 0 ∨
      MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly 3 t n T) % 3 = 1) ∧
    (MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly 3 t n T) % 3 = 0 ↔
      ∀ j < t, (BitString.weight a / 3 ^ j) % 3 = (T / 3 ^ j) % 3) := by
  have h := proposition17_prime_pow_mod_poly Nat.prime_three t n T a
  refine ⟨by simpa using h.1, ?_⟩
  have h2 := h.2
  rw [Nat.ModEq, ← base_digits_eq_iff_mod_pow (by omega)] at h2
  simpa using h2

/-- **Theorem 16**: For every `n : ℕ` and `T ≤ n`, there exists a multivariate polynomial
`P : MvPolynomial (Fin n) ℤ` of total degree at most `3 * √n` such that for all `a : BitString n`,
`P(a) ≡ 0 (mod 6)` iff `weight a = T`. -/
theorem theorem16_emaj_mod6_poly (n T : ℕ) (hT : T ≤ n) :
    ∃ P : MvPolynomial (Fin n) ℤ,
      P.totalDegree ≤ 3 * Nat.sqrt n ∧
      ∀ a : BitString n,
        MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) P % 6 = 0 ↔ BitString.weight a = T := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, by simp, fun a => ?_⟩
    have hwa : BitString.weight a = 0 := by
      have hle : BitString.weight a ≤ 0 := by simpa using BitString.weight_le a
      omega
    simp [hwa, show T = 0 by omega]
  have hsq_pos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 (Nat.pos_of_ne_zero hn0)
  set s := Nat.log 2 (Nat.sqrt n) + 1
  set t := Nat.log 3 (Nat.sqrt n) + 1
  have h2_gt : Nat.sqrt n < 2 ^ s := Nat.lt_pow_succ_log_self (by omega) _
  have h2_le : 2 ^ s ≤ 2 * Nat.sqrt n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h3_gt : Nat.sqrt n < 3 ^ t := Nat.lt_pow_succ_log_self (by omega) _
  have h3_le : 3 ^ t ≤ 3 * Nat.sqrt n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 (by omega))
  have hprod_gt : n < 2 ^ s * 3 ^ t := by
    calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      _ ≤ 2 ^ s * 3 ^ t := Nat.mul_le_mul h2_gt h3_gt
  refine ⟨3 * primeDigitPoly 2 s n T + 2 * primeDigitPoly 3 t n T, ?_, fun a => ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h3 : (3 : MvPolynomial (Fin n) ℤ).totalDegree = 0 := by
        simpa using MvPolynomial.totalDegree_C (3 : ℤ) (σ := Fin n)
      rw [h3, zero_add]
      have hd := totalDegree_primeDigitPoly_le (q := 2) (by omega) s n T
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h2 : (2 : MvPolynomial (Fin n) ℤ).totalDegree = 0 := by
        simpa using MvPolynomial.totalDegree_C (2 : ℤ) (σ := Fin n)
      rw [h2, zero_add]
      have hd := totalDegree_primeDigitPoly_le (q := 3) (by omega) t n T
      omega
  · set v2 := MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly 2 s n T)
    set v3 := MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly 3 t n T)
    have hev : MvPolynomial.eval (fun i => ((a i).toNat : ℤ))
        (3 * primeDigitPoly 2 s n T + 2 * primeDigitPoly 3 t n T) = 3 * v2 + 2 * v3 := by
      simp [v2, v3]
    rw [hev, ← Int.dvd_iff_emod_eq_zero]
    have h6_iff : (6 : ℤ) ∣ (3 * v2 + 2 * v3) ↔ (2 : ℤ) ∣ v2 ∧ (3 : ℤ) ∣ v3 := by
      constructor
      · intro h6
        have h2 : (2 : ℤ) ∣ (3 * v2 + 2 * v3) := dvd_trans ⟨3, by norm_num⟩ h6
        have h3 : (3 : ℤ) ∣ (3 * v2 + 2 * v3) := dvd_trans ⟨2, by norm_num⟩ h6
        have h2v : (2 : ℤ) ∣ 3 * v2 := by
          have := dvd_sub h2 (dvd_mul_right 2 v3); simpa using this
        have h3v : (3 : ℤ) ∣ 2 * v3 := by
          have := dvd_sub h3 (dvd_mul_right 3 v2); simpa using this
        exact ⟨by omega, by omega⟩
      · rintro ⟨⟨k2, hk2⟩, ⟨k3, hk3⟩⟩
        exact ⟨k2 + k3, by linarith⟩
    have hv2_iff : v2 % 2 = 0 ↔ BitString.weight a ≡ T [MOD 2 ^ s] := by
      simpa [v2] using (proposition17_prime_pow_mod_poly Nat.prime_two s n T a).2
    have hv3_iff : v3 % 3 = 0 ↔ BitString.weight a ≡ T [MOD 3 ^ t] := by
      simpa [v3] using (proposition17_prime_pow_mod_poly Nat.prime_three t n T a).2
    rw [h6_iff, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, hv2_iff, hv3_iff]
    have hwa_le : BitString.weight a ≤ n := by simpa using BitString.weight_le a
    constructor
    · rintro ⟨h2m, h3m⟩
      have hcop : Nat.Coprime (2 ^ s) (3 ^ t) := (by decide : Nat.Coprime 2 3).pow s t
      have hcrt : BitString.weight a ≡ T [MOD 2 ^ s * 3 ^ t] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h2m, h3m⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcrt
      exact hcrt
    · intro hwt; rw [hwt]; exact ⟨rfl, rfl⟩

/-! ### General CRT Exact-Majority Polynomial -/

/-- General CRT exact-majority polynomial over a finite set of distinct primes `Q` with prime-power
exponents `exp : ℕ → ℕ`: vanishes modulo `∏ q ∈ Q, q` iff `weight a = T` (when
`n < ∏ q ∈ Q, q ^ exp q`). -/
@[expose] noncomputable def crtEmajPoly (Q : Finset ℕ) (exp : ℕ → ℕ) (n T : ℕ) :
    MvPolynomial (Fin n) ℤ :=
  let m' := ∏ q ∈ Q, q
  ∑ q ∈ Q, ((m' / q : ℕ) : MvPolynomial (Fin n) ℤ) * primeDigitPoly q (exp q) n T

theorem totalDegree_crtEmajPoly_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (exp : ℕ → ℕ) (n T : ℕ) :
    (crtEmajPoly Q exp n T).totalDegree ≤ Q.sup (fun q => q ^ exp q - 1) := by
  unfold crtEmajPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro q hq
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [totalDegree_natCast_eq_zero, zero_add]
  exact (totalDegree_primeDigitPoly_le (hQ q hq).one_lt.le (exp q) n T).trans
    (Finset.le_sup (f := fun q => q ^ exp q - 1) hq)

private lemma nat_modEq_prod_prime_pow_iff (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (exp : ℕ → ℕ) (a b : ℕ) :
    a ≡ b [MOD ∏ q ∈ Q, q ^ exp q] ↔ ∀ q ∈ Q, a ≡ b [MOD q ^ exp q] := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hQ p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hQ q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    have hcop : Nat.Coprime (p ^ exp p) (∏ q ∈ s, q ^ exp q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact ((Nat.coprime_primes hp_prime (hs_prime q hq)).2 hne).pow _ _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih hs_prime]
    simp

private lemma int_dvd_prod_primes_iff (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (z : ℤ) :
    ((∏ q ∈ Q, q : ℕ) : ℤ) ∣ z ↔ ∀ q ∈ Q, (q : ℤ) ∣ z := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hQ p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hQ q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.cast_mul]
    have hcop_nat : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hs_prime q hq)).2 (fun heq => hp (heq ▸ hq))
    have hcop_int : IsCoprime (p : ℤ) ((∏ q ∈ s, q : ℕ) : ℤ) := by
      exact_mod_cast hcop_nat.isCoprime
    have hmul_iff : ((p : ℤ) * ((∏ q ∈ s, q : ℕ) : ℤ) ∣ z) ↔
        (p : ℤ) ∣ z ∧ ((∏ q ∈ s, q : ℕ) : ℤ) ∣ z :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ => hcop_int.mul_dvd h1 h2⟩
    rw [hmul_iff, ih hs_prime]
    simp

theorem eval_crtEmajPoly_mod_eq_zero_iff (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (exp : ℕ → ℕ) (n T : ℕ) (hT : T ≤ n) (hprod : n < ∏ q ∈ Q, q ^ exp q) (a : BitString n) :
    MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (crtEmajPoly Q exp n T) %
        ((∏ q ∈ Q, q : ℕ) : ℤ) = 0 ↔ BitString.weight a = T := by
  classical
  set m' := ∏ q ∈ Q, q
  rw [← Int.dvd_iff_emod_eq_zero, int_dvd_prod_primes_iff Q hQ]
  have hq_iff : ∀ q ∈ Q,
      (q : ℤ) ∣ MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (crtEmajPoly Q exp n T) ↔
        BitString.weight a ≡ T [MOD q ^ exp q] := by
    intro q hq
    have hq_prime := hQ q hq
    have hval : MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (crtEmajPoly Q exp n T) =
        ∑ r ∈ Q, ((m' / r : ℕ) : ℤ) *
          MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly r (exp r) n T) := by
      simp [crtEmajPoly, m']
    rw [hval, ← Finset.add_sum_erase _ _ hq]
    have hrest : (q : ℤ) ∣ ∑ r ∈ Q.erase q, ((m' / r : ℕ) : ℤ) *
        MvPolynomial.eval (fun i => ((a i).toNat : ℤ)) (primeDigitPoly r (exp r) n T) := by
      refine Finset.dvd_sum fun r hr => ?_
      have hrQ : r ∈ Q := Finset.mem_of_mem_erase hr
      have hrne : r ≠ q := Finset.ne_of_mem_erase hr
      have hqr : q ∣ m' / r := by
        have hm' : m' = r * ∏ s ∈ Q.erase r, s := (Finset.mul_prod_erase Q id hrQ).symm
        rw [hm', Nat.mul_div_cancel_left _ (hQ r hrQ).pos]
        exact Finset.dvd_prod_of_mem id (Finset.mem_erase.2 ⟨hrne.symm, hq⟩)
      exact dvd_mul_of_dvd_left (by exact_mod_cast hqr) _
    rw [dvd_add_left hrest]
    have hcop_q : Nat.Coprime q (m' / q) := by
      have hm' : m' = q * ∏ s ∈ Q.erase q, s := (Finset.mul_prod_erase Q id hq).symm
      rw [hm', Nat.mul_div_cancel_left _ hq_prime.pos]
      refine Nat.Coprime.prod_right fun s hs => ?_
      exact (Nat.coprime_primes hq_prime (hQ s (Finset.mem_of_mem_erase hs))).2
        (Finset.ne_of_mem_erase hs).symm
    have hcop_int : IsCoprime (q : ℤ) ((m' / q : ℕ) : ℤ) := by
      exact_mod_cast hcop_q.isCoprime
    have hdvd_iff : ∀ y : ℤ, ((q : ℤ) ∣ ((m' / q : ℕ) : ℤ) * y) ↔ (q : ℤ) ∣ y := fun y =>
      ⟨hcop_int.dvd_of_dvd_mul_left, fun hy => dvd_mul_of_dvd_right hy _⟩
    rw [hdvd_iff, Int.dvd_iff_emod_eq_zero,
      (proposition17_prime_pow_mod_poly hq_prime (exp q) n T a).2]
  constructor
  · intro hall
    have hcrt : BitString.weight a ≡ T [MOD ∏ q ∈ Q, q ^ exp q] :=
      (nat_modEq_prod_prime_pow_iff Q hQ exp _ _).2 (fun q hq => (hq_iff q hq).1 (hall q hq))
    have hwa_le : BitString.weight a ≤ n := by simpa using BitString.weight_le a
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcrt
    exact hcrt
  · intro hwt q hq
    exact (hq_iff q hq).2 (by rw [hwt])

/-! ### Multilinear Reduction and Modular Program Combinators -/

theorem card_powerset_le (v D : ℕ) :
    #((univ : Finset (Fin v)).powerset.filter (fun S => #S ≤ D)) ≤ (v + 1) ^ D := by
  have hsum_eq : #((univ : Finset (Fin v)).powerset.filter (fun S => #S ≤ D)) =
      ∑ k ∈ Finset.range (D + 1), v.choose k := by
    have hpart : (univ : Finset (Fin v)).powerset.filter (fun S => #S ≤ D) =
        (Finset.range (D + 1)).biUnion (fun k => (univ : Finset (Fin v)).powersetCard k) := by
      ext S
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
        mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨#S, h, rfl⟩, fun ⟨k, hk, heq⟩ => heq ▸ hk⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro S hS1 hS2
      exact hne ((mem_powersetCard.1 hS1).2.symm.trans (mem_powersetCard.1 hS2).2)
  rw [hsum_eq]
  clear hsum_eq
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hchoose : v.choose (D + 1) ≤ v * v.choose D := by
      have hmul := Nat.choose_succ_right_eq v D
      have hle : v.choose (D + 1) * (D + 1) ≤ v * v.choose D := by
        rw [hmul, mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.sub_le v D)
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos D)).trans hle
    have hmem : v.choose D ≤ ∑ k ∈ Finset.range (D + 1), v.choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self D))
    have hstep : ∑ k ∈ Finset.range (D + 1), v.choose k + v.choose (D + 1) ≤
        (∑ k ∈ Finset.range (D + 1), v.choose k) * (v + 1) := by
      have h1 : v.choose (D + 1) ≤ (∑ k ∈ Finset.range (D + 1), v.choose k) * v := by
        calc v.choose (D + 1) ≤ v * v.choose D := hchoose
          _ = v.choose D * v := mul_comm _ _
          _ ≤ (∑ k ∈ Finset.range (D + 1), v.choose k) * v := Nat.mul_le_mul_right v hmem
      linarith
    exact hstep.trans (Nat.mul_le_mul_right (v + 1) ih)

/-- Any multivariate polynomial `P : MvPolynomial (Fin v) ℤ` of total degree `≤ D` agrees on all
Boolean inputs `x : BitString v` with a linear combination of multilinear monomials of degree
at most `D`. -/
theorem exists_multilinear_rep {v D : ℕ} (P : MvPolynomial (Fin v) ℤ)
    (hdeg : P.totalDegree ≤ D) :
    ∃ coeff : Finset (Fin v) → ℤ,
      ∀ x : BitString v,
        MvPolynomial.eval (fun i => ((x i).toNat : ℤ)) P =
          ∑ S ∈ (univ : Finset (Fin v)).powerset.filter (fun S => #S ≤ D),
            coeff S * ∏ i ∈ S, ((x i).toNat : ℤ) := by
  classical
  refine ⟨fun S => ∑ s ∈ P.support.filter (fun s => s.support = S), P.coeff s, fun x => ?_⟩
  rw [MvPolynomial.eval_eq']
  have hmon : ∀ s : Fin v →₀ ℕ,
      ∏ i : Fin v, ((x i).toNat : ℤ) ^ s i = ∏ i ∈ s.support, ((x i).toNat : ℤ) := by
    intro s
    rw [← Finset.prod_subset (subset_univ s.support) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : s i ≠ 0 := Finsupp.mem_support_iff.1 hi
    cases x i <;> simp [zero_pow hne]
  simp_rw [hmon]
  have hmap : ∀ s ∈ P.support,
      s.support ∈ (univ : Finset (Fin v)).powerset.filter (fun S => #S ≤ D) := by
    intro s hs
    rw [mem_filter, mem_powerset]
    refine ⟨subset_univ _, ?_⟩
    have hcard : #s.support ≤ s.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc #s.support = ∑ _i ∈ s.support, 1 := by simp
        _ ≤ ∑ i ∈ s.support, s i :=
          Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
    exact hcard.trans ((MvPolynomial.le_totalDegree hs).trans hdeg)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(mem_filter.1 hs).2]

/-- Shift wire indices by `g₁` gates (leaving input wires unchanged). -/
@[expose] def shiftWire {n g₂ : ℕ} (g₁ : ℕ) : Wire n g₂ → Wire n (g₁ + g₂)
  | .input i => .input i
  | .gate j => .gate (Fin.natAdd g₁ j)

/-- Append `p₂` after `p₁` as independent sub-programs sharing the same `n` input wires. -/
@[expose] def appendModProgram {n g₁ : ℕ} (p₁ : Program modSignature n g₁) :
    {g₂ : ℕ} → Program modSignature n g₂ → Program modSignature n (g₁ + g₂)
  | _, .empty => p₁
  | _, .gate p₂ l => .gate (appendModProgram p₁ p₂) (l.mapWires (shiftWire g₁))

theorem shiftWire_castSucc {n g₁ g₂ : ℕ} (w : Wire n g₂) :
    shiftWire g₁ (w.castSucc) = (shiftWire g₁ w).castSucc := by
  cases w with
  | input i => rfl
  | gate j =>
    simp only [shiftWire, Wire.castSucc]
    congr 1

theorem appendModProgram_trace_left {n g₁ g₂ : ℕ}
    (p₁ : Program modSignature n g₁) (p₂ : Program modSignature n g₂) (x : BitString n) :
    ∀ w : Wire n g₁,
      (appendModProgram p₁ p₂).trace modInterpretation x (w.castAdd g₂) =
        p₁.trace modInterpretation x w := by
  induction p₂ with
  | empty =>
    intro w; cases w with | input _ => rfl | gate j => simp [appendModProgram, Wire.castAdd]
  | @gate g₂' p₂ l ih =>
    intro w
    have hcast : w.castAdd (g₂' + 1) = (w.castAdd g₂').castSucc := by cases w <;> rfl
    rw [hcast, appendModProgram, Program.trace_gate_castSucc, ih w]

theorem appendModProgram_trace_right {n g₁ g₂ : ℕ}
    (p₁ : Program modSignature n g₁) (p₂ : Program modSignature n g₂) (x : BitString n) :
    ∀ w : Wire n g₂,
      (appendModProgram p₁ p₂).trace modInterpretation x (shiftWire g₁ w) =
        p₂.trace modInterpretation x w := by
  induction p₂ with
  | empty =>
    intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | @gate g₂' p₂ l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : shiftWire (n := n) g₁ (Wire.gate (Fin.last g₂')) =
            Wire.gate (Fin.last (g₁ + g₂')) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast]
        refine (Program.eval_gate_last (appendModProgram p₁ p₂)
          (l.mapWires (shiftWire g₁)) modInterpretation x).trans ?_
        refine Eq.trans ?_ (Program.eval_gate_last p₂ l modInterpretation x).symm
        simp only [Line.eval, Line.mapWires, Function.comp_def]
        congr 1; funext a
        exact ih (l.wires a)
      · have hcs : shiftWire (n := n) g₁ (Wire.gate j'.castSucc) =
            (shiftWire g₁ (Wire.gate j')).castSucc := shiftWire_castSucc (Wire.gate j')
        rw [hcs, appendModProgram, Program.trace_gate_castSucc, ih (Wire.gate j')]
        exact (Program.trace_gate_castSucc p₂ l modInterpretation x (.gate j')).symm

theorem appendModProgram_wireDepths_right {n g₁ g₂ : ℕ}
    (p₁ : Program modSignature n g₁) (p₂ : Program modSignature n g₂) :
    ∀ w : Wire n g₂,
      (appendModProgram p₁ p₂).wireDepths (shiftWire g₁ w) = p₂.wireDepths w := by
  induction p₂ with
  | empty =>
    intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | @gate g₂' p₂ l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : shiftWire (n := n) g₁ (Wire.gate (Fin.last g₂')) =
            Wire.gate (Fin.last (g₁ + g₂')) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast]
        refine (Program.depths_gate_last (appendModProgram p₁ p₂)
          (l.mapWires (shiftWire g₁))).trans ?_
        refine Eq.trans ?_ (Program.depths_gate_last p₂ l).symm
        simp only [Line.depth, Line.mapWires, Function.comp_def]
        congr 1; congr 1; funext depth k; congr 1
        exact ih (l.wires k)
      · have hcs : shiftWire (n := n) g₁ (Wire.gate j'.castSucc) =
            (shiftWire g₁ (Wire.gate j')).castSucc := shiftWire_castSucc (Wire.gate j')
        rw [hcs, appendModProgram, Program.wireDepths_gate_castSucc, ih (Wire.gate j')]
        exact (Program.wireDepths_gate_castSucc p₂ l (.gate j')).symm

theorem appendModProgram_depth_le {n g₁ g₂ d : ℕ}
    (p₁ : Program modSignature n g₁) (p₂ : Program modSignature n g₂)
    (h1 : p₁.depth ≤ d) (h2 : p₂.depth ≤ d) :
    (appendModProgram p₁ p₂).depth ≤ d := by
  induction p₂ with
  | empty => exact h1
  | gate p₂ l ih =>
    rw [Program.depth_gate, max_le_iff] at h2
    rw [appendModProgram, Program.depth_gate, max_le_iff]
    refine ⟨ih h2.1, ?_⟩
    have hld : (l.mapWires (shiftWire g₁)).depth (appendModProgram p₁ p₂).wireDepths =
        l.depth p₂.wireDepths := by
      simp only [Line.depth, Line.mapWires, Function.comp_def]
      congr 1; congr 1; funext depth k; congr 1
      exact appendModProgram_wireDepths_right p₁ p₂ (l.wires k)
    rw [hld]
    exact h2.2

theorem appendModProgram_usesModulusDvd {n g₁ g₂ m : ℕ}
    (p₁ : Program modSignature n g₁) (p₂ : Program modSignature n g₂)
    (h1 : UsesModulusDvd p₁ m) (h2 : UsesModulusDvd p₂ m) :
    UsesModulusDvd (appendModProgram p₁ p₂) m := by
  induction p₂ with
  | empty => exact h1
  | gate p₂ l ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [appendModProgram, Line.mapWires] using h2 (Fin.last _)
    · simpa [appendModProgram] using ih (fun k => by simpa using h2 k.castSucc) j'

/-- Add `N` parallel lines (all wired into base program `p₀`) on top of `p₀`. -/
@[expose] def addModLayer {n g₀ N : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) : (k : ℕ) → k ≤ N → Program modSignature n (g₀ + k)
  | 0, _ => p₀
  | k + 1, hk =>
    .gate (addModLayer p₀ ls k (Nat.le_of_succ_le hk))
      ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k))

/-- `addModLayer` with `0` lines returns the base program. -/
@[simp] theorem addModLayer_zero {n g₀ N : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) (h : 0 ≤ N) :
    addModLayer p₀ ls 0 h = p₀ := rfl

/-- `addModLayer` with `k + 1` lines appends the `k`-th line mapped by `Wire.castAdd k`. -/
@[simp] theorem addModLayer_succ {n g₀ N : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) (k : ℕ) (hk : k + 1 ≤ N) :
    addModLayer p₀ ls (k + 1) hk =
      .gate (addModLayer p₀ ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k)) := rfl

theorem addModLayer_trace_base {n g₀ N : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) (k : ℕ) (hk : k ≤ N) (x : BitString n) (w : Wire n g₀) :
    (addModLayer p₀ ls k hk).trace modInterpretation x (w.castAdd k) =
      p₀.trace modInterpretation x w := by
  induction k with
  | zero => cases w <;> simp [addModLayer, Wire.castAdd]
  | succ k ih =>
    have hcast : w.castAdd (k + 1) = (w.castAdd k).castSucc := by cases w <;> rfl
    rw [hcast, addModLayer, Program.trace_gate_castSucc, ih (Nat.le_of_succ_le hk)]

theorem addModLayer_trace_new {n g₀ N : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) (k : ℕ) (hk : k ≤ N) (x : BitString n) (j : Fin k) :
    (addModLayer p₀ ls k hk).trace modInterpretation x (.gate (Fin.natAdd g₀ j)) =
      (ls ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).eval modInterpretation x
        (p₀.eval modInterpretation x) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have hlast : Fin.natAdd g₀ (Fin.last k) = Fin.last (g₀ + k) := by ext; simp [Fin.natAdd]
      rw [hlast]
      refine (Program.eval_gate_last (addModLayer p₀ ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k)) modInterpretation x).trans ?_
      simp only [Line.eval, Line.mapWires, Function.comp_def, Fin.val_last]
      congr 1; funext a
      exact addModLayer_trace_base p₀ ls k (Nat.le_of_succ_le hk) x ((ls ⟨k, hk⟩).wires a)
    · have hcs : (Wire.gate (Fin.natAdd g₀ j'.castSucc) : Wire n (g₀ + (k + 1))) =
          (Wire.gate (Fin.natAdd g₀ j')).castSucc :=
        congrArg Wire.gate (by ext; simp [Fin.natAdd])
      rw [hcs]
      refine (Program.trace_gate_castSucc (addModLayer p₀ ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k)) modInterpretation x
        (.gate (Fin.natAdd g₀ j'))).trans ?_
      exact ih (Nat.le_of_succ_le hk) j'

theorem addModLayer_depth_le {n g₀ N : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) (k : ℕ) (hk : k ≤ N) :
    (addModLayer p₀ ls k hk).depth ≤ p₀.depth + 1 := by
  induction k with
  | zero => exact Nat.le_succ _
  | succ k ih =>
    rw [addModLayer, Program.depth_gate, max_le_iff]
    refine ⟨ih (Nat.le_of_succ_le hk), (Line.depth_le_add_one_iff _ _).2 fun a => ?_⟩
    simp only [Line.mapWires, Function.comp_def]
    have hwd : ∀ (m : ℕ) (hm : m ≤ N) (w : Wire n g₀),
        (addModLayer p₀ ls m hm).wireDepths (w.castAdd m) = p₀.wireDepths w := by
      intro m hm w
      induction m with
      | zero => cases w <;> simp [addModLayer, Wire.castAdd]
      | succ m ihm =>
        have hcast : w.castAdd (m + 1) = (w.castAdd m).castSucc := by cases w <;> rfl
        rw [hcast, addModLayer, Program.wireDepths_gate_castSucc, ihm (Nat.le_of_succ_le hm)]
    rw [hwd k (Nat.le_of_succ_le hk)]
    exact Program.wireDepths_le_depth p₀ _

theorem addModLayer_usesModulusDvd {n g₀ N m : ℕ} (p₀ : Program modSignature n g₀)
    (ls : Fin N → Line modSignature n g₀) (k : ℕ) (hk : k ≤ N)
    (hp₀ : UsesModulusDvd p₀ m) (hls : ∀ i : Fin N, 0 < (ls i).op.modulus ∧ (ls i).op.modulus ∣ m) :
    UsesModulusDvd (addModLayer p₀ ls k hk) m := by
  induction k with
  | zero => exact hp₀
  | succ k ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [addModLayer, Line.mapWires] using hls ⟨k, hk⟩
    · simpa [addModLayer] using ih (Nat.le_of_succ_le hk) j'

/-- Rewire a program on `Fin v` along an input map `emb : Fin v → Fin n`. -/
@[expose] def mapInputWire {v n g : ℕ} (emb : Fin v → Fin n) : Wire v g → Wire n g
  | .input i => .input (emb i)
  | .gate j => .gate j

@[simp] theorem mapInputWire_input {v n g : ℕ} (emb : Fin v → Fin n) (i : Fin v) :
    mapInputWire (g := g) emb (.input i) = .input (emb i) := rfl

@[simp] theorem mapInputWire_gate {v n g : ℕ} (emb : Fin v → Fin n) (j : Fin g) :
    mapInputWire emb (.gate j) = .gate j := rfl

/-- Rewire every gate in a `modSignature` program along an input map `emb : Fin v → Fin n`. -/
@[expose] def rewireModProgram {v n : ℕ} (emb : Fin v → Fin n) :
    {g : ℕ} → Program modSignature v g → Program modSignature n g
  | _, .empty => .empty
  | _, .gate p l => .gate (rewireModProgram emb p) (l.mapWires (mapInputWire emb))

theorem rewireModProgram_trace {v n g : ℕ} (emb : Fin v → Fin n)
    (p : Program modSignature v g) (x : BitString n) :
    ∀ w : Wire v g,
      (rewireModProgram emb p).trace modInterpretation x (mapInputWire emb w) =
        p.trace modInterpretation (x ∘ emb) w := by
  induction p with
  | empty =>
    intro w; cases w with | input i => rfl | gate j => exact j.elim0
  | gate p l ih =>
    intro w
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [mapInputWire, rewireModProgram, Program.trace_gateWire, Program.gateFunction,
          Program.eval_gate_last, Line.eval, Line.mapWires, Function.comp_def]
        congr 1; funext a; exact ih (l.wires a)
      · simp only [mapInputWire, rewireModProgram]
        exact (Program.trace_gate_castSucc _ _ _ _ (.gate j')).trans
          ((ih (.gate j')).trans (Program.trace_gate_castSucc _ _ _ _ (.gate j')).symm)

theorem rewireModProgram_wireDepths {v n g : ℕ} (emb : Fin v → Fin n)
    (p : Program modSignature v g) :
    ∀ w : Wire v g, (rewireModProgram emb p).wireDepths (mapInputWire emb w) = p.wireDepths w := by
  induction p with
  | empty =>
    intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | gate p l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [mapInputWire, rewireModProgram, Program.wireDepths_gateWire,
          Program.depths_gate_last, Line.depth, Line.mapWires, Function.comp_def]
        congr 1; congr 1; funext depth k; congr 1
        exact ih (l.wires k)
      · simp only [mapInputWire, rewireModProgram]
        exact (Program.wireDepths_gate_castSucc _ _ (.gate j')).trans
          ((ih (.gate j')).trans (Program.wireDepths_gate_castSucc _ _ (.gate j')).symm)

theorem rewireModProgram_depth {v n g : ℕ} (emb : Fin v → Fin n)
    (p : Program modSignature v g) :
    (rewireModProgram emb p).depth = p.depth := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    simp only [rewireModProgram, Program.depth_gate, ih]
    congr 1
    simp only [Line.depth, Line.mapWires, Function.comp_def]
    congr 1; congr 1; funext depth k; congr 1
    exact rewireModProgram_wireDepths emb p (l.wires k)

theorem rewireModProgram_usesModulusDvd {v n g m : ℕ} (emb : Fin v → Fin n)
    (p : Program modSignature v g) (hp : UsesModulusDvd p m) :
    UsesModulusDvd (rewireModProgram emb p) m := by
  induction p with
  | empty => intro j; exact j.elim0
  | gate p l ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [rewireModProgram, Line.mapWires] using hp (Fin.last _)
    · simpa [rewireModProgram] using ih (fun k => by simpa using hp k.castSucc) j'

/-- Build a single modular gate line summing `(mult i)` copies of wire `w i` (plus `c0` constant
ones). -/
@[expose] noncomputable def weightedModLine {n g : ℕ} (modVal c0 : ℕ) {ι : Type} [Fintype ι]
    (mult : ι → ℕ) (w : ι → Wire n g) : Line modSignature n g :=
  let arity := ∑ i : ι, mult i
  let e : Fin arity ≃ Σ i : ι, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [arity])).symm
  ⟨⟨modVal, arity, c0⟩, fun pos => w (e pos).1⟩

@[simp] theorem weightedModLine_op {n g : ℕ} (modVal c0 : ℕ) {ι : Type} [Fintype ι]
    (mult : ι → ℕ) (w : ι → Wire n g) :
    (weightedModLine modVal c0 mult w).op = ⟨modVal, ∑ i : ι, mult i, c0⟩ := rfl

theorem weightedModLine_weight {n g : ℕ} (modVal c0 : ℕ) {ι : Type} [Fintype ι]
    (mult : ι → ℕ) (w : ι → Wire n g) (p : Program modSignature n g) (x : BitString n) :
    BitString.weight (fun pos =>
        p.trace modInterpretation x ((weightedModLine modVal c0 mult w).wires pos)) =
      ∑ i : ι, mult i * (p.trace modInterpretation x (w i)).toNat := by
  unfold weightedModLine
  dsimp only
  let arity := ∑ i : ι, mult i
  let e : Fin arity ≃ Σ i : ι, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [arity])).symm
  rw [BitString.weight_eq_sum_toNat]
  rw [Equiv.sum_comp e (fun pair : Σ i : ι, Fin (mult i) =>
    (p.trace modInterpretation x (w pair.1)).toNat)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Concatenate a finite family of modular programs into a single program of size `∑ j, sz j`,
preserving trace, depth, and divisibility of moduli. -/
theorem exists_concatModPrograms {n k : ℕ} (sz : Fin k → ℕ)
    (progs : (j : Fin k) → Program modSignature n (sz j)) :
    ∃ (P : Program modSignature n (∑ j : Fin k, sz j))
      (emb : (j : Fin k) → Wire n (sz j) → Wire n (∑ j : Fin k, sz j)),
      (∀ x j w, P.trace modInterpretation x (emb j w) = (progs j).trace modInterpretation x w) ∧
      (∀ d, (∀ j, (progs j).depth ≤ d) → P.depth ≤ d) ∧
      (∀ m, (∀ j, UsesModulusDvd (progs j) m) → UsesModulusDvd P m) := by
  induction k with
  | zero =>
    refine ⟨Program.empty, fun j => j.elim0, fun _ j => j.elim0, fun _ _ => Nat.zero_le _,
      fun _ _ g => g.elim0⟩
  | succ k ih =>
    obtain ⟨P0, emb0, htr0, hdep0, hmod0⟩ :=
      ih (fun j => sz j.castSucc) (fun j => progs j.castSucc)
    let S0 := ∑ j : Fin k, sz j.castSucc
    let S1 := sz (Fin.last k)
    have hsum : (∑ j : Fin (k + 1), sz j) = S0 + S1 := Fin.sum_univ_castSucc sz
    let P_app : Program modSignature n (S0 + S1) := appendModProgram P0 (progs (Fin.last k))
    have htr_app : ∀ x (j : Fin (k + 1)) (w : Wire n (sz j)),
        P_app.trace modInterpretation x
          (Fin.lastCases (motive := fun j => Wire n (sz j) → Wire n (S0 + S1))
            (fun w => shiftWire S0 w)
            (fun j' w => (emb0 j' w).castAdd S1) j w) =
          (progs j).trace modInterpretation x w := by
      intro x j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro w; simp only [Fin.lastCases_last]; exact appendModProgram_trace_right _ _ _ _
      · intro w; simp only [Fin.lastCases_castSucc]
        rw [appendModProgram_trace_left, htr0]
    have hdep_app : ∀ d, (∀ j, (progs j).depth ≤ d) → P_app.depth ≤ d := fun d hd =>
      appendModProgram_depth_le P0 (progs (Fin.last k))
        (hdep0 d fun j => hd j.castSucc) (hd (Fin.last k))
    have hmod_app : ∀ m, (∀ j, UsesModulusDvd (progs j) m) → UsesModulusDvd P_app m := fun m hm =>
      appendModProgram_usesModulusDvd P0 (progs (Fin.last k))
        (hmod0 m fun j => hm j.castSucc) (hm (Fin.last k))
    refine hsum.symm ▸ ⟨P_app,
      Fin.lastCases (motive := fun j => Wire n (sz j) → Wire n (S0 + S1))
        (fun w => shiftWire S0 w) (fun j' w => (emb0 j' w).castAdd S1),
      htr_app, hdep_app, hmod_app⟩

/-! ### Block Partition Helpers -/

/-- Partitioning `Fin n` into `t ≥ 1` disjoint blocks of size `≤ v = (n + t - 1) / t`. -/
@[expose] def blockSize (n t : ℕ) (j : Fin t) : ℕ :=
  let v := (n + t - 1) / t
  min v (n - j.val * v)

theorem blockSize_le {n t : ℕ} (j : Fin t) :
    blockSize n t j ≤ (n + t - 1) / t := Nat.min_le_left _ _

theorem blockIdx_lt {n t : ℕ} (j : Fin t) (i : Fin (blockSize n t j)) :
    j.val * ((n + t - 1) / t) + i.val < n := by
  have hi : i.val < n - j.val * ((n + t - 1) / t) :=
    lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
  omega

theorem sum_blockWeight {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (x : BitString n) :
    ∑ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
      x ⟨j.val * ((n + t - 1) / t) + i.val, blockIdx_lt j i⟩) = BitString.weight x := by
  let v := (n + t - 1) / t
  have hv_pos : 1 ≤ v := Nat.div_pos (by omega) ht
  have htv : n ≤ t * v := by
    have hmod := Nat.div_add_mod (n + t - 1) t
    have hlt := Nat.mod_lt (n + t - 1) (by omega : 0 < t)
    dsimp only [v]
    omega
  let toFin : (Σ j : Fin t, Fin (blockSize n t j)) → Fin n :=
    fun p => ⟨p.1.val * v + p.2.val, blockIdx_lt p.1 p.2⟩
  let fromFin : Fin n → Σ j : Fin t, Fin (blockSize n t j) := fun idx =>
    ⟨⟨idx.val / v, by
      rw [Nat.div_lt_iff_lt_mul hv_pos]
      exact lt_of_lt_of_le idx.isLt htv⟩,
     ⟨idx.val % v, by
      unfold blockSize
      refine lt_min (Nat.mod_lt _ hv_pos) ?_
      have hdiv := Nat.div_add_mod idx.val v
      have hlt := idx.isLt
      have hmul : idx.val / v * v + idx.val % v = idx.val := by
        simpa [mul_comm] using hdiv
      dsimp only [v] at hmul ⊢
      omega⟩⟩
  let e : (Σ j : Fin t, Fin (blockSize n t j)) ≃ Fin n :=
    { toFun := toFin
      invFun := fromFin
      left_inv := fun ⟨j, i⟩ => by
        have hiv : i.val < v := lt_of_lt_of_le i.isLt (blockSize_le j)
        have hdiv : (j.val * v + i.val) / v = j.val := by
          rw [mul_comm, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt hiv, add_zero]
        have hmod : (j.val * v + i.val) % v = i.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiv]
        refine Sigma.ext (Fin.ext hdiv) ?_
        exact (Fin.heq_ext_iff (by congr 1; exact Fin.ext hdiv)).2 hmod
      right_inv := fun idx => by
        ext; dsimp [toFin, fromFin]; simpa [mul_comm] using Nat.div_add_mod idx.val v }
  rw [BitString.weight_eq_sum_toNat, ← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BitString.weight_eq_sum_toNat]; rfl

theorem block_size_bound_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let t := max 1 (Nat.floor ((n : ℝ) ^ α))
    (t : ℝ) ≤ (n : ℝ) ^ α ∧
    (((n + t - 1) / t : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - α) := by
  set t := max 1 (Nat.floor ((n : ℝ) ^ α))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα0.le
  have ht_le : (t : ℝ) ≤ (n : ℝ) ^ α := by
    simp only [t]
    rcases le_total 1 (Nat.floor ((n : ℝ) ^ α)) with h | h
    · rw [max_eq_right h]; exact Nat.floor_le (by positivity)
    · rw [max_eq_left h]; exact_mod_cast hrpow_ge1
  have ht_ge : (n : ℝ) ^ α / 2 ≤ (t : ℝ) := by
    have h1 : (n : ℝ) ^ α < (Nat.floor ((n : ℝ) ^ α) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (Nat.floor ((n : ℝ) ^ α) : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left 1 _
    linarith
  have hdiv_le : (((n + t - 1) / t : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - α) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hnat : ((n + t - 1) / t : ℕ) * t ≤ n + t - 1 := Nat.div_mul_le_self _ _
    have hreal : (((n + t - 1) / t : ℕ) : ℝ) * (t : ℝ) ≤ (n : ℝ) + (t : ℝ) := by
      have h1 : (((n + t - 1) / t * t : ℕ) : ℝ) ≤ ((n + t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have h2 : ((n + t - 1 : ℕ) : ℝ) ≤ (n : ℝ) + (t : ℝ) := by
        have : n + t - 1 ≤ n + t := Nat.sub_le _ _
        exact_mod_cast this
      simpa [Nat.cast_mul] using h1.trans h2
    have hle1 : (((n + t - 1) / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) + 1 := by
      have hdiv := (le_div_iff₀ ht_pos).2 hreal
      rw [add_div, div_self ht_pos.ne'] at hdiv
      exact hdiv
    have hndivt : (n : ℝ) / (t : ℝ) ≤ 2 * (n : ℝ) ^ (1 - α) := by
      have hpow_mul : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α = (n : ℝ) := by
        rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      rw [div_le_iff₀ ht_pos]
      calc (n : ℝ) = 2 * (n : ℝ) ^ (1 - α) * ((n : ℝ) ^ α / 2) := by
            conv_lhs => rw [← hpow_mul]
            ring
        _ ≤ 2 * (n : ℝ) ^ (1 - α) * (t : ℝ) := by gcongr
    have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - α) := Real.one_le_rpow hn1 (by linarith)
    linarith
  exact ⟨ht_le, hdiv_le⟩

end Papers.lipics_itcs_2022_38
