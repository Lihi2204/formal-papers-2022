module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poo-Sung Park, "Multiplicative functions
   commutable with binary quadratic forms $x^2 \pm xy + y^2$", arXiv:2202.10653,
   https://arxiv.org/abs/2202.10653. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Definitions and Quadratic Form Preliminaries for `x^2 ± xy + y^2`

This module develops the arithmetic function definitions and elementary binary quadratic form
lemmas used in the classification of complex-valued multiplicative functions commuting with
`x^2 + xy + y^2` and `x^2 - xy + y^2` (Poo-Sung Park, `arXiv:2202.10653v1`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2202_10653.nonDvdIndicator`: the arithmetic function `f_p : ArithmeticFunction ℂ`
  sending multiples of `p` to `0` and non-multiples of `p` to `1`, together with its evaluation,
  multiplicativity, distinctness, and prime-injectivity lemmas.
* `Papers.arxiv_2202_10653.mul_le_sq_add_sq`, `Papers.arxiv_2202_10653.sq_add_sq_sub_mul_pos`,
  `Papers.arxiv_2202_10653.intCast_sq_add_sq_sub_mul`,
  `Papers.arxiv_2202_10653.complexCast_sq_add_sq_sub_mul`: non-truncation and cast lemmas for
  `x ^ 2 + y ^ 2 - x * y` on `ℕ`.
* `Papers.arxiv_2202_10653.dvd_sq_add_sq_sub_mul_iff_of_prime_modEq_two`: for a prime
  `p ≡ 2 [MOD 3]`, `p` divides `x ^ 2 + y ^ 2 - x * y` if and only if `p ∣ x` and `p ∣ y`.
* `Papers.arxiv_2202_10653.exists_pos_sq_add_sq_sub_mul_eq_prime_iff`: a prime `p` is represented
  as `x ^ 2 + y ^ 2 - x * y` with `0 < x` and `0 < y` if and only if `¬ p ≡ 2 [MOD 3]`.

## Source correspondence

* Definition of `f_p` in Theorem 2.2(3) (`main.tex`, lines 231–239): `nonDvdIndicator`.
* Inertness / divisibility property for `p ≡ 2 (mod 3)` (`main.tex`, line 246):
  `dvd_sq_add_sq_sub_mul_iff_of_prime_modEq_two`.
* Representation criterion for primes by `x^2 - xy + y^2` (`main.tex`, lines 246, 330):
  `exists_pos_sq_add_sq_sub_mul_eq_prime_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_10653

/-! ### Non-multiple indicator arithmetic function -/

/-- The arithmetic function sending multiples of `p` to `0` and non-multiples of `p` to `1`. -/
def nonDvdIndicator (p : ℕ) : ArithmeticFunction ℂ where
  toFun n := if p ∣ n then 0 else 1
  map_zero' := ite_eq_left (dvd_zero p)

/-- Function-level unfolding of `nonDvdIndicator`. -/
lemma nonDvdIndicator_def (p : ℕ) :
    (nonDvdIndicator p : ℕ → ℂ) = fun n ↦ if p ∣ n then 0 else 1 := by
  ext n
  rfl

/-- Pointwise evaluation of `nonDvdIndicator`. -/
@[simp, grind =]
lemma nonDvdIndicator_apply (p n : ℕ) :
    nonDvdIndicator p n = if p ∣ n then 0 else 1 :=
  congrFun (nonDvdIndicator_def p) n

/-- `nonDvdIndicator p` vanishes on multiples of `p`. -/
lemma nonDvdIndicator_of_dvd {p n : ℕ} (h : p ∣ n) : nonDvdIndicator p n = 0 := by
  rw [nonDvdIndicator_apply, ite_eq_left h]

/-- `nonDvdIndicator p` takes the value `1` on integers not divisible by `p`. -/
lemma nonDvdIndicator_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : nonDvdIndicator p n = 1 := by
  rw [nonDvdIndicator_apply, ite_eq_right h]

/-- When `p` is prime, `nonDvdIndicator p` is completely multiplicative on all pairs of naturals. -/
lemma nonDvdIndicator_mul_of_prime {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    nonDvdIndicator p (m * n) = nonDvdIndicator p m * nonDvdIndicator p n := by
  simp only [nonDvdIndicator_apply, hp.dvd_mul]
  by_cases hm : p ∣ m <;> by_cases hn : p ∣ n <;> simp [hm, hn]

/-- When `p` is prime, `nonDvdIndicator p` is a multiplicative arithmetic function. -/
theorem isMultiplicative_nonDvdIndicator {p : ℕ} (hp : p.Prime) :
    (nonDvdIndicator p).IsMultiplicative :=
  ⟨nonDvdIndicator_of_not_dvd hp.not_dvd_one, fun _ ↦ nonDvdIndicator_mul_of_prime hp _ _⟩

/-- The complex-valued identity arithmetic function and constant-`1` function `ζ` are distinct. -/
lemma id_ne_zeta_complex :
    (ArithmeticFunction.id : ArithmeticFunction ℂ) ≠
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  intro h
  have h2 := DFunLike.congr_fun h 2
  norm_num [ArithmeticFunction.zeta_apply] at h2

/-- The complex-valued identity arithmetic function differs from `nonDvdIndicator p` for every
`p`. -/
lemma id_ne_nonDvdIndicator (p : ℕ) :
    (ArithmeticFunction.id : ArithmeticFunction ℂ) ≠ nonDvdIndicator p := by
  intro h
  have h2 := DFunLike.congr_fun h 2
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply, Nat.cast_ofNat,
    nonDvdIndicator_apply] at h2
  split_ifs at h2 <;> norm_num at h2

/-- For nonzero `p`, the constant-`1` arithmetic function `ζ` differs from `nonDvdIndicator p`. -/
lemma zeta_ne_nonDvdIndicator_of_ne_zero {p : ℕ} (hp : p ≠ 0) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ≠ nonDvdIndicator p := by
  intro h
  have hp_eval := DFunLike.congr_fun h p
  simp [ArithmeticFunction.zeta_apply_ne hp] at hp_eval

/-- On primes, `nonDvdIndicator` is injective. -/
lemma nonDvdIndicator_inj_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    nonDvdIndicator p = nonDvdIndicator q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hq_eval := DFunLike.congr_fun h q
  simp only [nonDvdIndicator_apply, dvd_refl, ↓reduceIte] at hq_eval
  by_cases hpq : p ∣ q
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  · simp [hpq] at hq_eval

/-! ### Non-truncating guards and casts for `x^2 - xy + y^2` -/

/-- For all natural numbers `x` and `y`, `x * y ≤ x ^ 2 + y ^ 2`. -/
lemma mul_le_sq_add_sq (x y : ℕ) : x * y ≤ x ^ 2 + y ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

/-- The quadratic form `x ^ 2 + y ^ 2 - x * y` is strictly positive whenever `0 < x` or `0 < y`. -/
lemma sq_add_sq_sub_mul_pos {x y : ℕ} (hx : 0 < x ∨ 0 < y) :
    0 < x ^ 2 + y ^ 2 - x * y := by
  apply Nat.sub_pos_of_lt
  zify
  rcases hx with hx | hy <;> nlinarith [sq_nonneg ((x : ℤ) - y)]

/-- Casting `x ^ 2 + y ^ 2 - x * y` from `ℕ` to `ℤ` produces `x ^ 2 - x * y + y ^ 2`. -/
@[simp]
lemma intCast_sq_add_sq_sub_mul (x y : ℕ) :
    ((x ^ 2 + y ^ 2 - x * y : ℕ) : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 := by
  rw [Nat.cast_sub (mul_le_sq_add_sq x y)]
  push_cast
  ring

/-- Casting `x ^ 2 + y ^ 2 - x * y` from `ℕ` to `ℂ` produces `x ^ 2 - x * y + y ^ 2`. -/
@[simp]
lemma complexCast_sq_add_sq_sub_mul (x y : ℕ) :
    ((x ^ 2 + y ^ 2 - x * y : ℕ) : ℂ) = (x : ℂ) ^ 2 - (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2 := by
  rw [Nat.cast_sub (mul_le_sq_add_sq x y)]
  push_cast
  ring

/-! ### Divisibility and prime representation for `x^2 - xy + y^2` -/

/-- If `p` is a prime congruent to `2` modulo `3`, then `p` divides `x ^ 2 + y ^ 2 - x * y` if and
only if `p` divides both `x` and `y`. -/
theorem dvd_sq_add_sq_sub_mul_iff_of_prime_modEq_two {p x y : ℕ} (hp : p.Prime)
    (hp3 : p ≡ 2 [MOD 3]) :
    p ∣ (x ^ 2 + y ^ 2 - x * y) ↔ p ∣ x ∧ p ∣ y := by
  refine ⟨fun hdvd ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have h0 : (x : ZMod p) ^ 2 - (x : ZMod p) * (y : ZMod p) + (y : ZMod p) ^ 2 = 0 := by
      have hz : ((x ^ 2 + y ^ 2 - x * y : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub (mul_le_sq_add_sq x y)] at hz
      push_cast at hz
      linear_combination hz
    have hy0 : (y : ZMod p) = 0 := by
      by_contra hy
      let u : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹
      have hu_eq : u ^ 2 - u + 1 = 0 := by
        have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy
        apply mul_right_cancel₀ hy2
        have hmul : u * (y : ZMod p) = (x : ZMod p) := inv_mul_cancel_right₀ hy (x : ZMod p)
        calc
          (u ^ 2 - u + 1) * (y : ZMod p) ^ 2
              = (u * (y : ZMod p)) ^ 2 - (u * (y : ZMod p)) * (y : ZMod p) + (y : ZMod p) ^ 2 := by
                ring
          _ = (x : ZMod p) ^ 2 - (x : ZMod p) * (y : ZMod p) + (y : ZMod p) ^ 2 := by rw [hmul]
          _ = 0 := h0
          _ = 0 * (y : ZMod p) ^ 2 := by ring
      have hu_ne : u ≠ 0 := by
        intro hu0
        rw [hu0] at hu_eq
        norm_num at hu_eq
      have hu3 : u ^ 3 = -1 := by linear_combination (u + 1) * hu_eq
      have hp_mod : p % 3 = 2 := hp3
      have hp_two : 2 ≤ p := hp.two_le
      have hp_decomp : p - 1 = 3 * (p / 3) + 1 := by omega
      have hflt : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
      rw [hp_decomp, pow_add, pow_mul, pow_one, hu3] at hflt
      have hu2 : u ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) hflt
        rw [mul_pow, ← pow_mul, mul_comm (p / 3) 2, pow_mul] at hsq
        simpa using hsq
      have h3 : ((3 : ℕ) : ZMod p) = 0 := by
        change (3 : ZMod p) = 0
        linear_combination (u + 2) * hu_eq - (u + 1) * hu2
      have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      have hle3 : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
      interval_cases p <;> omega
    have hx0 : (x : ZMod p) = 0 := by
      rw [hy0] at h0
      have hx_sq : (x : ZMod p) ^ 2 = 0 := by linear_combination h0
      exact sq_eq_zero_iff.mp hx_sq
    exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx0, (ZMod.natCast_eq_zero_iff y p).mp hy0⟩
  · rw [← Int.natCast_dvd_natCast, intCast_sq_add_sq_sub_mul]
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    refine ⟨(p : ℤ) * ((a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2), ?_⟩
    push_cast
    ring

/-- For a prime `p ≡ 1 (mod 3)`, there exists a natural number `r` solving `r ^ 2 - r + 1 ≡ 0`
in `ZMod p`. -/
private lemma exists_root_sq_sub_add_one_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp1 : p % 3 = 1) :
    ∃ r : ℕ, (r : ZMod p) ^ 2 - (r : ZMod p) + 1 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_two : 2 ≤ p := hp.two_le
  have hp_ge7 : 7 ≤ p := by
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let k : ℕ := (p - 1) / 3
  have hk_mul : k * 3 = p - 1 := by
    dsimp [k]
    omega
  let w : (ZMod p)ˣ := g ^ k
  have hw3 : w ^ 3 = 1 := by
    rw [← pow_mul, hk_mul, ← hord, pow_orderOf_eq_one]
  have hw_ne : w ≠ 1 := by
    intro hw1
    have hdvd : orderOf g ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hw1
    rw [hord] at hdvd
    have hk_pos : 0 < k := by dsimp [k]; omega
    have hle : p - 1 ≤ k := Nat.le_of_dvd hk_pos hdvd
    dsimp [k] at hle
    omega
  have hw_val_ne : (w : ZMod p) - 1 ≠ 0 := by
    refine sub_ne_zero.mpr (fun h ↦ hw_ne ?_)
    exact Units.ext h
  have hw_cubic : ((w : ZMod p) - 1) * ((w : ZMod p) ^ 2 + (w : ZMod p) + 1) = 0 := by
    calc
      ((w : ZMod p) - 1) * ((w : ZMod p) ^ 2 + (w : ZMod p) + 1)
          = (w : ZMod p) ^ 3 - 1 := by ring
      _ = ((w ^ 3 : (ZMod p)ˣ) : ZMod p) - 1 := by norm_cast
      _ = 1 - 1 := by rw [hw3, Units.val_one]
      _ = 0 := sub_self 1
  have hw_quad : (w : ZMod p) ^ 2 + (w : ZMod p) + 1 = 0 :=
    (mul_eq_zero.mp hw_cubic).resolve_left hw_val_ne
  let z : ZMod p := -(w : ZMod p)
  refine ⟨z.val, ?_⟩
  rw [ZMod.natCast_zmod_val]
  change (-(w : ZMod p)) ^ 2 - -(w : ZMod p) + 1 = 0
  linear_combination hw_quad

/-- A prime `p` is represented as `x ^ 2 + y ^ 2 - x * y` for positive integers `x, y` if and only
if `p` is not congruent to `2` modulo `3`. -/
theorem exists_pos_sq_add_sq_sub_mul_eq_prime_iff {p : ℕ} (hp : p.Prime) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 - x * y = p) ↔ ¬ p ≡ 2 [MOD 3] := by
  refine ⟨fun ⟨x, y, hx, hy, hxy⟩ hp3 ↦ ?_, fun hp3 ↦ ?_⟩
  · have hdvd : p ∣ x ∧ p ∣ y :=
      (dvd_sq_add_sq_sub_mul_iff_of_prime_modEq_two hp hp3).mp ⟨1, by omega⟩
    rcases hdvd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha : 0 < a := Nat.pos_of_mul_pos_left hx
    have hpos : 0 < a ^ 2 + b ^ 2 - a * b := sq_add_sq_sub_mul_pos (Or.inl ha)
    have hcast : ((p * a) ^ 2 + (p * b) ^ 2 - (p * a) * (p * b) : ℕ) = (p : ℤ) := by
      exact_mod_cast hxy
    rw [intCast_sq_add_sq_sub_mul] at hcast
    have hfactor :
        (p * a : ℕ) ^ 2 - ((p * a : ℕ) : ℤ) * (p * b : ℕ) + (p * b : ℕ) ^ 2 =
          (p : ℤ) ^ 2 * ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ) := by
      rw [intCast_sq_add_sq_sub_mul]
      push_cast
      ring
    have hp_two : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hq_one : (1 : ℤ) ≤ ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ) := by exact_mod_cast hpos
    nlinarith
  · have hmod : p % 3 = 0 ∨ p % 3 = 1 := by
      change ¬ p % 3 = 2 at hp3
      omega
    rcases hmod with hp0 | hp1
    · have hdvd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp0
      have hp_eq3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd3
      subst hp_eq3
      exact ⟨1, 2, by omega, by omega, by norm_num⟩
    · have : Fact p.Prime := ⟨hp⟩
      have hp_two : 2 ≤ p := hp.two_le
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd <;> omega
      have hp_ge7 : 7 ≤ p := by omega
      obtain ⟨r, hr⟩ := exists_root_sq_sub_add_one_of_prime_mod_three_eq_one hp hp1
      let s : ℕ := Nat.sqrt p
      have hs_ne : s * s ≠ p := by
        intro hsq
        have hs_dvd : s ∣ p := ⟨s, hsq.symm⟩
        rcases hp.eq_one_or_self_of_dvd s hs_dvd with hs1 | hsp
        · rw [hs1] at hsq
          omega
        · rw [hsp] at hsq
          nlinarith
      have hs_lt : s * s < p := lt_of_le_of_ne (Nat.sqrt_le p) hs_ne
      have hp_lt_succ : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
      let φ : Fin (s + 1) × Fin (s + 1) → ZMod p :=
        fun q ↦ (q.1.val : ZMod p) - (r : ZMod p) * (q.2.val : ZMod p)
      have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
        simpa [ZMod.card, Fintype.card_prod, Fintype.card_fin] using hp_lt_succ
      obtain ⟨q₁, q₂, hq_ne, hq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
      let u : ℤ := (q₁.1.val : ℤ) - (q₂.1.val : ℤ)
      let v : ℤ := (q₁.2.val : ℤ) - (q₂.2.val : ℤ)
      have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h
        push Not at h
        apply hq_ne
        dsimp [u, v] at h
        ext <;> omega
      have hu_le : -(s : ℤ) ≤ u ∧ u ≤ (s : ℤ) := by
        have h1 := q₁.1.isLt
        have h2 := q₂.1.isLt
        dsimp [u]
        omega
      have hv_le : -(s : ℤ) ≤ v ∧ v ≤ (s : ℤ) := by
        have h1 := q₁.2.isLt
        have h2 := q₂.2.isLt
        dsimp [v]
        omega
      have hform_pos : 0 < u ^ 2 - u * v + v ^ 2 := by
        rcases huv_ne with hu0 | hv0
        · have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
          nlinarith [sq_nonneg (u - v), sq_nonneg v]
        · have hsq : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
          nlinarith [sq_nonneg (u - v), sq_nonneg u]
      have hform_lt : u ^ 2 - u * v + v ^ 2 < 3 * (p : ℤ) := by
        have hlt_int : (s : ℤ) * (s : ℤ) < (p : ℤ) := by exact_mod_cast hs_lt
        have hs_sq_int : (s : ℤ) ^ 2 ≤ (p : ℤ) - 1 := by
          rw [sq]
          omega
        nlinarith [hu_le.1, hu_le.2, hv_le.1, hv_le.2]
      have hu_zmod : (u : ZMod p) = (r : ZMod p) * (v : ZMod p) := by
        have hsub : φ q₁ - φ q₂ = 0 := sub_eq_zero.mpr hq_eq
        dsimp [φ] at hsub
        have hcast :
            (u : ZMod p) - (r : ZMod p) * (v : ZMod p) = φ q₁ - φ q₂ := by
          dsimp [u, v, φ]
          push_cast
          ring
        linear_combination hcast + hsub
      have hdvd_form : (p : ℤ) ∣ u ^ 2 - u * v + v ^ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hu_zmod]
        calc
          ((r : ZMod p) * (v : ZMod p)) ^ 2 -
              (r : ZMod p) * (v : ZMod p) * (v : ZMod p) + (v : ZMod p) ^ 2
              = ((r : ZMod p) ^ 2 - (r : ZMod p) + 1) * (v : ZMod p) ^ 2 := by ring
          _ = 0 * (v : ZMod p) ^ 2 := by rw [hr]
          _ = 0 := zero_mul _
      rcases hdvd_form with ⟨m, hm⟩
      have hm_cases : m = 1 ∨ m = 2 := by
        have hp_pos : (0 : ℤ) < p := by omega
        have hm_pos : 0 < m := by nlinarith
        have hm_lt : m < 3 := by nlinarith
        omega
      have hm_eq1 : m = 1 := by
        rcases hm_cases with rfl | rfl
        · rfl
        · exfalso
          have hu_par : u = 2 * (u / 2) ∨ u = 2 * (u / 2) + 1 := by omega
          have hv_par : v = 2 * (v / 2) ∨ v = 2 * (v / 2) + 1 := by omega
          rcases hu_par with hu2 | hu2 <;> rcases hv_par with hv2 | hv2
          · rw [hu2, hv2] at hm
            have h4 : 2 * ((u / 2) ^ 2 - (u / 2) * (v / 2) + (v / 2) ^ 2) = (p : ℤ) := by
              linarith
            omega
          · rw [hu2, hv2] at hm
            have hodd :
                2 * (2 * (u / 2) ^ 2 - 2 * (u / 2) * (v / 2) - (u / 2) +
                  2 * (v / 2) ^ 2 + 2 * (v / 2)) + 1 = 2 * (p : ℤ) := by
              linarith
            omega
          · rw [hu2, hv2] at hm
            have hodd :
                2 * (2 * (u / 2) ^ 2 + 2 * (u / 2) - 2 * (u / 2) * (v / 2) - (v / 2) +
                  2 * (v / 2) ^ 2) + 1 = 2 * (p : ℤ) := by
              linarith
            omega
          · rw [hu2, hv2] at hm
            have hodd :
                2 * (2 * (u / 2) ^ 2 + (u / 2) - 2 * (u / 2) * (v / 2) + (v / 2) +
                  2 * (v / 2) ^ 2) + 1 = 2 * (p : ℤ) := by
              linarith
            omega
      rw [hm_eq1, mul_one] at hm
      let a : ℕ := u.natAbs
      let b : ℕ := v.natAbs
      have hu_ne0 : u ≠ 0 := by
        intro hu0
        have hb_sq : b * b = p := by
          have : (b : ℤ) * (b : ℤ) = (p : ℤ) := by
            have hb_abs : (b : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
            rw [hu0] at hm
            linarith
          exact_mod_cast this
        have hb_dvd : b ∣ p := ⟨b, hb_sq.symm⟩
        rcases hp.eq_one_or_self_of_dvd b hb_dvd with hb1 | hbp
        · rw [hb1] at hb_sq
          omega
        · rw [hbp] at hb_sq
          nlinarith
      have hv_ne0 : v ≠ 0 := by
        intro hv0
        have ha_sq : a * a = p := by
          have : (a : ℤ) * (a : ℤ) = (p : ℤ) := by
            have ha_abs : (a : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
            rw [hv0] at hm
            linarith
          exact_mod_cast this
        have ha_dvd : a ∣ p := ⟨a, ha_sq.symm⟩
        rcases hp.eq_one_or_self_of_dvd a ha_dvd with ha1 | hap
        · rw [ha1] at ha_sq
          omega
        · rw [hap] at ha_sq
          nlinarith
      have ha_pos : 0 < a := Int.natAbs_pos.mpr hu_ne0
      have hb_pos : 0 < b := Int.natAbs_pos.mpr hv_ne0
      have hu_abs : u = (a : ℤ) ∨ u = -(a : ℤ) := Int.natAbs_eq u
      have hv_abs : v = (b : ℤ) ∨ v = -(b : ℤ) := Int.natAbs_eq v
      rcases hu_abs with hu_sgn | hu_sgn <;> rcases hv_abs with hv_sgn | hv_sgn
      · refine ⟨a, b, ha_pos, hb_pos, ?_⟩
        rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul]
        rw [hu_sgn, hv_sgn] at hm
        linarith
      · refine ⟨a + b, b, by omega, hb_pos, ?_⟩
        rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul]
        push_cast
        rw [hu_sgn, hv_sgn] at hm
        linarith
      · refine ⟨a + b, b, by omega, hb_pos, ?_⟩
        rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul]
        push_cast
        rw [hu_sgn, hv_sgn] at hm
        linarith
      · refine ⟨a, b, ha_pos, hb_pos, ?_⟩
        rw [← Nat.cast_inj (R := ℤ), intCast_sq_add_sq_sub_mul]
        rw [hu_sgn, hv_sgn] at hm
        linarith

end Papers.arxiv_2202_10653
