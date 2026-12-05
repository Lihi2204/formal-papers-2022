module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2201_00310.Curve

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-Descent Lemmas and Order-4 Quotient Subgroup for `C_m`

Formalizes Section 5 of `arXiv:2201.00310v1`, proving that points on `C_m(ℚ)` whose double has
integer `x`-coordinate have integer `x`-coordinate congruent to `m (mod 2)`, that `[A_m]`,
`[B_m]`, and `[A_m + B_m]` are nonzero in `C_m(ℚ) / 2 C_m(ℚ)` under the respective congruence
hypotheses on `m` and primes `p, q` (`p, q ≠ 2` for `[A_m]` and `[A_m + B_m]`), and that
`{0, [A_m], [B_m], [A_m] + [B_m]}` forms a subgroup of order `4` in `C_m(ℚ) / 2 C_m(ℚ)` when
`m % 64 = 2`.

## Main declarations

* `Papers.arxiv_2201_00310.double_eq_some_int_mem_int_and_mod_two`: Lemma 5.1.
* `Papers.arxiv_2201_00310.pointA_notMem_two_nsmul`,
  `Papers.arxiv_2201_00310.mk_pointA_ne_zero`: Lemma 5.2.
* `Papers.arxiv_2201_00310.pointB_notMem_two_nsmul`,
  `Papers.arxiv_2201_00310.mk_pointB_ne_zero`: Lemma 5.3.
* `Papers.arxiv_2201_00310.pointA_add_pointB_notMem_two_nsmul`,
  `Papers.arxiv_2201_00310.mk_pointA_add_pointB_ne_zero`: Lemma 5.4.
* `Papers.arxiv_2201_00310.subgroup_order_four_quotient_two_nsmul`: the order-4 subgroup
  `{0, [A_m], [B_m], [A_m] + [B_m]}` in `C_m(ℚ) / 2 C_m(ℚ)`.

## Source correspondence

* Lemma 5.1 (Section 5, `main.tex`): `double_eq_some_int_mem_int_and_mod_two`.
* Lemma 5.2 (Section 5, `main.tex`): `pointA_notMem_two_nsmul`, `mk_pointA_ne_zero`.
* Lemma 5.3 (Section 5, `main.tex`): `pointB_notMem_two_nsmul`, `mk_pointB_ne_zero`.
* Lemma 5.4 (Section 5, `main.tex`): `pointA_add_pointB_notMem_two_nsmul`,
  `mk_pointA_add_pointB_ne_zero`.
* Theorem 5.2 (Section 5, `main.tex`): `subgroup_order_four_quotient_two_nsmul`.

## Formalization notes

In the proof of Lemma 5.1 (`main.tex`), the displayed identity
`(x^2 + m^2)^2 = 4 [x' x^3 - m^2 x + 25 p^2 + 50 p^2 x]` contains a misprint; the exact
identity proved and used here is
`(x^2 + m^2)^2 = 4 * (x' * (x^3 - m^2 * x + (p * q)^2) + 2 * (p * q)^2 * x)`.
-/

public section

namespace Papers.arxiv_2201_00310

section Helpers

private lemma rat_den_eq_one_of_dvd_num_pow (r : ℚ) (k : ℕ)
    (hdvd : (r.den : ℤ) ∣ r.num ^ k) : r.den = 1 := by
  have hnat : r.den ∣ r.num.natAbs ^ k := by
    simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hdvd
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ k) := r.reduced.symm.pow_right k
  have hg : r.den ∣ Nat.gcd r.den (r.num.natAbs ^ k) := Nat.dvd_gcd dvd_rfl hnat
  rw [hcop.gcd_eq_one] at hg
  exact Nat.dvd_one.mp hg

private lemma isSquare_of_sq_eq_sq_mul {a b c : ℤ} (hb : b ≠ 0)
    (h : a ^ 2 = b ^ 2 * c) : ∃ w : ℤ, w ^ 2 = c := by
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hr_sq : r ^ 2 = (c : ℚ) := by
    dsimp [r]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hbQ), mul_comm]
    exact_mod_cast h
  have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hnum_sq : ((r.num ^ 2 : ℤ) : ℚ) = (((r.den : ℤ) ^ 2 * c : ℤ) : ℚ) := by
    calc ((r.num ^ 2 : ℤ) : ℚ)
      _ = ((r.num : ℚ) / (r.den : ℚ)) ^ 2 * (r.den : ℚ) ^ 2 := by
        push_cast
        field_simp [hdenQ]
      _ = r ^ 2 * (r.den : ℚ) ^ 2 := by rw [hr_eq]
      _ = (c : ℚ) * (r.den : ℚ) ^ 2 := by rw [hr_sq]
      _ = (((r.den : ℤ) ^ 2 * c : ℤ) : ℚ) := by push_cast; ring
  have hZ : r.num ^ 2 = (r.den : ℤ) ^ 2 * c := Int.cast_injective hnum_sq
  have hdvd : (r.den : ℤ) ∣ r.num ^ 2 := ⟨(r.den : ℤ) * c, by rw [hZ]; ring⟩
  have hden1 : r.den = 1 := rat_den_eq_one_of_dvd_num_pow r 2 hdvd
  refine ⟨r.num, ?_⟩
  rw [hZ, hden1]
  norm_num

private lemma sq_mod_four_eq_zero_or_one (w : ℤ) : w ^ 2 % 4 = 0 ∨ w ^ 2 % 4 = 1 := by
  let q : ℤ := w / 2
  rcases Int.emod_two_eq_zero_or_one w with h0 | h1
  · have hw : w = 2 * q := by omega
    have hsq : w ^ 2 = 4 * q ^ 2 := by rw [hw]; ring
    omega
  · have hw : w = 2 * q + 1 := by omega
    have hsq : w ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hw]; ring
    omega

private lemma mod_two_eq_zero_of_sq_mod_two_eq_zero {w : ℤ} (h : w ^ 2 % 2 = 0) :
    w % 2 = 0 := by
  let q : ℤ := w / 2
  rcases Int.emod_two_eq_zero_or_one w with h0 | h1
  · exact h0
  · have hw : w = 2 * q + 1 := by omega
    have hsq : w ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hw]; ring
    omega

private lemma zmod4_sq_eq_one_of_odd {u : ℤ} (hu : u % 2 = 1) : (u : ZMod 4) ^ 2 = 1 := by
  let a : ℤ := u / 2
  have hua : u = 2 * a + 1 := by omega
  have hsq : u ^ 2 = 4 * (a ^ 2 + a) + 1 := by rw [hua]; ring
  have hcast := congrArg (Int.cast : ℤ → ZMod 4) hsq
  push_cast at hcast
  rw [hcast]
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_add]

private lemma odd_intCast_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) % 2 = 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

end Helpers

section DescentLemmas

/-- If `(x', y') = 2 • (x, y)` on `familyCurveRat m p q` with `x' ∈ ℤ`, then `x ∈ ℤ` and
`x ≡ m [ZMOD 2]`. -/
theorem double_eq_some_int_mem_int_and_mod_two {m p q : ℤ} {x' y' x y : ℚ}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'}
    {hns : (familyCurveRat m p q).toAffine.Nonsingular x y}
    (h2B : WeierstrassCurve.Affine.Point.some x' y' hns' =
      2 • WeierstrassCurve.Affine.Point.some x y hns)
    (hx' : ∃ x₀' : ℤ, (x₀' : ℚ) = x') :
    ∃ x₀ : ℤ, (x₀ : ℚ) = x ∧ x₀ ≡ m [ZMOD 2] := by
  obtain ⟨x₀', hx₀'⟩ := hx'
  have hx_eq := two_nsmul_some_x_eq h2B.symm
  have hy_eq : y ^ 2 = x ^ 3 - (m : ℚ) ^ 2 * x + (p : ℚ) ^ 2 * (q : ℚ) ^ 2 :=
    (equation_familyCurveRat_iff m p q x y).mp hns.1
  have hpolyQ :
      x ^ 4 - 4 * (x₀' : ℚ) * x ^ 3 + 2 * (m : ℚ) ^ 2 * x ^ 2 +
        (4 * (m : ℚ) ^ 2 * (x₀' : ℚ) - 8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2) * x +
        ((m : ℚ) ^ 4 - 4 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * (x₀' : ℚ)) = 0 := by
    rw [hx₀']
    linear_combination -hx_eq + 4 * x' * hy_eq
  let u : ℤ := x.num
  let s : ℤ := (x.den : ℤ)
  have hx_rat : (u : ℚ) / (s : ℚ) = x := by
    simpa [u, s] using Rat.num_div_den x
  have hsQ : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hpolyZ_cast :
      ((u ^ 4 - 4 * x₀' * u ^ 3 * s + 2 * m ^ 2 * u ^ 2 * s ^ 2 +
        (4 * m ^ 2 * x₀' - 8 * p ^ 2 * q ^ 2) * u * s ^ 3 +
        (m ^ 4 - 4 * p ^ 2 * q ^ 2 * x₀') * s ^ 4 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
    calc ((u ^ 4 - 4 * x₀' * u ^ 3 * s + 2 * m ^ 2 * u ^ 2 * s ^ 2 +
          (4 * m ^ 2 * x₀' - 8 * p ^ 2 * q ^ 2) * u * s ^ 3 +
          (m ^ 4 - 4 * p ^ 2 * q ^ 2 * x₀') * s ^ 4 : ℤ) : ℚ)
      _ = (s : ℚ) ^ 4 *
            (((u : ℚ) / (s : ℚ)) ^ 4 - 4 * (x₀' : ℚ) * ((u : ℚ) / (s : ℚ)) ^ 3 +
              2 * (m : ℚ) ^ 2 * ((u : ℚ) / (s : ℚ)) ^ 2 +
              (4 * (m : ℚ) ^ 2 * (x₀' : ℚ) - 8 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2) *
                ((u : ℚ) / (s : ℚ)) +
              ((m : ℚ) ^ 4 - 4 * (p : ℚ) ^ 2 * (q : ℚ) ^ 2 * (x₀' : ℚ))) := by
        push_cast
        field_simp [hsQ]
      _ = (s : ℚ) ^ 4 * 0 := by rw [hx_rat, hpolyQ]
      _ = ((0 : ℤ) : ℚ) := by simp
  have hpolyZ :
      u ^ 4 - 4 * x₀' * u ^ 3 * s + 2 * m ^ 2 * u ^ 2 * s ^ 2 +
        (4 * m ^ 2 * x₀' - 8 * p ^ 2 * q ^ 2) * u * s ^ 3 +
        (m ^ 4 - 4 * p ^ 2 * q ^ 2 * x₀') * s ^ 4 = 0 :=
    Int.cast_injective hpolyZ_cast
  have hdvd : (x.den : ℤ) ∣ x.num ^ 4 := by
    refine ⟨4 * x₀' * u ^ 3 - 2 * m ^ 2 * u ^ 2 * s -
      (4 * m ^ 2 * x₀' - 8 * p ^ 2 * q ^ 2) * u * s ^ 2 -
      (m ^ 4 - 4 * p ^ 2 * q ^ 2 * x₀') * s ^ 3, ?_⟩
    change u ^ 4 = s * _
    linear_combination hpolyZ
  have hden1 : x.den = 1 := rat_den_eq_one_of_dvd_num_pow x 4 hdvd
  let x₀ : ℤ := x.num
  have hx₀ : (x₀ : ℚ) = x := by
    simpa [x₀, hden1] using Rat.num_div_den x
  have hsq_cast :
      (((x₀ ^ 2 + m ^ 2) ^ 2 : ℤ) : ℚ) =
        ((4 * (x₀' * (x₀ ^ 3 - m ^ 2 * x₀ + (p * q) ^ 2) + 2 * (p * q) ^ 2 * x₀) : ℤ) : ℚ) := by
    push_cast
    rw [hx₀, hx₀']
    linear_combination -hx_eq + 4 * x' * hy_eq
  have hsq :
      (x₀ ^ 2 + m ^ 2) ^ 2 =
        4 * (x₀' * (x₀ ^ 3 - m ^ 2 * x₀ + (p * q) ^ 2) + 2 * (p * q) ^ 2 * x₀) :=
    Int.cast_injective hsq_cast
  have hsq_mod : (x₀ ^ 2 + m ^ 2) ^ 2 % 2 = 0 := by omega
  have hsum_mod : (x₀ ^ 2 + m ^ 2) % 2 = 0 :=
    mod_two_eq_zero_of_sq_mod_two_eq_zero hsq_mod
  have hdiff_sq : (x₀ - m) ^ 2 = (x₀ ^ 2 + m ^ 2) - 2 * (x₀ * m) := by ring
  have hdiff_sq_mod : (x₀ - m) ^ 2 % 2 = 0 := by
    rw [hdiff_sq]
    omega
  have hdiff_mod : (x₀ - m) % 2 = 0 := mod_two_eq_zero_of_sq_mod_two_eq_zero hdiff_sq_mod
  have hmod : x₀ % 2 = m % 2 := by omega
  exact ⟨x₀, hx₀, hmod⟩

private lemma exists_int_x_of_mem_two_nsmul {m p q : ℤ} {x' y' : ℚ}
    {hns' : (familyCurveRat m p q).toAffine.Nonsingular x' y'}
    (hmem : WeierstrassCurve.Affine.Point.some x' y' hns' ∈
      (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range)
    (hx' : ∃ x₀' : ℤ, (x₀' : ℚ) = x') :
    ∃ (x y : ℚ) (hns : (familyCurveRat m p q).toAffine.Nonsingular x y) (x₀ : ℤ),
      2 • WeierstrassCurve.Affine.Point.some x y hns =
        WeierstrassCurve.Affine.Point.some x' y' hns' ∧
      (x₀ : ℚ) = x ∧ x₀ ≡ m [ZMOD 2] ∧
      y ^ 2 = x ^ 3 - (m : ℚ) ^ 2 * x + (p : ℚ) ^ 2 * (q : ℚ) ^ 2 := by
  obtain ⟨C, hC⟩ := AddMonoidHom.mem_range.mp hmem
  rw [nsmulAddMonoidHom_apply] at hC
  rcases C with _ | @⟨x, y, hns⟩
  · change 2 • (0 : (familyCurveRat m p q).toAffine.Point) = _ at hC
    rw [nsmul_zero] at hC
    exact absurd hC.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · obtain ⟨x₀, hx₀, hxmod⟩ :=
      double_eq_some_int_mem_int_and_mod_two hC.symm hx'
    exact ⟨x, y, hns, x₀, hC, hx₀, hxmod,
      (equation_familyCurveRat_iff m p q x y).mp hns.1⟩

private lemma mk_ne_zero_of_notMem_two_nsmul {G : Type*} [AddCommGroup G] {P : G}
    (h : P ∉ (nsmulAddMonoidHom (α := G) 2).range) :
    (QuotientAddGroup.mk P : G ⧸ (nsmulAddMonoidHom (α := G) 2).range) ≠ 0 := by
  intro h0
  rw [QuotientAddGroup.eq_zero_iff] at h0
  exact h h0

/-- `A_m = (0, p * q) ∉ 2 C_m(ℚ)` for `m % 64 = 2` and odd primes `p, q`. -/
theorem pointA_notMem_two_nsmul {m : ℤ} {p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero) ∉
      (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range := by
  intro hmem
  rw [pointA_def] at hmem
  obtain ⟨x, y, hns, x₀, hC, hx₀, _, _⟩ :=
    exists_int_x_of_mem_two_nsmul hmem ⟨0, Int.cast_zero⟩
  have hx_eq := two_nsmul_some_x_eq hC
  have hZ_cast :
      (((x₀ ^ 2 + m ^ 2) ^ 2 : ℤ) : ℚ) =
        ((8 * ((p : ℤ) * (q : ℤ)) ^ 2 * x₀ : ℤ) : ℚ) := by
    push_cast
    rw [hx₀]
    linear_combination -hx_eq
  have hZ : (x₀ ^ 2 + m ^ 2) ^ 2 = 8 * ((p : ℤ) * (q : ℤ)) ^ 2 * x₀ :=
    Int.cast_injective hZ_cast
  have hZ_sq : (x₀ ^ 2 + m ^ 2) ^ 2 = (2 * (p : ℤ) * (q : ℤ)) ^ 2 * (2 * x₀) := by
    rw [hZ]
    ring
  have hbpq : 2 * (p : ℤ) * (q : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr hp.ne_zero))
      (Int.natCast_ne_zero.mpr hq.ne_zero)
  obtain ⟨k', hk'⟩ := isSquare_of_sq_eq_sq_mul hbpq hZ_sq
  have hk'_even : k' % 2 = 0 := mod_two_eq_zero_of_sq_mod_two_eq_zero (by omega)
  let k : ℤ := k' / 2
  have hk'_eq : k' = 2 * k := by omega
  have hx₀_k : x₀ = 2 * k ^ 2 := by
    have h2x : 2 * x₀ = 4 * k ^ 2 := by rw [← hk', hk'_eq]; ring
    omega
  let t : ℤ := m / 64
  have hmt : m = 64 * t + 2 := by omega
  have hk_odd : k % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · let k₁ : ℤ := k / 2
      have hkk₁ : k = 2 * k₁ := by omega
      have hx₀_k₁ : x₀ = 8 * k₁ ^ 2 := by rw [hx₀_k, hkk₁]; ring
      have h64_rhs : (x₀ ^ 2 + m ^ 2) ^ 2 = 64 * ((p : ℤ) * (q : ℤ) * k₁) ^ 2 := by
        rw [hZ, hx₀_k₁]
        ring
      let A : ℤ := 8 * k₁ ^ 4 + 512 * t ^ 2 + 32 * t
      have hsum : x₀ ^ 2 + m ^ 2 = 8 * A + 4 := by
        rw [hx₀_k₁, hmt]
        dsimp [A]
        ring
      have h64_lhs : (x₀ ^ 2 + m ^ 2) ^ 2 = 64 * (A ^ 2 + A) + 16 := by
        rw [hsum]
        ring
      omega
    · exact hk1
  have h16_eq :
      16 * (k ^ 8 + 2 * k ^ 4 * (32 * t + 1) ^ 2 + (32 * t + 1) ^ 4 -
        k ^ 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) = 0 := by
    have hmul :
        16 * (k ^ 8 + 2 * k ^ 4 * (32 * t + 1) ^ 2 + (32 * t + 1) ^ 4 -
          k ^ 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) =
          (x₀ ^ 2 + m ^ 2) ^ 2 - 8 * ((p : ℤ) * (q : ℤ)) ^ 2 * x₀ := by
      rw [hx₀_k, hmt]
      ring
    rw [hmul, hZ, sub_self]
  have hsub :
      k ^ 8 + 2 * k ^ 4 * (32 * t + 1) ^ 2 + (32 * t + 1) ^ 4 -
        k ^ 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = 0 := by
    omega
  have hcast := congrArg (Int.cast : ℤ → ZMod 4) hsub
  have hkZ : (k : ZMod 4) ^ 2 = 1 := zmod4_sq_eq_one_of_odd hk_odd
  have hpZ : (p : ZMod 4) ^ 2 = 1 := by
    simpa using zmod4_sq_eq_one_of_odd (odd_intCast_of_prime_ne_two hp hp2)
  have hqZ : (q : ZMod 4) ^ 2 = 1 := by
    simpa using zmod4_sq_eq_one_of_odd (odd_intCast_of_prime_ne_two hq hq2)
  have htZ : 32 * (t : ZMod 4) + 1 = 1 := by
    have h32 : (32 : ZMod 4) = 0 := by decide
    rw [h32, zero_mul, zero_add]
  have hk4 : (k : ZMod 4) ^ 4 = 1 := by
    calc (k : ZMod 4) ^ 4 = ((k : ZMod 4) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hkZ, one_pow]
  have hk8 : (k : ZMod 4) ^ 8 = 1 := by
    calc (k : ZMod 4) ^ 8 = ((k : ZMod 4) ^ 2) ^ 4 := by ring
      _ = 1 := by rw [hkZ, one_pow]
  push_cast at hcast
  rw [hk8, hk4, hkZ, hpZ, hqZ, htZ] at hcast
  norm_num at hcast
  exact absurd hcast (by decide)

/-- Quotient class `[A_m] ≠ 0` in `C_m(ℚ) / 2 C_m(ℚ)` for `m % 64 = 2` and odd primes
`p, q`. -/
theorem mk_pointA_ne_zero {m : ℤ} {p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (QuotientAddGroup.mk
      (pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero)) :
      (familyCurveRat m p q).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range) ≠ 0 :=
  mk_ne_zero_of_notMem_two_nsmul (pointA_notMem_two_nsmul hm64 hp hq hp2 hq2)

/-- `B_m = (m, p * q) ∉ 2 C_m(ℚ)` for `m % 4 = 2` and primes `p, q`. -/
theorem pointB_notMem_two_nsmul {m : ℤ} {p q : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) :
    pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero) ∉
      (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range := by
  intro hmem
  rw [pointB_def] at hmem
  obtain ⟨x, y, hns, x₀, hC, hx₀, hxmod, hy_eq⟩ :=
    exists_int_x_of_mem_two_nsmul hmem ⟨m, rfl⟩
  have hx_eq := two_nsmul_some_x_eq hC
  change x₀ % 2 = m % 2 at hxmod
  let s : ℤ := (x₀ - m) / 2
  have hx₀_s : x₀ = m + 2 * s := by omega
  have h4_cast :
      ((4 * ((2 * s ^ 2 - m ^ 2) ^ 2 - ((p : ℤ) * (q : ℤ)) ^ 2 * (4 * s + 3 * m)) : ℤ) : ℚ) =
        ((0 : ℤ) : ℚ) := by
    have hx_s : x = (m : ℚ) + 2 * (s : ℚ) := by
      rw [← hx₀, hx₀_s]
      push_cast
      ring
    push_cast
    rw [hx_s] at hx_eq hy_eq
    linear_combination -hx_eq + 4 * (m : ℚ) * hy_eq
  have h4Z :
      4 * ((2 * s ^ 2 - m ^ 2) ^ 2 - ((p : ℤ) * (q : ℤ)) ^ 2 * (4 * s + 3 * m)) = 0 :=
    Int.cast_injective h4_cast
  have hsqZ : (2 * s ^ 2 - m ^ 2) ^ 2 = ((p : ℤ) * (q : ℤ)) ^ 2 * (4 * s + 3 * m) := by
    omega
  have hpq0 : (p : ℤ) * (q : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) (Int.natCast_ne_zero.mpr hq.ne_zero)
  obtain ⟨w, hw⟩ := isSquare_of_sq_eq_sq_mul hpq0 hsqZ
  have hw_mod := sq_mod_four_eq_zero_or_one w
  omega

/-- Quotient class `[B_m] ≠ 0` in `C_m(ℚ) / 2 C_m(ℚ)` for `m % 4 = 2` and primes `p, q`. -/
theorem mk_pointB_ne_zero {m : ℤ} {p q : ℕ} (hm4 : m % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) :
    (QuotientAddGroup.mk
      (pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero)) :
      (familyCurveRat m p q).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range) ≠ 0 :=
  mk_ne_zero_of_notMem_two_nsmul (pointB_notMem_two_nsmul hm4 hp hq)

/-- `A_m + B_m = (-m, -(p * q)) ∉ 2 C_m(ℚ)` for `m % 16 = 2` and odd primes `p, q`. -/
theorem pointA_add_pointB_notMem_two_nsmul {m : ℤ} {p q : ℕ} (hm16 : m % 16 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero) +
      pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero) ∉
      (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range := by
  have hm0 : m ≠ 0 := by omega
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  intro hmem
  rw [pointA_add_pointB hm0 hp0 hq0] at hmem
  obtain ⟨x, y, hns, x₀, hC, hx₀, hxmod, hy_eq⟩ :=
    exists_int_x_of_mem_two_nsmul hmem ⟨-m, by push_cast; rfl⟩
  have hx_eq := two_nsmul_some_x_eq hC
  change x₀ % 2 = m % 2 at hxmod
  let s : ℤ := (x₀ - m) / 2
  have hx₀_s : x₀ = m + 2 * s := by omega
  have h4_cast :
      ((4 * (4 * s ^ 4 + 16 * m * s ^ 3 + 20 * m ^ 2 * s ^ 2 + 8 * m ^ 3 * s -
        4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s + m ^ 4 -
        (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * m) : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
    have hx_s : x = (m : ℚ) + 2 * (s : ℚ) := by
      rw [← hx₀, hx₀_s]
      push_cast
      ring
    push_cast
    rw [hx_s] at hx_eq hy_eq
    linear_combination -hx_eq - 4 * (m : ℚ) * hy_eq
  have h4Z :
      4 * (4 * s ^ 4 + 16 * m * s ^ 3 + 20 * m ^ 2 * s ^ 2 + 8 * m ^ 3 * s -
        4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s + m ^ 4 -
        (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * m) = 0 :=
    Int.cast_injective h4_cast
  have hrs44 :
      4 * s ^ 4 + 16 * m * s ^ 3 + 20 * m ^ 2 * s ^ 2 + 8 * m ^ 3 * s -
        4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s + m ^ 4 -
        (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * m = 0 := by
    omega
  let t : ℤ := m / 16
  have hmt : m = 16 * t + 2 := by omega
  let R : ℤ :=
    8 * s ^ 3 * (16 * t + 2) + 10 * s ^ 2 * (16 * t + 2) ^ 2 +
      4 * s * (16 * t + 2) ^ 3 + 8 * (8 * t + 1) ^ 4 - 8 * t * (p : ℤ) ^ 2 * (q : ℤ) ^ 2
  have hdiv2 :
      2 * (2 * s ^ 4 - 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s -
        (p : ℤ) ^ 2 * (q : ℤ) ^ 2 + R) = 0 := by
    have hrewrite :
        2 * (2 * s ^ 4 - 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s -
          (p : ℤ) ^ 2 * (q : ℤ) ^ 2 + R) =
          4 * s ^ 4 + 16 * m * s ^ 3 + 20 * m ^ 2 * s ^ 2 + 8 * m ^ 3 * s -
            4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s + m ^ 4 -
            (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * m := by
      rw [hmt]
      dsimp [R]
      ring
    rw [hrewrite, hrs44]
  have hp_odd : (p : ℤ) % 2 = 1 := odd_intCast_of_prime_ne_two hp hp2
  have hq_odd : (q : ℤ) % 2 = 1 := odd_intCast_of_prime_ne_two hq hq2
  let a : ℤ := (p : ℤ) / 2
  let b : ℤ := (q : ℤ) / 2
  have hpa : (p : ℤ) = 2 * a + 1 := by omega
  have hqb : (q : ℤ) = 2 * b + 1 := by omega
  let C : ℤ := 2 * (a ^ 2 + a) * (2 * b + 1) ^ 2 + 2 * (b ^ 2 + b)
  have hpq_odd : (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = 2 * C + 1 := by
    rw [hpa, hqb]
    dsimp [C]
    ring
  let D : ℤ :=
    4 * s ^ 3 * (16 * t + 2) + 5 * s ^ 2 * (16 * t + 2) ^ 2 +
      2 * s * (16 * t + 2) ^ 3 + 4 * (8 * t + 1) ^ 4 -
      4 * t * (p : ℤ) ^ 2 * (q : ℤ) ^ 2
  have hexpR : R = 2 * D := by
    dsimp [R, D]
    ring
  have hmod2 : 2 * s ^ 4 - 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s -
      (p : ℤ) ^ 2 * (q : ℤ) ^ 2 + R = 0 := by
    omega
  have hfin : 2 * (s ^ 4 - (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * s - C + D) = 1 := by
    linear_combination hmod2 + hpq_odd - hexpR
  omega

/-- Quotient class `[A_m + B_m] ≠ 0` in `C_m(ℚ) / 2 C_m(ℚ)` for `m % 16 = 2` and odd primes
`p, q`. -/
theorem mk_pointA_add_pointB_ne_zero {m : ℤ} {p q : ℕ} (hm16 : m % 16 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (QuotientAddGroup.mk
      (pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero) +
        pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero)) :
      (familyCurveRat m p q).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range) ≠ 0 :=
  mk_ne_zero_of_notMem_two_nsmul (pointA_add_pointB_notMem_two_nsmul hm16 hp hq hp2 hq2)

end DescentLemmas

section QuotientSubgroup

private lemma two_nsmul_eq_zero_in_quotient {G : Type*} [AddCommGroup G]
    (x : G ⧸ (nsmulAddMonoidHom (α := G) 2).range) : x + x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H P =>
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
    refine ⟨P, ?_⟩
    rw [nsmulAddMonoidHom_apply, two_nsmul]

private lemma neg_eq_self_in_quotient {G : Type*} [AddCommGroup G]
    (x : G ⧸ (nsmulAddMonoidHom (α := G) 2).range) : -x = x :=
  neg_eq_of_add_eq_zero_left (two_nsmul_eq_zero_in_quotient x)

/-- The four classes `0`, `[A_m]`, `[B_m]`, `[A_m] + [B_m]` are pairwise distinct and form a
subgroup of order `4` in `C_m(ℚ) / 2 C_m(ℚ)` whenever `m % 64 = 2` and `p, q` are odd
primes. -/
theorem subgroup_order_four_quotient_two_nsmul {m : ℤ} {p q : ℕ} (hm64 : m % 64 = 2)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    let Q := (familyCurveRat m p q).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (familyCurveRat m p q).toAffine.Point) 2).range
    let qA : Q := QuotientAddGroup.mk
      (pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero))
    let qB : Q := QuotientAddGroup.mk
      (pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
        (Int.natCast_ne_zero.mpr hq.ne_zero))
    qA ≠ 0 ∧ qB ≠ 0 ∧ qA + qB ≠ 0 ∧ qA ≠ qB ∧ qA ≠ qA + qB ∧ qB ≠ qA + qB ∧
      (AddSubgroup.closure ({qA, qB} : Set Q) : Set Q) = {0, qA, qB, qA + qB} ∧
      Nat.card (AddSubgroup.closure ({qA, qB} : Set Q)) = 4 := by
  intro Q qA qB
  have hm4 : m % 4 = 2 := by omega
  have hm16 : m % 16 = 2 := by omega
  have hqA : qA ≠ 0 := mk_pointA_ne_zero hm64 hp hq hp2 hq2
  have hqB : qB ≠ 0 := mk_pointB_ne_zero hm4 hp hq
  have hqAB : qA + qB ≠ 0 := by
    change QuotientAddGroup.mk
      (pointA m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero) +
        pointB m p q (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hq.ne_zero)) ≠ 0
    exact mk_pointA_add_pointB_ne_zero hm16 hp hq hp2 hq2
  have hqA_qB : qA ≠ qB := by
    intro heq
    apply hqAB
    rw [heq, two_nsmul_eq_zero_in_quotient]
  have hqA_qAB : qA ≠ qA + qB := by
    intro heq
    exact hqB (left_eq_add.mp heq)
  have hqB_qAB : qB ≠ qA + qB := by
    intro heq
    exact hqA (right_eq_add.mp heq)
  let H : AddSubgroup Q :=
    { carrier := {0, qA, qB, qA + qB}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · simp
        · simp
        · rw [two_nsmul_eq_zero_in_quotient]; simp
        · simp
        · have h : qA + (qA + qB) = qB := by
            rw [← add_assoc, two_nsmul_eq_zero_in_quotient, zero_add]
          simp [h]
        · simp
        · simp [add_comm]
        · rw [two_nsmul_eq_zero_in_quotient]; simp
        · have h : qB + (qA + qB) = qA := by
            rw [add_comm qA qB, ← add_assoc, two_nsmul_eq_zero_in_quotient, zero_add]
          simp [h]
        · simp
        · have h : qA + qB + qA = qB := by
            rw [add_comm qA qB, add_assoc, two_nsmul_eq_zero_in_quotient, add_zero]
          simp [h]
        · have h : qA + qB + qB = qA := by
            rw [add_assoc, two_nsmul_eq_zero_in_quotient, add_zero]
          simp [h]
        · rw [two_nsmul_eq_zero_in_quotient]; simp
      neg_mem' := by
        intro x hx
        rw [neg_eq_self_in_quotient]
        exact hx }
  have hclosure : AddSubgroup.closure ({qA, qB} : Set Q) = H := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · change qA ∈ ({0, qA, qB, qA + qB} : Set Q)
        simp
      · change qB ∈ ({0, qA, qB, qA + qB} : Set Q)
        simp
    · intro x hx
      change x ∈ ({0, qA, qB, qA + qB} : Set Q) at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have hqA_mem : qA ∈ AddSubgroup.closure ({qA, qB} : Set Q) :=
        AddSubgroup.subset_closure (by simp)
      have hqB_mem : qB ∈ AddSubgroup.closure ({qA, qB} : Set Q) :=
        AddSubgroup.subset_closure (by simp)
      rcases hx with rfl | rfl | rfl | rfl
      · exact AddSubgroup.zero_mem _
      · exact hqA_mem
      · exact hqB_mem
      · exact AddSubgroup.add_mem _ hqA_mem hqB_mem
  have hset : (AddSubgroup.closure ({qA, qB} : Set Q) : Set Q) = {0, qA, qB, qA + qB} := by
    rw [hclosure]
    rfl
  have hcard : Nat.card (AddSubgroup.closure ({qA, qB} : Set Q)) = 4 := by
    classical
    change Nat.card ((AddSubgroup.closure ({qA, qB} : Set Q) : Set Q)) = 4
    rw [hset]
    let S : Finset Q := {0, qA, qB, qA + qB}
    have hS_coe : (S : Set Q) = {0, qA, qB, qA + qB} := by
      simp [S]
    rw [← hS_coe]
    change Nat.card ↥S = 4
    have hcard_S : Fintype.card ↥S = S.card := by
      convert Fintype.card_coe S
    rw [Nat.card_eq_fintype_card, hcard_S]
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hqA.symm, hqB.symm, hqAB.symm]),
      Finset.card_insert_of_notMem (by simp [hqA_qB, hqA_qAB]),
      Finset.card_insert_of_notMem (by simp [hqB_qAB]), Finset.card_singleton]
  exact ⟨hqA, hqB, hqAB, hqA_qB, hqA_qAB, hqB_qAB, hset, hcard⟩

end QuotientSubgroup

end Papers.arxiv_2201_00310
