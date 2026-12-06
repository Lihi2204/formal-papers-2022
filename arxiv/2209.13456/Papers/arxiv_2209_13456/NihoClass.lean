module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjiang Qu, Kangquan Li, "More infinite
   classes of APN-like Power Functions", arXiv:2209.13456 (v1),
   https://arxiv.org/abs/2209.13456. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13456.Defs

import PaperLib.Algebra.CharP.Two
import Papers.arxiv_2209_13456.Preliminaries

/-!
# Second (Niho-Type) Locally-APN Power Family over $\mathbb{F}_{2^{2m}}$

This module formalizes Theorem 2.6 and Proposition 2.7 (lines 553–574) of
Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*
(`arXiv:2209.13456v1`), stated on the canonical shared carriers `Function.diffTableCount`,
`Function.differentialUniformity`, and `Function.IsAPN`:

* Over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$ with $m$ even and
  $j = (2^m + 2) / 3$, the Niho-type power function $\mathcal{F}_2(x) = x^{(2^m - 1) j + 1}$ is a
  permutation (`coprime_niho_exponent`), has empty $b = 0$ differential fiber
  (`diffTableCount_pow_niho_zero`), has at most $2$ solutions for every $b \neq 1$
  (`diffTableCount_pow_niho_le_two`), and is therefore locally-APN (`isLocallyAPN_pow_niho`).
* Its $b = 1$ differential fiber is precisely the subfield $\{x \in K \mid x^{2^m} = x\}$
  (`pow_niho_add_eq_one_iff`, `diffTableCount_pow_niho_one`), so its differential uniformity equals
  $2^m$ (`differentialUniformity_pow_niho`) and it is not APN (`not_isAPN_pow_niho`), illustrated
  on `GaloisField 2 8` ($m = 4, j = 6, d = 91$).

## Main declarations

* `coprime_niho_exponent`
* `diffTableCount_pow_niho_le_two`
* `isLocallyAPN_pow_niho`
* `diffTableCount_pow_niho_zero`
* `pow_niho_add_eq_one_iff`
* `diffTableCount_pow_niho_one`
* `differentialUniformity_pow_niho`
* `not_isAPN_pow_niho`
* `isLocallyAPN_galoisField_two_eight_pow_ninetyOne`

## Source correspondence

* Paper: Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*,
  `arXiv:2209.13456v1` (`More_APN-like_Power_Functions.tex`).
* Theorem 2.6 (`More_APN-like_Power_Functions.tex:441-550`):
  `diffTableCount_pow_niho_le_two`, `isLocallyAPN_pow_niho`.
* Proposition 2.7 (lines 553–574):
  `coprime_niho_exponent`, `diffTableCount_pow_niho_zero`, `pow_niho_add_eq_one_iff`,
  `diffTableCount_pow_niho_one`, `differentialUniformity_pow_niho`, `not_isAPN_pow_niho`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13456

open Finset FiniteField Polynomial

section NihoClass

private lemma eq_one_of_pow_eq_one_of_coprime_niho {M : Type*} [Monoid M] {u : M} {k n : ℕ}
    (hcop : Nat.Coprime k n) (uk : u ^ k = 1) (un : u ^ n = 1) : u = 1 :=
  orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one uk) (orderOf_dvd_of_pow_eq_one un)

private lemma two_pow_two_mul_sub_one_eq_niho (m : ℕ) :
    2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
  zify [Nat.one_le_two_pow (n := m), Nat.one_le_two_pow (n := 2 * m)]
  rw [two_mul, pow_add]
  ring

private lemma three_dvd_two_pow_add_two_of_even {m : ℕ} (hm : Even m) :
    3 ∣ 2 ^ m + 2 := by
  rcases hm with ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hrew : 2 ^ (k + 1 + (k + 1)) + 2 = 3 * 2 ^ (k + k) + (2 ^ (k + k) + 2) := by
      rw [show k + 1 + (k + 1) = (k + k) + 2 by omega, pow_add]
      ring
    rw [hrew]
    exact dvd_add (dvd_mul_right 3 _) ih

private lemma three_mul_niho_j {m : ℕ} (hm : Even m) :
    3 * ((2 ^ m + 2) / 3) = 2 ^ m + 2 :=
  Nat.mul_div_cancel' (three_dvd_two_pow_add_two_of_even hm)

private lemma three_mul_niho_exp {m : ℕ} (hm : Even m) :
    3 * ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = (2 ^ m + 1) * 2 ^ m + 1 := by
  have h3 : 3 * ((2 ^ m + 2) / 3) = 2 ^ m + 2 := three_mul_niho_j hm
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc 3 * ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)
      = (2 ^ m - 1) * (3 * ((2 ^ m + 2) / 3)) + 3 := by ring
    _ = (2 ^ m - 1) * (2 ^ m + 2) + 3 := by rw [h3]
    _ = (2 ^ m + 1) * 2 ^ m + 1 := by
        zify [h1]
        ring

private lemma coprime_three_two_pow_add_one_of_even_niho {m : ℕ} (hm : Even m) :
    Nat.Coprime 3 (2 ^ m + 1) := by
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hdvd ↦ ?_
  have hdvd2 := three_dvd_two_pow_add_two_of_even hm
  have h1 : 3 ∣ (2 ^ m + 2) - (2 ^ m + 1) := Nat.dvd_sub hdvd2 hdvd
  norm_num at h1

private lemma coprime_two_two_pow_add_one {m : ℕ} (hm0 : m ≠ 0) :
    Nat.Coprime 2 (2 ^ m + 1) := by
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦ ?_
  have hdvd_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0
  have h1 : 2 ∣ (2 ^ m + 1) - 2 ^ m := Nat.dvd_sub hdvd hdvd_pow
  norm_num at h1

private lemma coprime_six_two_pow_add_one_of_even {m : ℕ} (hm : Even m) (hm0 : m ≠ 0) :
    Nat.Coprime 6 (2 ^ m + 1) :=
  (coprime_two_two_pow_add_one hm0).mul_left (coprime_three_two_pow_add_one_of_even_niho hm)

/-- For every even $m$, the Niho exponent $d = (2^m - 1)((2^m + 2) / 3) + 1$ is coprime to
$2^{2m} - 1$. -/
theorem coprime_niho_exponent {m : ℕ} (hm : Even m) :
    Nat.Coprime ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) (2 ^ (2 * m) - 1) := by
  set d := (2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1
  have hcop1 : Nat.Coprime d (2 ^ m - 1) := by
    have hd_rew : d = 1 + ((2 ^ m + 2) / 3) * (2 ^ m - 1) := by
      dsimp only [d]
      ring
    rw [hd_rew, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hcop3d : Nat.Coprime (3 * d) (2 ^ m + 1) := by
    have h3d_rew : 3 * d = 1 + 2 ^ m * (2 ^ m + 1) := by
      rw [three_mul_niho_exp hm]
      ring
    rw [h3d_rew, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hcop2 : Nat.Coprime d (2 ^ m + 1) := hcop3d.coprime_mul_left
  rw [two_pow_two_mul_sub_one_eq_niho]
  exact hcop1.mul_right hcop2

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private lemma two_le_of_even_of_card_niho {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    (hm : Even m) : 2 ≤ m := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard] at h1
  rcases hm with ⟨k, rfl⟩
  rcases k with _ | k
  · norm_num at h1
  · omega

omit [CharP K 2] in
private lemma pow_two_pow_pow_two_pow_niho {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (x : K) :
    (x ^ 2 ^ m) ^ 2 ^ m = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, ← hcard, FiniteField.pow_card]

omit [Fintype K] [CharP K 2] in
private lemma pow_two_pow_sub_one_eq_one_iff_niho {m : ℕ} {x : K} (hx : x ≠ 0) :
    x ^ (2 ^ m - 1) = 1 ↔ x ^ 2 ^ m = x := by
  rw [show x ^ (2 ^ m - 1) = x ^ 2 ^ m / x from by
    rw [eq_div_iff hx, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow], div_eq_one_iff_eq hx]

omit [Fintype K] [CharP K 2] in
private lemma pow_niho_eq_self_of_subfield {m : ℕ} {x : K} (hx_pow : x ^ 2 ^ m = x) :
    x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact zero_pow (Nat.succ_ne_zero _)
  · rw [pow_add, pow_one, pow_mul, (pow_two_pow_sub_one_eq_one_iff_niho hx0).mpr hx_pow,
      one_pow, one_mul]

omit [Fintype K] in
private lemma diff_pow_niho_of_subfield {m : ℕ} {x : K} (hx_pow : x ^ 2 ^ m = x) :
    (x + 1) ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) +
      x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = 1 := by
  have hx1_pow : (x + 1) ^ 2 ^ m = x + 1 := by rw [add_pow_expChar_pow, hx_pow, one_pow]
  rw [pow_niho_eq_self_of_subfield hx1_pow, pow_niho_eq_self_of_subfield hx_pow,
    add_comm x 1, add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, add_zero]

omit [CharP K 2] in
private lemma niho_polar_decomp {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m)
    {u : K} (hu_not_sub : u ^ 2 ^ m ≠ u) :
    let y := (u ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)
    let s := (u / y) ^ ((2 ^ m + 2) / 3)
    y ^ 2 ^ m = y ∧
      y ≠ 0 ∧
      s ^ (2 ^ m + 1) = 1 ∧
      s ≠ 0 ∧
      s ≠ 1 ∧
      y * s ^ 3 = u ∧
      u ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = y * s := by
  dsimp only
  have hm2 : 2 ≤ m := two_le_of_even_of_card_niho hcard hm
  have hm1 : 1 ≤ m := by omega
  have hu0 : u ≠ 0 := fun h ↦ hu_not_sub (by rw [h, zero_pow (Nat.two_pow_pos m).ne'])
  have hu_2m : (u ^ 2 ^ m) ^ 2 ^ m = u := pow_two_pow_pow_two_pow_niho hcard u
  have hnorm_pow : (u ^ (2 ^ m + 1)) ^ 2 ^ m = u ^ (2 ^ m + 1) := by
    rw [pow_add, pow_one, mul_pow, hu_2m, mul_comm]
  set y := (u ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)
  set z := u / y
  set s := z ^ ((2 ^ m + 2) / 3)
  have hy_pow : y ^ 2 ^ m = y := by
    dsimp only [y]
    rw [pow_right_comm, hnorm_pow]
  have hy_sq : y ^ 2 = u ^ (2 ^ m + 1) := by
    dsimp only [y]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm1, hnorm_pow]
  have hy_ne : y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hu0)
  have hz_norm : z ^ (2 ^ m + 1) = 1 := by
    dsimp only [z]
    rw [div_pow, ← hy_sq, pow_add y, pow_one, hy_pow, sq, div_self (mul_ne_zero hy_ne hy_ne)]
  have hs_norm : s ^ (2 ^ m + 1) = 1 := by
    dsimp only [s]
    rw [pow_right_comm, hz_norm, one_pow]
  have hs_ne : s ≠ 0 := pow_ne_zero _ (div_ne_zero hu0 hy_ne)
  have hs3 : s ^ 3 = z := by
    dsimp only [s]
    rw [← pow_mul, mul_comm, three_mul_niho_j hm,
      show 2 ^ m + 2 = (2 ^ m + 1) + 1 by omega, pow_add, pow_one, hz_norm, one_mul]
  have hu_eq : y * s ^ 3 = u := by
    rw [hs3]
    exact mul_div_cancel₀ u hy_ne
  have hs_ne1 : s ≠ 1 := by
    intro hs1
    have huy : u = y := by rw [← hu_eq, hs1, one_pow, mul_one]
    exact hu_not_sub (by rw [huy, hy_pow])
  have hud_eq : u ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = y * s := by
    conv_lhs => rw [← hu_eq]
    rw [mul_pow, pow_niho_eq_self_of_subfield hy_pow, ← pow_mul,
      three_mul_niho_exp hm, pow_add, pow_one, pow_mul, hs_norm, one_pow, one_mul]
  exact ⟨hy_pow, hy_ne, hs_norm, hs_ne, hs_ne1, hu_eq, hud_eq⟩

omit [Fintype K] in
private lemma niho_system_step {m : ℕ} (hm : Even m) {y₁ s₁ y₂ s₂ b : K}
    (hy₁_pow : y₁ ^ 2 ^ m = y₁) (hs₁_norm : s₁ ^ (2 ^ m + 1) = 1) (hs₁_ne1 : s₁ ≠ 1)
    (hy₂_pow : y₂ ^ 2 ^ m = y₂) (hy₂_ne : y₂ ≠ 0) (hs₂_norm : s₂ ^ (2 ^ m + 1) = 1)
    (heq1 : y₁ * s₁ ^ 3 + y₂ * s₂ ^ 3 = 1) (heq2 : y₁ * s₁ + y₂ * s₂ = b) :
    s₁ ≠ s₂ ∧
      s₂ ^ 2 + s₁ ^ 2 ≠ 0 ∧
      s₂ * (s₂ ^ 2 + s₁ ^ 2) * y₂ = 1 + b * s₁ ^ 2 ∧
      1 + b * s₁ ^ 2 ≠ 0 ∧
      (b + s₂ ^ 4) * s₁ ^ 2 = 1 + b ^ 2 ^ m * s₂ ^ 4 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hs₁_ne0 : s₁ ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero _)] at hs₁_norm
    exact zero_ne_one hs₁_norm
  have hs₂_ne0 : s₂ ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero _)] at hs₂_norm
    exact zero_ne_one hs₂_norm
  have hs_ne : s₁ ≠ s₂ := by
    intro hss
    subst hss
    have hsum_s3 : (y₁ + y₂) * s₁ ^ 3 = 1 := by
      calc (y₁ + y₂) * s₁ ^ 3 = y₁ * s₁ ^ 3 + y₂ * s₁ ^ 3 := by ring
        _ = 1 := heq1
    have hy12_ne : y₁ + y₂ ≠ 0 := left_ne_zero_of_mul (by rw [hsum_s3]; exact one_ne_zero)
    have hsum_pow : (y₁ + y₂) * (s₁ ^ 2 ^ m) ^ 3 = 1 := by
      have hp := congrArg (fun z : K ↦ z ^ 2 ^ m) hsum_s3
      simpa only [mul_pow, add_pow_expChar_pow, hy₁_pow, hy₂_pow, one_pow,
        pow_right_comm s₁ 3 (2 ^ m)] using hp
    have hs1_pow3 : (s₁ ^ 2 ^ m) ^ 3 = s₁ ^ 3 :=
      mul_left_cancel₀ hy12_ne (hsum_pow.trans hsum_s3.symm)
    have hs1_sq3 : (s₁ ^ 3) ^ 2 = 1 := by
      calc (s₁ ^ 3) ^ 2 = (s₁ ^ 2 ^ m) ^ 3 * s₁ ^ 3 := by rw [hs1_pow3, sq]
        _ = (s₁ ^ (2 ^ m + 1)) ^ 3 := by rw [pow_add, pow_one, mul_pow]
        _ = 1 := by rw [hs₁_norm, one_pow]
    have hs1_3 : s₁ ^ 3 = 1 := CharTwo.eq_of_sq_eq_of_sq_eq hs1_sq3 (one_pow 2)
    exact hs₁_ne1
      (eq_one_of_pow_eq_one_of_coprime_niho
        (coprime_three_two_pow_add_one_of_even_niho hm) hs1_3 hs₁_norm)
  have hs_sq_add_ne : s₂ ^ 2 + s₁ ^ 2 ≠ 0 := fun h0 ↦
    hs_ne (CharTwo.eq_of_sq_eq_of_sq_eq ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h0).symm rfl)
  have hy₂_eq : s₂ * (s₂ ^ 2 + s₁ ^ 2) * y₂ = 1 + b * s₁ ^ 2 := by
    linear_combination heq1 + s₁ ^ 2 * heq2 - y₁ * s₁ ^ 3 * h2
  have h1_bs1 : 1 + b * s₁ ^ 2 ≠ 0 := by
    rw [← hy₂_eq]
    exact mul_ne_zero (mul_ne_zero hs₂_ne0 hs_sq_add_ne) hy₂_ne
  have hy₂_pow_eq :
      s₂ ^ 2 ^ m * ((s₂ ^ 2 ^ m) ^ 2 + (s₁ ^ 2 ^ m) ^ 2) * y₂ =
        1 + b ^ 2 ^ m * (s₁ ^ 2 ^ m) ^ 2 := by
    have hp := congrArg (fun z : K ↦ z ^ 2 ^ m) hy₂_eq
    simpa only [mul_pow, add_pow_expChar_pow, one_pow, hy₂_pow,
      pow_right_comm s₁ 2 (2 ^ m), pow_right_comm s₂ 2 (2 ^ m)] using hp
  have hs₁_inv : s₁ ^ 2 ^ m = s₁⁻¹ :=
    mul_right_cancel₀ hs₁_ne0 (by rw [← pow_succ, hs₁_norm, inv_mul_cancel₀ hs₁_ne0])
  have hs₂_inv : s₂ ^ 2 ^ m = s₂⁻¹ :=
    mul_right_cancel₀ hs₂_ne0 (by rw [← pow_succ, hs₂_norm, inv_mul_cancel₀ hs₂_ne0])
  rw [hs₁_inv, hs₂_inv] at hy₂_pow_eq
  have hy₂_pow_cleared : s₂ * (s₁ ^ 2 + s₂ ^ 2) * y₂ = s₁ ^ 2 * s₂ ^ 4 + b ^ 2 ^ m * s₂ ^ 4 := by
    calc s₂ * (s₁ ^ 2 + s₂ ^ 2) * y₂
        = s₁ ^ 2 * s₂ ^ 4 * (s₂⁻¹ * ((s₂⁻¹) ^ 2 + (s₁⁻¹) ^ 2) * y₂) := by
            field_simp [hs₁_ne0, hs₂_ne0]
      _ = s₁ ^ 2 * s₂ ^ 4 * (1 + b ^ 2 ^ m * (s₁⁻¹) ^ 2) := by rw [hy₂_pow_eq]
      _ = s₁ ^ 2 * s₂ ^ 4 + b ^ 2 ^ m * s₂ ^ 4 := by
            field_simp [hs₁_ne0]
  have hs₁_rel : (b + s₂ ^ 4) * s₁ ^ 2 = 1 + b ^ 2 ^ m * s₂ ^ 4 := by
    linear_combination
      hy₂_pow_cleared - hy₂_eq + (-1 + s₂ ^ 4 * s₁ ^ 2) * h2
  exact ⟨hs_ne, hs_sq_add_ne, hy₂_eq, h1_bs1, hs₁_rel⟩

omit [Fintype K] in
private lemma niho_uv_identities {u v b B : K} (hvu : v + u ≠ 0)
    (h1 : (b + u ^ 2) * v = 1 + B * u ^ 2)
    (h2_rel : (b + v ^ 2) * u = 1 + B * v ^ 2) :
    (u + B) * (v + u) = b + u ^ 2 ∧
      (B ^ 2 + b) * u ^ 2 + (1 + b * B) * u + (B + b ^ 2) = 0 ∧
      (b + u ^ 2 = 0 → u ^ 3 = 1) ∧
      (1 + b * v) * (b + u ^ 2) = u ^ 2 * (1 + b * B) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hlin1 : (b + u ^ 2) * (v + u) = 1 + b * u + B * u ^ 2 + u ^ 3 := by
    linear_combination h1
  have hlin2 : (u + B) * (v + u) ^ 2 = 1 + b * u + B * u ^ 2 + u ^ 3 := by
    linear_combination h2_rel + ((u + B) * (v + u) * v - u * v ^ 2 - u * b) * h2
  have hlin3 : (u + B) * (v + u) = b + u ^ 2 := by
    apply mul_right_cancel₀ hvu
    calc (u + B) * (v + u) * (v + u) = (u + B) * (v + u) ^ 2 := by ring
      _ = 1 + b * u + B * u ^ 2 + u ^ 3 := hlin2
      _ = (b + u ^ 2) * (v + u) := hlin1.symm
  have hquad : (B ^ 2 + b) * u ^ 2 + (1 + b * B) * u + (B + b ^ 2) = 0 := by
    linear_combination
      (u + B) * hlin1 - (b + u ^ 2) * hlin3 +
        (B ^ 2 * u ^ 2 + B * u ^ 3 + B * b * u + u + B) * h2
  have hu3_of_zero (hbu0 : b + u ^ 2 = 0) : u ^ 3 = 1 := by
    have hb_eq : b = u ^ 2 := (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hbu0
    have huB0 : u + B = 0 :=
      (mul_eq_zero.mp (hlin3.trans hbu0)).resolve_right hvu
    have hB_eq : B = u := ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp huB0).symm
    have h0 : 1 + u ^ 3 = 0 := by
      have hlin1' := hlin1
      rw [hbu0, zero_mul, hb_eq, hB_eq] at hlin1'
      linear_combination -hlin1' - u ^ 3 * h2
    exact ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h0).symm
  have hprod : (1 + b * v) * (b + u ^ 2) = u ^ 2 * (1 + b * B) := by
    linear_combination b * h1 + b * h2
  exact ⟨hlin3, hquad, hu3_of_zero, hprod⟩

private lemma niho_quadratic_elimination {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    (hm : Even m) {y₁ s₁ y₂ s₂ b : K}
    (hy₁_pow : y₁ ^ 2 ^ m = y₁) (hy₁_ne : y₁ ≠ 0)
    (hs₁_norm : s₁ ^ (2 ^ m + 1) = 1) (hs₁_ne1 : s₁ ≠ 1)
    (hy₂_pow : y₂ ^ 2 ^ m = y₂) (hy₂_ne : y₂ ≠ 0)
    (hs₂_norm : s₂ ^ (2 ^ m + 1) = 1) (hs₂_ne1 : s₂ ≠ 1)
    (heq1 : y₁ * s₁ ^ 3 + y₂ * s₂ ^ 3 = 1) (heq2 : y₁ * s₁ + y₂ * s₂ = b) :
    let B := b ^ 2 ^ m
    b + s₂ ^ 4 ≠ 0 ∧
      1 + b * B ≠ 0 ∧
      (B ^ 2 + b) * (s₂ ^ 2) ^ 2 + (1 + b * B) * s₂ ^ 2 + (B + b ^ 2) = 0 ∧
      (B ^ 2 + b) * (s₁ ^ 2) ^ 2 + (1 + b * B) * s₁ ^ 2 + (B + b ^ 2) = 0 := by
  dsimp only
  have hm2 : 2 ≤ m := two_le_of_even_of_card_niho hcard hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨_, hs_sq_add_ne, _, h1_bs1, hs₁_rel⟩ :=
    niho_system_step hm hy₁_pow hs₁_norm hs₁_ne1 hy₂_pow hy₂_ne hs₂_norm heq1 heq2
  have heq1_symm : y₂ * s₂ ^ 3 + y₁ * s₁ ^ 3 = 1 := by rw [add_comm, heq1]
  have heq2_symm : y₂ * s₂ + y₁ * s₁ = b := by rw [add_comm, heq2]
  obtain ⟨-, -, -, -, hs₂_rel⟩ :=
    niho_system_step hm hy₂_pow hs₂_norm hs₂_ne1 hy₁_pow hy₁_ne hs₁_norm heq1_symm heq2_symm
  have hs₁_rel' : (b + (s₂ ^ 2) ^ 2) * s₁ ^ 2 = 1 + b ^ 2 ^ m * (s₂ ^ 2) ^ 2 := by
    simpa [← pow_mul] using hs₁_rel
  have hs₂_rel' : (b + (s₁ ^ 2) ^ 2) * s₂ ^ 2 = 1 + b ^ 2 ^ m * (s₁ ^ 2) ^ 2 := by
    simpa [← pow_mul] using hs₂_rel
  have hvu_ne : s₁ ^ 2 + s₂ ^ 2 ≠ 0 := by rwa [add_comm]
  obtain ⟨_, hquad_u, hu3_of_zero, hprod_id⟩ :=
    niho_uv_identities hvu_ne hs₁_rel' hs₂_rel'
  obtain ⟨_, hquad_v, _, _⟩ :=
    niho_uv_identities hs_sq_add_ne hs₂_rel' hs₁_rel'
  have hbu2_ne : b + s₂ ^ 4 ≠ 0 := by
    intro hbu0
    have hbu0' : b + (s₂ ^ 2) ^ 2 = 0 := by simpa [← pow_mul] using hbu0
    have hs₂_6 : s₂ ^ 6 = 1 := by simpa [← pow_mul] using hu3_of_zero hbu0'
    exact hs₂_ne1
      (eq_one_of_pow_eq_one_of_coprime_niho
        (coprime_six_two_pow_add_one_of_even hm hm0) hs₂_6 hs₂_norm)
  have h1_bB_ne : 1 + b * b ^ 2 ^ m ≠ 0 := by
    intro h0
    have hprod_id' : (1 + b * s₁ ^ 2) * (b + s₂ ^ 4) = s₂ ^ 4 * (1 + b * b ^ 2 ^ m) := by
      simpa [← pow_mul] using hprod_id
    have hmul0 : (1 + b * s₁ ^ 2) * (b + s₂ ^ 4) = 0 := by
      rw [hprod_id', h0, mul_zero]
    exact mul_ne_zero h1_bs1 hbu2_ne hmul0
  exact ⟨hbu2_ne, h1_bB_ne, hquad_u, hquad_v⟩

omit [Fintype K] in
private lemma eq_or_eq_of_quad_three {A C D u₁ u₂ u₃ : K} (hC : C ≠ 0) (h12 : u₁ + u₂ ≠ 0)
    (hq1 : A * u₁ ^ 2 + C * u₁ + D = 0)
    (hq2 : A * u₂ ^ 2 + C * u₂ + D = 0)
    (hq3 : A * u₃ ^ 2 + C * u₃ + D = 0) :
    u₃ = u₁ ∨ u₃ = u₂ := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  by_cases h1 : u₃ = u₁
  · exact Or.inl h1
  · right
    have hu13_ne : u₁ + u₃ ≠ 0 := fun h0 ↦
      h1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h0).symm
    have hdiff1 : (u₁ + u₂) * (A * (u₁ + u₂) + C) = 0 := by
      linear_combination hq1 + hq2 + (A * u₁ * u₂ - D) * h2
    have hAC1 : A * (u₁ + u₂) + C = 0 := (mul_eq_zero.mp hdiff1).resolve_left h12
    have hdiff2 : (u₁ + u₃) * (A * (u₁ + u₃) + C) = 0 := by
      linear_combination hq1 + hq3 + (A * u₁ * u₃ - D) * h2
    have hAC2 : A * (u₁ + u₃) + C = 0 := (mul_eq_zero.mp hdiff2).resolve_left hu13_ne
    have hA_ne : A ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_add] at hAC1
      exact hC hAC1
    have hsum_eq : u₁ + u₃ = u₁ + u₂ :=
      mul_left_cancel₀ hA_ne (add_right_cancel (hAC2.trans hAC1.symm))
    exact add_left_cancel hsum_eq

/-- **Fiber bound of Theorem 2.6**: over a finite field $K$ of characteristic
$2$ and cardinality $2^{2m}$ with $m$ even, for every $b \neq 1$, the differential equation
$(x + 1)^{(2^m - 1)((2^m + 2)/3) + 1} + x^{(2^m - 1)((2^m + 2)/3) + 1} = b$ has at most $2$
solutions in $K$. -/
theorem diffTableCount_pow_niho_le_two {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    (hm : Even m) {b : K} (hb1 : b ≠ 1) :
    Function.diffTableCount (fun x : K ↦ x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)) 1 b ≤ 2 := by
  set d := (2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1
  rw [diffTableCount_one_le_two_iff]
  intro x₁ x₂ hx₁ hx₂
  have hnot_sub {x : K} (hsol : (x + 1) ^ d + x ^ d = b) :
      x ^ 2 ^ m ≠ x ∧ (x + 1) ^ 2 ^ m ≠ x + 1 := by
    have hx_ns : x ^ 2 ^ m ≠ x := fun hsub ↦
      hb1 (hsol.symm.trans (diff_pow_niho_of_subfield hsub))
    refine ⟨hx_ns, fun hx1_sub ↦ hx_ns ?_⟩
    rw [add_pow_expChar_pow, one_pow] at hx1_sub
    exact add_right_cancel hx1_sub
  obtain ⟨hx₁_ns, hx₁1_ns⟩ := hnot_sub hx₁
  obtain ⟨hx₂_ns, hx₂1_ns⟩ := hnot_sub hx₂
  obtain ⟨hy₁_pow, hy₁_ne, hs₁_norm, hs₁_ne0, hs₁_ne1, hu₁_eq, hud₁_eq⟩ :=
    niho_polar_decomp hcard hm hx₁_ns
  obtain ⟨hy₂_pow, hy₂_ne, hs₂_norm, hs₂_ne0, hs₂_ne1, hu₂_eq, hud₂_eq⟩ :=
    niho_polar_decomp hcard hm hx₁1_ns
  obtain ⟨hy₁'_pow, hy₁'_ne, hs₁'_norm, _, hs₁'_ne1, hu₁'_eq, hud₁'_eq⟩ :=
    niho_polar_decomp hcard hm hx₂_ns
  obtain ⟨hy₂'_pow, hy₂'_ne, hs₂'_norm, _, hs₂'_ne1, hu₂'_eq, hud₂'_eq⟩ :=
    niho_polar_decomp hcard hm hx₂1_ns
  set y₁ := (x₁ ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)
  set s₁ := (x₁ / y₁) ^ ((2 ^ m + 2) / 3)
  set y₂ := ((x₁ + 1) ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)
  set s₂ := ((x₁ + 1) / y₂) ^ ((2 ^ m + 2) / 3)
  set y₁' := (x₂ ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)
  set s₁' := (x₂ / y₁') ^ ((2 ^ m + 2) / 3)
  set y₂' := ((x₂ + 1) ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)
  set s₂' := ((x₂ + 1) / y₂') ^ ((2 ^ m + 2) / 3)
  have heq1 : y₁ * s₁ ^ 3 + y₂ * s₂ ^ 3 = 1 := by
    rw [hu₁_eq, hu₂_eq, ← add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
  have heq2 : y₁ * s₁ + y₂ * s₂ = b := by
    rw [← hud₁_eq, ← hud₂_eq, add_comm]
    exact hx₁
  have heq1' : y₁' * s₁' ^ 3 + y₂' * s₂' ^ 3 = 1 := by
    rw [hu₁'_eq, hu₂'_eq, ← add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
  have heq2' : y₁' * s₁' + y₂' * s₂' = b := by
    rw [← hud₁'_eq, ← hud₂'_eq, add_comm]
    exact hx₂
  obtain ⟨_, hs_sq_add_ne, hy₂_eq, _, hs₁_rel⟩ :=
    niho_system_step hm hy₁_pow hs₁_norm hs₁_ne1 hy₂_pow hy₂_ne hs₂_norm heq1 heq2
  have heq1_symm : y₂ * s₂ ^ 3 + y₁ * s₁ ^ 3 = 1 := by rw [add_comm, heq1]
  have heq2_symm : y₂ * s₂ + y₁ * s₁ = b := by rw [add_comm, heq2]
  obtain ⟨_, hs_sq_add_ne_symm, hy₁_eq, _, hs₂_rel⟩ :=
    niho_system_step hm hy₂_pow hs₂_norm hs₂_ne1 hy₁_pow hy₁_ne hs₁_norm heq1_symm heq2_symm
  obtain ⟨_, _, hy₂'_eq, _, hs₁'_rel⟩ :=
    niho_system_step hm hy₁'_pow hs₁'_norm hs₁'_ne1 hy₂'_pow hy₂'_ne hs₂'_norm heq1' heq2'
  obtain ⟨hbu2_ne, h1_bB_ne, hquad_u, hquad_v⟩ :=
    niho_quadratic_elimination hcard hm hy₁_pow hy₁_ne hs₁_norm hs₁_ne1 hy₂_pow hy₂_ne
      hs₂_norm hs₂_ne1 heq1 heq2
  obtain ⟨hbu1_ne, -, -, -⟩ :=
    niho_quadratic_elimination hcard hm hy₂_pow hy₂_ne hs₂_norm hs₂_ne1 hy₁_pow hy₁_ne
      hs₁_norm hs₁_ne1 heq1_symm heq2_symm
  obtain ⟨_, _, hquad_u', _⟩ :=
    niho_quadratic_elimination hcard hm hy₁'_pow hy₁'_ne hs₁'_norm hs₁'_ne1 hy₂'_pow hy₂'_ne
      hs₂'_norm hs₂'_ne1 heq1' heq2'
  rcases eq_or_eq_of_quad_three h1_bB_ne hs_sq_add_ne hquad_u hquad_v hquad_u' with hu_eq | hv_eq
  · left
    have hs₂_eq : s₂' = s₂ := CharTwo.eq_of_sq_eq_of_sq_eq hu_eq rfl
    have hs₁_sq_eq : s₁' ^ 2 = s₁ ^ 2 := by
      apply mul_left_cancel₀ hbu2_ne
      rw [hs₂_eq] at hs₁'_rel
      exact hs₁'_rel.trans hs₁_rel.symm
    have hy₂_eq' : y₂' = y₂ := by
      apply mul_left_cancel₀ (mul_ne_zero hs₂_ne0 hs_sq_add_ne)
      have hrew : s₂ * (s₂ ^ 2 + s₁ ^ 2) * y₂' = 1 + b * s₁ ^ 2 := by
        rw [← hs₂_eq, ← hs₁_sq_eq]
        exact hy₂'_eq
      exact hrew.trans hy₂_eq.symm
    have hx1_eq : x₂ + 1 = x₁ + 1 := by
      rw [← hu₂'_eq, ← hu₂_eq, hy₂_eq', hs₂_eq]
    exact add_right_cancel hx1_eq
  · right
    have hs₂_eq : s₂' = s₁ := CharTwo.eq_of_sq_eq_of_sq_eq hv_eq rfl
    have hs₁_sq_eq : s₁' ^ 2 = s₂ ^ 2 := by
      apply mul_left_cancel₀ hbu1_ne
      rw [hs₂_eq] at hs₁'_rel
      exact hs₁'_rel.trans hs₂_rel.symm
    have hy₂_eq' : y₂' = y₁ := by
      apply mul_left_cancel₀ (mul_ne_zero hs₁_ne0 hs_sq_add_ne_symm)
      have hrew : s₁ * (s₁ ^ 2 + s₂ ^ 2) * y₂' = 1 + b * s₂ ^ 2 := by
        rw [← hs₂_eq, ← hs₁_sq_eq]
        exact hy₂'_eq
      exact hrew.trans hy₁_eq.symm
    have hx1_eq : x₂ + 1 = x₁ := by
      rw [← hu₂'_eq, ← hu₁_eq, hy₂_eq', hs₂_eq]
    rw [← hx1_eq, add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, add_zero]

/-- **Theorem 2.6**: let $K$ be a finite field of characteristic $2$ and
cardinality $2^{2m}$ with $m$ even, and let $j = (2^m + 2) / 3$. Then the Niho-type power function
$\mathcal{F}_2(x) = x^{(2^m - 1) j + 1}$ is locally-APN over $K$. -/
theorem isLocallyAPN_pow_niho {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) :
    IsLocallyAPN (fun x : K ↦ x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)) :=
  isLocallyAPN_iff.mpr fun _ _ hb1 ↦ diffTableCount_pow_niho_le_two hcard hm hb1

/-- At $b = 0$, the differential equation
$(x + 1)^{(2^m - 1)((2^m + 2)/3) + 1} + x^{(2^m - 1)((2^m + 2)/3) + 1} = 0$ over
$\mathbb{F}_{2^{2m}}$ ($m$ even) has no solutions in $K$ (`Function.diffTableCount = 0`), because
$x \mapsto x^d$ is a bijection on $K$. -/
theorem diffTableCount_pow_niho_zero {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) :
    Function.diffTableCount (fun x : K ↦ x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)) 1 0 = 0 := by
  set d := (2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1
  have hperm : (X ^ d : K[X]).IsPermutation := by
    rw [isPermutation_X_pow_iff (Nat.succ_pos _), Nat.card_eq_fintype_card, hcard]
    exact coprime_niho_exponent hm
  rw [diffTableCount_eq_natCard_add]
  have : IsEmpty {x : K // (x + 1) ^ d + x ^ d = 0} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have heq : (X ^ d : K[X]).eval (x + 1) = (X ^ d : K[X]).eval x := by
      simp only [eval_pow, eval_X]
      exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hx
    exact CharTwo.ne_add_of_ne_zero (one_ne_zero : (1 : K) ≠ 0) x (hperm.1 heq).symm
  exact Nat.card_of_isEmpty

/-- Characterization of the $b = 1$ differential fiber for the Niho-type power function
$\mathcal{F}_2(x) = x^{(2^m - 1)((2^m + 2)/3) + 1}$ over $\mathbb{F}_{2^{2m}}$ ($m$ even):
$(x + 1)^d + x^d = 1$ holds if and only if $x^{2^m} = x$. -/
theorem pow_niho_add_eq_one_iff {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m)
    (x : K) :
    (x + 1) ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) +
      x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = 1 ↔
      x ^ 2 ^ m = x := by
  refine ⟨fun hsol ↦ ?_, diff_pow_niho_of_subfield⟩
  by_contra hx_ns
  have hx1_ns : (x + 1) ^ 2 ^ m ≠ x + 1 := by
    rw [add_pow_expChar_pow, one_pow]
    exact fun h ↦ hx_ns (add_right_cancel h)
  obtain ⟨hy₁_pow, hy₁_ne, hs₁_norm, -, hs₁_ne1, hu₁_eq, hud₁_eq⟩ :=
    niho_polar_decomp hcard hm hx_ns
  obtain ⟨hy₂_pow, hy₂_ne, hs₂_norm, -, hs₂_ne1, hu₂_eq, hud₂_eq⟩ :=
    niho_polar_decomp hcard hm hx1_ns
  have heq1 : (x ^ (2 ^ m + 1)) ^ 2 ^ (m - 1) *
      ((x / (x ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)) ^ ((2 ^ m + 2) / 3)) ^ 3 +
      ((x + 1) ^ (2 ^ m + 1)) ^ 2 ^ (m - 1) *
      (((x + 1) / ((x + 1) ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)) ^ ((2 ^ m + 2) / 3)) ^ 3 = 1 := by
    rw [hu₁_eq, hu₂_eq, ← add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
  have heq2 : (x ^ (2 ^ m + 1)) ^ 2 ^ (m - 1) *
      (x / (x ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)) ^ ((2 ^ m + 2) / 3) +
      ((x + 1) ^ (2 ^ m + 1)) ^ 2 ^ (m - 1) *
      ((x + 1) / ((x + 1) ^ (2 ^ m + 1)) ^ 2 ^ (m - 1)) ^ ((2 ^ m + 2) / 3) = 1 := by
    rw [← hud₁_eq, ← hud₂_eq, add_comm]
    exact hsol
  obtain ⟨-, h1_bB_ne, -, -⟩ :=
    niho_quadratic_elimination hcard hm hy₁_pow hy₁_ne hs₁_norm hs₁_ne1 hy₂_pow hy₂_ne
      hs₂_norm hs₂_ne1 heq1 heq2
  rw [one_pow, mul_one, TauCeti.add_self_eq_zero_of_charTwo K] at h1_bB_ne
  exact h1_bB_ne rfl

/-- At $b = 1$, the differential equation
$(x + 1)^{(2^m - 1)((2^m + 2)/3) + 1} + x^{(2^m - 1)((2^m + 2)/3) + 1} = 1$ over
$\mathbb{F}_{2^{2m}}$ ($m$ even) has exactly $2^m$ solutions in $K$, namely the subfield
$\{x \in K \mid x^{2^m} = x\}$. -/
theorem diffTableCount_pow_niho_one {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) :
    Function.diffTableCount
      (fun x : K ↦ x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)) 1 1 = 2 ^ m := by
  classical
  rw [diffTableCount_eq_card_filter_add]
  have hfilter :
      (univ.filter fun x : K ↦
        (x + 1) ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) +
          x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1) = 1) =
        univ.filter fun x : K ↦ x ^ 2 ^ m = x := by
    ext x
    simp only [mem_filter, mem_univ, true_and, pow_niho_add_eq_one_iff hcard hm]
  rw [hfilter, card_filter_pow_two_pow_eq_self hcard]

/-- **Proposition 2.7** (lines 553–555): let $K$ be a finite field of characteristic $2$ and
cardinality $2^{2m}$ with $m$ even, and let $j = (2^m + 2) / 3$. Then the differential uniformity
of $\mathcal{F}_2(x) = x^{(2^m - 1) j + 1}$ is $2^m$. -/
theorem differentialUniformity_pow_niho {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    (hm : Even m) :
    Function.differentialUniformity
      (fun x : K ↦ x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)) = 2 ^ m := by
  have hm2 : 2 ≤ m := two_le_of_even_of_card_niho hcard hm
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  rw [differentialUniformity_pow_eq_iff]
  refine ⟨fun b ↦ ?_, ⟨1, diffTableCount_pow_niho_one hcard hm⟩⟩
  by_cases hb1 : b = 1
  · subst hb1
    exact (diffTableCount_pow_niho_one hcard hm).le
  · exact (diffTableCount_pow_niho_le_two hcard hm hb1).trans (by omega)

/-- Over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$ with $m$ even, the
locally-APN Niho-type power function $\mathcal{F}_2(x) = x^{(2^m - 1)((2^m + 2)/3) + 1}$ is not
APN. -/
theorem not_isAPN_pow_niho {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) :
    ¬ Function.IsAPN (fun x : K ↦ x ^ ((2 ^ m - 1) * ((2 ^ m + 2) / 3) + 1)) := by
  have hm2 : 2 ≤ m := two_le_of_even_of_card_niho hcard hm
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  rw [isAPN_iff_differentialUniformity_eq_two, differentialUniformity_pow_niho hcard hm]
  omega

end NihoClass

/-! ### Concrete Intended-Domain Benchmark over $\mathbb{F}_{2^8}$ ($m = 4, j = 6, d = 91$) -/

section Benchmark

/-- Concrete benchmark for Theorem 2.6 and Proposition 2.7 on $\mathbb{F}_{2^8}$ ($m = 4, j = 6$,
Niho exponent $d = 15 \cdot 6 + 1 = 91$): $x \mapsto x^{91}$ on `GaloisField 2 8` is locally-APN,
has differential uniformity $16$, and is not APN. -/
theorem isLocallyAPN_galoisField_two_eight_pow_ninetyOne :
    IsLocallyAPN (fun x : GaloisField 2 8 ↦ x ^ 91) ∧
      Function.differentialUniformity (fun x : GaloisField 2 8 ↦ x ^ 91) = 16 ∧
      ¬ Function.IsAPN (fun x : GaloisField 2 8 ↦ x ^ 91) := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ (2 * 4) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  have hm : Even 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using isLocallyAPN_pow_niho hcard hm
  · simpa using differentialUniformity_pow_niho hcard hm
  · simpa using not_isAPN_pow_niho hcard hm

end Benchmark

end Papers.arxiv_2209_13456

end
