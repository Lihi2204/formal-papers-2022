module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kaleyski, Kjetil Nesheim,
   Pantelimon Stănică, "An infinite family of 0-APN monomials with two parameters",
   arXiv:2211.13485 (v1), https://arxiv.org/abs/2211.13485. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Papers.arxiv_2211_13485.Defs

import Mathlib.Algebra.CharP.Frobenius

/-!
# Cyclotomic Equivalence of Power Functions, Weight Invariance, and CCZ-Equivalence

Formalizes $2$-cyclotomic coset membership and cyclotomic equivalence of power-function exponents
modulo $2^n - 1$ via `ZMod.cyclotomicCoset`, binary Hamming weight (`Nat.popcount`) invariance
across $2$-cyclotomic cosets modulo $2^n - 1$, and the lift from cyclotomic equivalence to
Carlet–Charpin–Zinoviev equivalence `Function.IsCCZEquiv` (and hence differential-uniformity and
`Function.IsAPN` invariance) for positive exponents over $\mathbb{F}_{2^n}$.

## Main declarations

* `Papers.«arxiv-2211.13485».InSameCyclotomicCoset`,
  `Papers.«arxiv-2211.13485».InSameCyclotomicCoset.popcount_mod_eq`: $2$-cyclotomic coset
  equivalence modulo $2^n - 1$ and preservation of `(· % (2 ^ n - 1)).popcount`.
* `Papers.«arxiv-2211.13485».IsCyclotomicEquivalent`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_iff`,
  `Papers.«arxiv-2211.13485».IsCyclotomicEquivalent.isCCZEquiv`,
  `Papers.«arxiv-2211.13485».IsCyclotomicEquivalent.differentialUniformity_eq`,
  `Papers.«arxiv-2211.13485».IsCyclotomicEquivalent.isAPN_iff`: cyclotomic equivalence of monomial
  exponents modulo $2^n - 1$, its symmetric characterization, equivalence-relation properties, lift
  to `Function.IsCCZEquiv` on `monomialFun`, and invariance of `Function.differentialUniformity`
  and `Function.IsAPN`.

## Source correspondence

* `main.tex` (`arXiv:2211.13485v1`):
  * Section 2 (`main.tex:273-284`) — CCZ-equivalence and cyclotomic equivalence of monomials.
  * Section 4 (`main.tex:442, 451`) — Coset binary-weight invariance and splitting into direct and
    inverse cyclotomic coset branches.
-/

public section

namespace Papers.arxiv_2211_13485

open Polynomial

private theorem charP_gf_two (n : ℕ) : CharP (GaloisField 2 n) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 n)).injective 2

private theorem add_self_gf_two {n : ℕ} (x : GaloisField 2 n) : x + x = 0 := by
  let _ := charP_gf_two n
  exact CharTwo.add_self_eq_zero x

private theorem sub_eq_add_gf_two {n : ℕ} (x y : GaloisField 2 n) : x - y = x + y := by
  let _ := charP_gf_two n
  exact CharTwo.sub_eq_add x y

/-! ### $2$-cyclotomic cosets modulo $2^n - 1$ and binary weight invariance -/

/-- Two exponents $d$ and $e$ lie in the same $2$-cyclotomic coset modulo $2^n - 1$ if
$(e \bmod (2^n - 1)) \in C_{2, 2^n - 1}(d \bmod (2^n - 1))$. -/
def InSameCyclotomicCoset (n d e : ℕ) : Prop :=
  (e : ZMod (2 ^ n - 1)) ∈ ZMod.cyclotomicCoset (2 ^ n - 1) 2 (d : ZMod (2 ^ n - 1))

lemma inSameCyclotomicCoset_def (n d e : ℕ) :
    InSameCyclotomicCoset n d e =
      ((e : ZMod (2 ^ n - 1)) ∈ ZMod.cyclotomicCoset (2 ^ n - 1) 2 (d : ZMod (2 ^ n - 1))) := by
  rfl

private theorem neZero_two_pow_sub_one {n : ℕ} (hn : 0 < n) : NeZero (2 ^ n - 1) :=
  ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn.ne')⟩

private theorem coprime_two_two_pow_sub_one {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hdvd
  have hpow : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have h1 : 2 ∣ 2 ^ n - (2 ^ n - 1) := Nat.dvd_sub hpow hdvd
  have hsub : 2 ^ n - (2 ^ n - 1) = 1 := by
    have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [hsub] at h1
  omega

/-- For $0 < n$, $d$ and $e$ lie in the same $2$-cyclotomic coset modulo $2^n - 1$ if and only if
$2^a d \equiv e \pmod{2^n - 1}$ for some $a \in \mathbb{N}$. -/
theorem inSameCyclotomicCoset_iff {n d e : ℕ} (hn : 0 < n) :
    InSameCyclotomicCoset n d e ↔
      ∃ a : ℕ, (2 : ZMod (2 ^ n - 1)) ^ a * (d : ZMod (2 ^ n - 1)) = (e : ZMod (2 ^ n - 1)) := by
  let _ := neZero_two_pow_sub_one hn
  rw [inSameCyclotomicCoset_def, ZMod.mem_cyclotomicCoset]
  refine exists_congr fun a ↦ ?_
  rw [Nat.cast_ofNat, mul_comm, eq_comm]

theorem inSameCyclotomicCoset_iff_modEq {n d e : ℕ} (hn : 0 < n) :
    InSameCyclotomicCoset n d e ↔ ∃ a : ℕ, 2 ^ a * d ≡ e [MOD 2 ^ n - 1] := by
  rw [inSameCyclotomicCoset_iff hn]
  refine exists_congr fun a ↦ ?_
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

@[refl]
theorem InSameCyclotomicCoset.refl {n : ℕ} (hn : 0 < n) (d : ℕ) :
    InSameCyclotomicCoset n d d := by
  let _ := neZero_two_pow_sub_one hn
  exact ZMod.self_mem_cyclotomicCoset _ _ _

theorem InSameCyclotomicCoset.symm {n d e : ℕ} (hn : 0 < n)
    (h : InSameCyclotomicCoset n d e) : InSameCyclotomicCoset n e d := by
  let _ := neZero_two_pow_sub_one hn
  exact (ZMod.mem_cyclotomicCoset_comm (coprime_two_two_pow_sub_one hn)).mp h

theorem InSameCyclotomicCoset.trans {n d e f : ℕ} (hn : 0 < n)
    (hde : InSameCyclotomicCoset n d e) (hef : InSameCyclotomicCoset n e f) :
    InSameCyclotomicCoset n d f := by
  rw [inSameCyclotomicCoset_iff hn] at hde hef ⊢
  rcases hde with ⟨a, ha⟩
  rcases hef with ⟨b, hb⟩
  exact ⟨b + a, by rw [pow_add, mul_assoc, ha, hb]⟩

private theorem popcount_two_mul_mod_two_pow_sub_one {n x : ℕ} (hn : 0 < n) :
    ((2 * x) % (2 ^ n - 1)).popcount = (x % (2 ^ n - 1)).popcount := by
  have hmod : (2 * x) % (2 ^ n - 1) = (2 * (x % (2 ^ n - 1))) % (2 ^ n - 1) :=
    Nat.mul_mod 2 x (2 ^ n - 1) ▸ by simp
  rw [hmod]
  set r := x % (2 ^ n - 1)
  have hr_lt : r < 2 ^ n - 1 :=
    Nat.mod_lt x (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne'))
  by_cases h2r : 2 * r < 2 ^ n - 1
  · rw [Nat.mod_eq_of_lt h2r, Nat.popcount_two_mul]
  · have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ, mul_comm]
    have hr_ge : 2 ^ (n - 1) ≤ r := by omega
    set q := r - 2 ^ (n - 1)
    have hr_eq : r = 2 ^ (n - 1) + q := by omega
    have hq_lt : q < 2 ^ (n - 1) - 1 := by omega
    have hq_lt' : q < 2 ^ (n - 1) := by omega
    have h2r_eq : 2 * r = (2 ^ n - 1) + (2 * q + 1) := by omega
    have h2q1_lt : 2 * q + 1 < 2 ^ n - 1 := by omega
    have hmod_eq : (2 * r) % (2 ^ n - 1) = 2 * q + 1 := by
      rw [h2r_eq, Nat.add_mod_left, Nat.mod_eq_of_lt h2q1_lt]
    have hland : 2 ^ (n - 1) &&& q = 0 := by
      rw [Nat.eq_iff_testBit_eq]
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases hi : n - 1 = i
      · subst hi
        simp [Nat.testBit_lt_two_pow hq_lt']
      · simp [hi]
    have hpop_r : r.popcount = 1 + q.popcount := by
      rw [hr_eq, Nat.popcount_add_eq_iff_land_eq_zero.mpr hland, Nat.popcount_two_pow]
    rw [hmod_eq, Nat.popcount_two_mul_add_one, hpop_r, add_comm]

/-- Any two exponents in the same $2$-cyclotomic coset modulo $2^n - 1$ ($0 < n$) have equal binary
Hamming weight modulo $2^n - 1$. -/
theorem InSameCyclotomicCoset.popcount_mod_eq {n d e : ℕ} (hn : 0 < n)
    (h : InSameCyclotomicCoset n d e) :
    (d % (2 ^ n - 1)).popcount = (e % (2 ^ n - 1)).popcount := by
  rcases (inSameCyclotomicCoset_iff_modEq hn).mp h with ⟨a, ha⟩
  have ha' : (2 ^ a * d) % (2 ^ n - 1) = e % (2 ^ n - 1) := ha
  have hpow : ∀ k : ℕ, (d % (2 ^ n - 1)).popcount = ((2 ^ k * d) % (2 ^ n - 1)).popcount := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (2 ^ (k + 1) * d) % (2 ^ n - 1) = (2 * (2 ^ k * d)) % (2 ^ n - 1) := by
        rw [pow_succ', mul_assoc]
      rw [hmul, popcount_two_mul_mod_two_pow_sub_one hn, ← ih]
  rw [← ha', ← hpow a]

/-! ### Cyclotomic equivalence and bridge to `Function.IsCCZEquiv` -/

/-- Two exponents $d$ and $e$ are cyclotomic equivalent modulo $2^n - 1$ if either $2^a d \equiv e
\pmod{2^n - 1}$ for some $a \in \mathbb{N}$, or $\gcd(d, 2^n - 1) = 1$ and $2^a d^{-1} \equiv e
\pmod{2^n - 1}$ for some $a \in \mathbb{N}$. -/
def IsCyclotomicEquivalent (n d e : ℕ) : Prop :=
  InSameCyclotomicCoset n d e ∨
    (Nat.Coprime d (2 ^ n - 1) ∧
      (e : ZMod (2 ^ n - 1)) ∈
        ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((d : ZMod (2 ^ n - 1))⁻¹))

lemma isCyclotomicEquivalent_def (n d e : ℕ) :
    IsCyclotomicEquivalent n d e =
      (InSameCyclotomicCoset n d e ∨
        (Nat.Coprime d (2 ^ n - 1) ∧
          (e : ZMod (2 ^ n - 1)) ∈
            ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((d : ZMod (2 ^ n - 1))⁻¹))) := by
  rfl

theorem InSameCyclotomicCoset.isCyclotomicEquivalent {n d e : ℕ}
    (h : InSameCyclotomicCoset n d e) : IsCyclotomicEquivalent n d e :=
  Or.inl h

/-- Symmetric characterization of cyclotomic equivalence modulo $2^n - 1$: for $0 < n$, $d$ and $e$
are cyclotomic equivalent if and only if either $2^a d \equiv e \pmod{2^n - 1}$ or
$d e \equiv 2^a \pmod{2^n - 1}$ for some $a \in \mathbb{N}$. -/
theorem isCyclotomicEquivalent_iff {n d e : ℕ} (hn : 0 < n) :
    IsCyclotomicEquivalent n d e ↔
      (∃ a : ℕ, (2 : ZMod (2 ^ n - 1)) ^ a * (d : ZMod (2 ^ n - 1)) =
        (e : ZMod (2 ^ n - 1))) ∨
      (∃ a : ℕ, (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) =
        (2 : ZMod (2 ^ n - 1)) ^ a) := by
  let _ := neZero_two_pow_sub_one hn
  rw [isCyclotomicEquivalent_def, inSameCyclotomicCoset_iff hn]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hcop, he⟩
    rcases ZMod.mem_cyclotomicCoset.mp he with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [ha, Nat.cast_ofNat, ← mul_assoc,
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d _).mpr hcop), one_mul]
  · rintro ⟨a, ha⟩
    have hu2 : IsUnit ((2 : ZMod (2 ^ n - 1)) ^ a) :=
      IsUnit.pow a ((ZMod.isUnit_iff_coprime 2 _).mpr (coprime_two_two_pow_sub_one hn))
    have hud : IsUnit (d : ZMod (2 ^ n - 1)) :=
      isUnit_of_mul_isUnit_left (ha ▸ hu2)
    have hcop : Nat.Coprime d (2 ^ n - 1) := (ZMod.isUnit_iff_coprime d _).mp hud
    refine ⟨hcop, ZMod.mem_cyclotomicCoset.mpr ⟨a, ?_⟩⟩
    rw [Nat.cast_ofNat, ← ha, ← mul_assoc, ZMod.inv_mul_of_unit _ hud, one_mul]

@[refl]
theorem IsCyclotomicEquivalent.refl {n : ℕ} (hn : 0 < n) (d : ℕ) :
    IsCyclotomicEquivalent n d d :=
  (InSameCyclotomicCoset.refl hn d).isCyclotomicEquivalent

theorem IsCyclotomicEquivalent.symm {n d e : ℕ} (hn : 0 < n)
    (h : IsCyclotomicEquivalent n d e) : IsCyclotomicEquivalent n e d := by
  rcases (isCyclotomicEquivalent_iff hn).mp h with hcos | ⟨a, ha⟩
  · exact (((inSameCyclotomicCoset_iff hn).mpr hcos).symm hn).isCyclotomicEquivalent
  · exact (isCyclotomicEquivalent_iff hn).mpr (Or.inr ⟨a, by rw [mul_comm, ha]⟩)

theorem IsCyclotomicEquivalent.trans {n d e f : ℕ} (hn : 0 < n)
    (hde : IsCyclotomicEquivalent n d e) (hef : IsCyclotomicEquivalent n e f) :
    IsCyclotomicEquivalent n d f := by
  let _ := neZero_two_pow_sub_one hn
  have hu2 : IsUnit (2 : ZMod (2 ^ n - 1)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr (coprime_two_two_pow_sub_one hn)
  have h2n : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
    have hsub : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at hsub
    exact hsub
  have hinv2 : (2 : ZMod (2 ^ n - 1)) ^ (n - 1) * 2 = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, h2n]
  rcases (isCyclotomicEquivalent_iff hn).mp hde with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases (isCyclotomicEquivalent_iff hn).mp hef with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact (isCyclotomicEquivalent_iff hn).mpr
      (Or.inl ⟨b + a, by rw [pow_add, mul_assoc, ha, hb]⟩)
  · have hinv2a : ((2 : ZMod (2 ^ n - 1)) ^ (n - 1)) ^ a * 2 ^ a = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    refine (isCyclotomicEquivalent_iff hn).mpr (Or.inr ⟨(n - 1) * a + b, ?_⟩)
    rw [pow_add, pow_mul]
    calc
      (d : ZMod (2 ^ n - 1)) * f
        = (((2 : ZMod (2 ^ n - 1)) ^ (n - 1)) ^ a * 2 ^ a) * (d * f) := by
            rw [hinv2a, one_mul]
      _ = ((2 : ZMod (2 ^ n - 1)) ^ (n - 1)) ^ a * ((2 ^ a * d) * f) := by ring
      _ = ((2 : ZMod (2 ^ n - 1)) ^ (n - 1)) ^ a * 2 ^ b := by rw [ha, hb]
  · refine (isCyclotomicEquivalent_iff hn).mpr (Or.inr ⟨a + b, ?_⟩)
    rw [← hb, pow_add]
    calc
      (d : ZMod (2 ^ n - 1)) * (2 ^ b * e) = (d * e) * 2 ^ b := by ring
      _ = 2 ^ a * 2 ^ b := by rw [ha]
  · have hue : IsUnit (e : ZMod (2 ^ n - 1)) :=
      isUnit_of_mul_isUnit_right (ha ▸ IsUnit.pow a hu2)
    have hinv2a : ((2 : ZMod (2 ^ n - 1)) ^ (n - 1)) ^ a * 2 ^ a = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    have heq : (2 : ZMod (2 ^ n - 1)) ^ b * d = 2 ^ a * f := by
      apply hue.mul_right_cancel
      calc
        (2 : ZMod (2 ^ n - 1)) ^ b * d * e = 2 ^ b * (d * e) := by ring
        _ = 2 ^ b * 2 ^ a := by rw [ha]
        _ = 2 ^ a * (e * f) := by rw [hb, mul_comm]
        _ = 2 ^ a * f * e := by ring
    refine (isCyclotomicEquivalent_iff hn).mpr (Or.inl ⟨(n - 1) * a + b, ?_⟩)
    rw [pow_add, pow_mul, mul_assoc, heq, ← mul_assoc, hinv2a, one_mul]

private theorem pow_eq_of_modEq_two_pow_sub_one {n a b : ℕ} (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hmod : a ≡ b [MOD 2 ^ n - 1])
    (x : GaloisField 2 n) : x ^ a = x ^ b := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · rw [hx, zero_pow ha.ne', zero_pow hb.ne']
  · let u : (GaloisField 2 n)ˣ := Units.mk0 x hx
    have hcard : Fintype.card (GaloisField 2 n)ˣ = 2 ^ n - 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne']
    have hu_card : u ^ (2 ^ n - 1) = 1 := hcard ▸ pow_card_eq_one
    have hrem : ∀ m : ℕ, u ^ m = u ^ (m % (2 ^ n - 1)) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m (2 ^ n - 1)]
      rw [pow_add, pow_mul, hu_card, one_pow, one_mul]
    have hu_eq : u ^ a = u ^ b := by
      rw [hrem a, hrem b, hmod]
    exact congrArg Units.val hu_eq

private noncomputable def frobPowLinearEquiv (n a : ℕ) :
    GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n := by
  let _ := charP_gf_two n
  let f : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n :=
    { toFun := fun x ↦ x ^ (2 ^ a)
      map_add' := fun x y ↦ add_pow_char_pow (p := 2) x y a
      map_smul' := fun c x ↦ by
        have hc : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc with rfl | rfl
        · simp [zero_pow (Nat.two_pow_pos a).ne']
        · simp }
  refine LinearEquiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro x y hxy
  dsimp [f] at hxy
  have hsub : (x - y) ^ (2 ^ a) = 0 := by
    rw [sub_eq_add_gf_two, add_pow_char_pow (p := 2) x y a, hxy, add_self_gf_two]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Nat.two_pow_pos a).ne').mp hsub)

/-- For $0 < n$ and positive exponents $d, e > 0$, cyclotomic equivalence modulo $2^n - 1$ implies
CCZ-equivalence (`Function.IsCCZEquiv`) of $x \mapsto x^d$ and $x \mapsto x^e$ over
$\mathbb{F}_{2^n}$. -/
theorem IsCyclotomicEquivalent.isCCZEquiv {n d e : ℕ} (hn : 0 < n)
    (hd : 0 < d) (he : 0 < e) (h : IsCyclotomicEquivalent n d e) :
    Function.IsCCZEquiv (monomialFun n d) (monomialFun n e) := by
  rw [monomialFun_def, monomialFun_def]
  rcases (isCyclotomicEquivalent_iff hn).mp h with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hmod : 2 ^ a * d ≡ e [MOD 2 ^ n - 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using ha
    let L := LinearEquiv.prodCongr (LinearEquiv.refl (ZMod 2) (GaloisField 2 n))
      (frobPowLinearEquiv n a)
    refine ⟨L.toAffineEquiv, Set.ext fun ⟨x, y⟩ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨u, rfl⟩, hpair⟩
      refine ⟨x, Prod.ext rfl ?_⟩
      have hx : u = x := congrArg Prod.fst hpair
      have hy : (u ^ d) ^ (2 ^ a) = y := congrArg Prod.snd hpair
      change x ^ e = y
      rw [← hy, hx, ← pow_mul, mul_comm d (2 ^ a)]
      exact (pow_eq_of_modEq_two_pow_sub_one hn
        (Nat.mul_pos (Nat.two_pow_pos a) hd) he hmod x).symm
    · rintro ⟨u, hpair⟩
      have hx : u = x := congrArg Prod.fst hpair
      have hy : u ^ e = y := congrArg Prod.snd hpair
      refine ⟨(u, u ^ d), ⟨u, rfl⟩, Prod.ext hx ?_⟩
      change (u ^ d) ^ (2 ^ a) = y
      rw [← hy, ← pow_mul, mul_comm d (2 ^ a)]
      exact pow_eq_of_modEq_two_pow_sub_one hn
        (Nat.mul_pos (Nat.two_pow_pos a) hd) he hmod u
  · have hmod : d * e ≡ 2 ^ a [MOD 2 ^ n - 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using ha
    let _ := neZero_two_pow_sub_one hn
    have hu2 : IsUnit ((2 : ZMod (2 ^ n - 1)) ^ a) :=
      IsUnit.pow a ((ZMod.isUnit_iff_coprime 2 _).mpr (coprime_two_two_pow_sub_one hn))
    have hud : IsUnit (d : ZMod (2 ^ n - 1)) := isUnit_of_mul_isUnit_left (ha ▸ hu2)
    have hcop_d : Nat.Coprime d (2 ^ n - 1) := (ZMod.isUnit_iff_coprime d _).mp hud
    have hbij_d : Function.Bijective (fun u : GaloisField 2 n ↦ u ^ d) := by
      have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.ne'
      have hperm : (X ^ d : (GaloisField 2 n)[X]).IsPermutation :=
        (FiniteField.isPermutation_X_pow_iff hd).mpr (hcard ▸ hcop_d)
      simpa [Polynomial.isPermutation_iff] using hperm
    let L := (LinearEquiv.prodComm (ZMod 2) (GaloisField 2 n) (GaloisField 2 n)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl (ZMod 2) (GaloisField 2 n))
        (frobPowLinearEquiv n a))
    refine ⟨L.toAffineEquiv, Set.ext fun ⟨x, y⟩ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨u, rfl⟩, hpair⟩
      refine ⟨x, Prod.ext rfl ?_⟩
      have hx : u ^ d = x := congrArg Prod.fst hpair
      have hy : u ^ (2 ^ a) = y := congrArg Prod.snd hpair
      change x ^ e = y
      rw [← hy, ← hx, ← pow_mul]
      exact pow_eq_of_modEq_two_pow_sub_one hn (Nat.mul_pos hd he)
        (Nat.two_pow_pos a) hmod u
    · rintro ⟨v, hpair⟩
      have hx : v = x := congrArg Prod.fst hpair
      have hy : v ^ e = y := congrArg Prod.snd hpair
      obtain ⟨u, hu⟩ := hbij_d.2 x
      refine ⟨(u, u ^ d), ⟨u, rfl⟩, Prod.ext hu ?_⟩
      change u ^ (2 ^ a) = y
      rw [← hy, hx, ← hu, ← pow_mul]
      exact (pow_eq_of_modEq_two_pow_sub_one hn (Nat.mul_pos hd he)
        (Nat.two_pow_pos a) hmod u).symm

/-- Cyclotomic equivalence of positive exponents preserves `Function.differentialUniformity` over
$\mathbb{F}_{2^n}$. -/
theorem IsCyclotomicEquivalent.differentialUniformity_eq {n d e : ℕ} (hn : 0 < n)
    (hd : 0 < d) (he : 0 < e) (h : IsCyclotomicEquivalent n d e) :
    Function.differentialUniformity (monomialFun n d) =
      Function.differentialUniformity (monomialFun n e) :=
  (h.isCCZEquiv hn hd he).differentialUniformity_eq

/-- Cyclotomic equivalence of positive exponents preserves `Function.IsAPN` over
$\mathbb{F}_{2^n}$. -/
theorem IsCyclotomicEquivalent.isAPN_iff {n d e : ℕ} (hn : 0 < n)
    (hd : 0 < d) (he : 0 < e) (h : IsCyclotomicEquivalent n d e) :
    Function.IsAPN (monomialFun n d) ↔ Function.IsAPN (monomialFun n e) :=
  (h.isCCZEquiv hn hd he).isAPN_iff

end Papers.arxiv_2211_13485

end
