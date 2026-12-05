module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multi-recipient and
   threshold encryption based on hidden multipliers", arXiv:2210.06889 (v1),
   https://arxiv.org/abs/2210.06889, DOI: https://doi.org/10.46298/jgcc.2023.14.2.10150.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgroup Constructions and Pocklington Primality Criterion

Formalization of Section 1 of Vitaly Roman'kov, *"Multi-recipient and
threshold encryption based on hidden multipliers"* (`arXiv:2210.06889v1`), establishing the
Pocklington-type primality criterion used to generate large primes recursively and the
construction of cyclic subgroups of prescribed coprime orders in `(ZMod p)ˣ` and `(ZMod (p * q))ˣ`.

## Main declarations

- `pocklington_prime_divisor_modEq`, `pocklington_prime_divisor_modEq_int`: Proposition 1.1(1)
  (`p ≡ 1 [MOD 2 * q]` and `2 * q + 1 ≤ p` for every prime divisor `p` of `b = 1 + r * q`).
- `pocklington_isPrime`, `pocklington_isPrime_int`: Proposition 1.1(2) (primality of `b` when
  additionally `r ≤ 4 * q + 2`).
- `pocklingtonGoodBases`, `card_pocklingtonGoodBases`, `prob_pocklingtonGoodBases`,
  `card_pocklingtonBadInteriorBases`, `prob_pocklingtonBadInteriorBases_le`: Proposition 1.1(3)
  (exact witness count `r * (q - 1)` on `Icc 1 (b - 1)`, uniform witness probability `(q - 1) / q`,
  interior failure count bound `r - 2`, and interior failure probability bound `(r - 2) / (b - 3)`).
- `quadratic_prime_step`, `quadratic_prime_chain`, `exists_prime_gt_two_mul_add_one`,
  `exists_prime_dvd_sub_one`, `exists_primes_modEq_one`: quadratic growth `q_n^2 < q_{n+1}` of
  recursive Pocklington primes and Dirichlet arithmetic progression existence results for prime
  moduli `p ≡ 1 [MOD m]` and pairwise coprime primes `t_i ≡ 1 [MOD d]`.
- `subgroupGen`, `orderOf_subgroupGen`, `coprime_sub_one_of_dvd`, `coprime_add_one_of_dvd`,
  `exists_zmod_prime_subgroups`, `exists_prime_and_zmod_subgroups`: construction of cyclic
  subgroups of prescribed pairwise coprime orders `t_1, ..., t_s` and `d` in `(ZMod p)ˣ` via
  `g ^ (r / d)` and end-to-end prime-field platform existence.
- `crtUnit`, `orderOf_crtUnit`, `card_units_zmod_mul_primes`, `exists_zmod_mul_subgroups`:
  Chinese Remainder Theorem lifting to cyclic subgroups of composite orders `t_i * s_i` in
  `(ZMod (p * q))ˣ` of order `(p - 1) * (q - 1)`.

## Source correspondence

- Proposition 1.1 (, lines 99–127) ↦ `pocklington_prime_divisor_modEq`,
  `pocklington_prime_divisor_modEq_int`, `pocklington_isPrime`, `pocklington_isPrime_int`,
  `pocklingtonGoodBases`, `card_pocklingtonGoodBases`, `prob_pocklingtonGoodBases`,
  `card_pocklingtonBadInteriorBases`, `prob_pocklingtonBadInteriorBases_le`.
- Recursive prime growth and Dirichlet progression remarks (lines 163–172, 184, 289) ↦
  `quadratic_prime_step`, `quadratic_prime_chain`, `exists_prime_gt_two_mul_add_one`,
  `exists_prime_dvd_sub_one`, `exists_primes_modEq_one`.
- Prime-field cyclic subgroup generation (lines 184–188) ↦ `subgroupGen`, `orderOf_subgroupGen`,
  `coprime_sub_one_of_dvd`, `coprime_add_one_of_dvd`, `exists_zmod_prime_subgroups`,
  `exists_prime_and_zmod_subgroups`.
- Composite-modulus CRT subgroup generation (lines 191–198) ↦ `crtUnit`, `orderOf_crtUnit`,
  `card_units_zmod_mul_primes`, `exists_zmod_mul_subgroups`.

## Formalization Notes

- In the proof of Proposition 1.1(2) (`arxiv-19Feb.tex`, line 119), the upper bound display
  omits the leading `1 +` in `(4q + 2)q` before writing `= 4q^2 + 2q + 1`; the intended
  inequality `1 + r * q ≤ 1 + (4 * q + 2) * q = 4 * q^2 + 2 * q + 1 < (2 * q + 1)^2` holds
  verbatim for all `0 < q`.
-/

public section

namespace Papers.arxiv_2210_06889

/-! ### Proposition 1.1: Pocklington-type primality criterion -/

/-- **Proposition 1.1(1) (, integer-base form).**
Let `b = 1 + r * q` be odd with `q` an odd prime (so any prime divisor `p ∣ b` forces `3 ≤ b`,
`0 < r`, and `Even r`). If `a : ℤ` satisfies `a ^ (b - 1) ≡ 1 [ZMOD b]` and
`IsCoprime (a ^ r - 1) (b : ℤ)`, then every prime divisor `p` of `b` satisfies
`p ≡ 1 [MOD 2 * q]` and `2 * q + 1 ≤ p`. -/
theorem pocklington_prime_divisor_modEq_int {a : ℤ} {b p q r : ℕ}
    (hb_odd : Odd b) (hb_eq : b = 1 + r * q)
    (hq : Nat.Prime q) (hq_odd : Odd q)
    (ha_pow : a ^ (b - 1) ≡ 1 [ZMOD b]) (ha_cop : IsCoprime (a ^ r - 1) (b : ℤ))
    (hp : Nat.Prime p) (hpb : p ∣ b) :
    p ≡ 1 [MOD 2 * q] ∧ 2 * q + 1 ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ge2 : 2 ≤ b := le_trans hp.two_le (Nat.le_of_dvd (by omega) hpb)
  have hpb_int : (p : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hpb
  have ha_pow_p : a ^ (b - 1) ≡ 1 [ZMOD p] := ha_pow.of_dvd hpb_int
  have ha_cop_p : IsCoprime (a ^ r - 1) (p : ℤ) := by
    rcases ha_cop with ⟨u₁, v₁, huv₁⟩
    rcases hpb_int with ⟨c, hc⟩
    exact ⟨u₁, v₁ * c, by rw [hc] at huv₁; linear_combination huv₁⟩
  set x : ZMod p := (a : ZMod p)
  have hx_pow_b : x ^ (b - 1) = 1 := by
    have hcast : ((a ^ (b - 1) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff _ _ p).mpr ha_pow_p
    simpa [x] using hcast
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, show b - 1 = r * q by omega, zero_pow (by omega)] at hx_pow_b
    exact zero_ne_one hx_pow_b
  have hxr_ne : x ^ r ≠ 1 := by
    intro hxr1
    have hdvd : (p : ℤ) ∣ a ^ r - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa [x, sub_eq_zero] using hxr1
    have hunit : IsUnit (p : ℤ) := ha_cop_p.isUnit_of_dvd' hdvd dvd_rfl
    have hp2 : 2 ≤ p := hp.two_le
    rw [Int.isUnit_iff] at hunit
    rcases hunit with hp1 | hpm1 <;> omega
  let u : (ZMod p)ˣ := Units.mk0 x hx_ne
  have hur_ne : u ^ r ≠ 1 := fun h ↦ hxr_ne (congrArg Units.val h)
  have hur_q : (u ^ r) ^ q = 1 := by
    rw [← pow_mul, ← show b - 1 = r * q by omega]; exact Units.ext hx_pow_b
  have hord_ur : orderOf (u ^ r) = q :=
    (hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hur_q)).resolve_left
      fun h1 ↦ hur_ne (orderOf_eq_one_iff.mp h1)
  have hord_dvd_sub : orderOf u ∣ p - 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact hcard ▸ orderOf_dvd_card
  have hq_dvd : q ∣ p - 1 := dvd_trans (hord_ur ▸ orderOf_pow_dvd r) hord_dvd_sub
  rcases hb_odd.of_dvd_nat hpb with ⟨mp, hmp⟩
  rcases hq_odd with ⟨mq, hmq⟩
  have hcop2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h2q_dvd : 2 * q ∣ p - 1 := hcop2q.mul_dvd_of_dvd_of_dvd ⟨mp, by omega⟩ hq_dvd
  have hmod : p ≡ 1 [MOD 2 * q] := ((Nat.modEq_iff_dvd' hp.pos).mpr h2q_dvd).symm
  rcases h2q_dvd with ⟨k, hk⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hk_pos : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> omega
  have hge : 2 * q + 1 ≤ p := by
    have : 2 * q * 1 ≤ 2 * q * k := Nat.mul_le_mul_left (2 * q) hk_pos
    omega
  exact ⟨hmod, hge⟩

private lemma nat_base_to_int {a b r : ℕ} (hb2 : 2 ≤ b)
    (ha_pow : a ^ (b - 1) ≡ 1 [MOD b]) (ha_cop : Nat.Coprime (a ^ r - 1) b) :
    (a : ℤ) ^ (b - 1) ≡ 1 [ZMOD b] ∧ IsCoprime ((a : ℤ) ^ r - 1) (b : ℤ) := by
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow (by omega)] at ha_pow
    have : b ≤ 1 := Nat.le_of_dvd Nat.one_pos (Nat.modEq_zero_iff_dvd.mp ha_pow.symm)
    omega
  have har_pos : 1 ≤ a ^ r := Nat.one_le_pow r a (Nat.pos_of_ne_zero ha_ne)
  have hcast : ((a ^ r - 1 : ℕ) : ℤ) = (a : ℤ) ^ r - 1 := by
    rw [Nat.cast_sub har_pos]; push_cast; rfl
  refine ⟨by exact_mod_cast ha_pow, ?_⟩
  rw [← hcast]
  exact Nat.isCoprime_iff_coprime.mpr ha_cop

/-- **Proposition 1.1(1) (, natural-number base form).**
Let `b = 1 + r * q` be odd with `q` an odd prime. If `a : ℕ` satisfies
`a ^ (b - 1) ≡ 1 [MOD b]` and `Nat.Coprime (a ^ r - 1) b`, then every prime divisor `p` of `b`
satisfies `p ≡ 1 [MOD 2 * q]` and `2 * q + 1 ≤ p`. -/
theorem pocklington_prime_divisor_modEq {a b p q r : ℕ}
    (hb_odd : Odd b) (hb_eq : b = 1 + r * q)
    (hq : Nat.Prime q) (hq_odd : Odd q)
    (ha_pow : a ^ (b - 1) ≡ 1 [MOD b]) (ha_cop : Nat.Coprime (a ^ r - 1) b)
    (hp : Nat.Prime p) (hpb : p ∣ b) :
    p ≡ 1 [MOD 2 * q] ∧ 2 * q + 1 ≤ p := by
  have hb_ge2 : 2 ≤ b := le_trans hp.two_le (Nat.le_of_dvd (by omega) hpb)
  obtain ⟨ha_pow_int, ha_cop_int⟩ := nat_base_to_int hb_ge2 ha_pow ha_cop
  exact pocklington_prime_divisor_modEq_int hb_odd hb_eq hq hq_odd ha_pow_int ha_cop_int hp hpb

/-- **Proposition 1.1(2) (, integer-base form).**
Under the hypotheses of Proposition 1.1(1) for `a : ℤ` with `0 < r`, if additionally
`r ≤ 4 * q + 2`, then `b` is prime. -/
theorem pocklington_isPrime_int {a : ℤ} {b q r : ℕ}
    (hb_odd : Odd b) (hb_eq : b = 1 + r * q)
    (hq : Nat.Prime q) (hq_odd : Odd q) (hr_pos : 0 < r)
    (ha_pow : a ^ (b - 1) ≡ 1 [ZMOD b]) (ha_cop : IsCoprime (a ^ r - 1) (b : ℤ))
    (hr_le : r ≤ 4 * q + 2) :
    Nat.Prime b := by
  have hb_ge2 : 2 ≤ b := by
    have : 1 * 2 ≤ r * q := Nat.mul_le_mul hr_pos hq.two_le
    omega
  by_contra hnb
  set p₁ : ℕ := b.minFac
  have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd b
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ hnb (by rw [hm1, mul_one] at hm; exact hm ▸ hp₁)
  have hm_pos : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | hpos <;> omega
  set p₂ : ℕ := m.minFac
  have hp₂ : Nat.Prime p₂ := Nat.minFac_prime (by omega)
  have hp₁_ge : 2 * q + 1 ≤ p₁ :=
    (pocklington_prime_divisor_modEq_int hb_odd hb_eq hq hq_odd
      ha_pow ha_cop hp₁ (Nat.minFac_dvd b)).2
  have hp₂_ge : 2 * q + 1 ≤ p₂ :=
    (pocklington_prime_divisor_modEq_int hb_odd hb_eq hq hq_odd
      ha_pow ha_cop hp₂ (dvd_trans (Nat.minFac_dvd m) ⟨p₁, by linarith⟩)).2
  have hprod_le : (2 * q + 1) ^ 2 ≤ b := by
    calc (2 * q + 1) ^ 2 = (2 * q + 1) * (2 * q + 1) := sq _
      _ ≤ p₁ * p₂ := Nat.mul_le_mul hp₁_ge hp₂_ge
      _ ≤ p₁ * m := Nat.mul_le_mul_left p₁ (Nat.minFac_le hm_pos)
      _ = b := hm.symm
  have hq_pos : 0 < q := hq.pos
  have hb_lt : b < (2 * q + 1) ^ 2 := by
    have hrq : r * q ≤ (4 * q + 2) * q := Nat.mul_le_mul_right q hr_le
    nlinarith
  omega

/-- **Proposition 1.1(2) (, natural-number base form).**
Under the hypotheses of Proposition 1.1(1) for `a : ℕ` with `0 < r`, if additionally
`r ≤ 4 * q + 2`, then `b` is prime. -/
theorem pocklington_isPrime {a b q r : ℕ}
    (hb_odd : Odd b) (hb_eq : b = 1 + r * q)
    (hq : Nat.Prime q) (hq_odd : Odd q) (hr_pos : 0 < r)
    (ha_pow : a ^ (b - 1) ≡ 1 [MOD b]) (ha_cop : Nat.Coprime (a ^ r - 1) b)
    (hr_le : r ≤ 4 * q + 2) :
    Nat.Prime b := by
  have hb_ge2 : 2 ≤ b := by
    have : 1 * 2 ≤ r * q := Nat.mul_le_mul hr_pos hq.two_le
    omega
  obtain ⟨ha_pow_int, ha_cop_int⟩ := nat_base_to_int hb_ge2 ha_pow ha_cop
  exact pocklington_isPrime_int hb_odd hb_eq hq hq_odd hr_pos ha_pow_int ha_cop_int hr_le

/-- The finite set of Pocklington witness bases `a ∈ {1, ..., b - 1}` satisfying
`a ^ (b - 1) ≡ 1 [MOD b]` and `Nat.Coprime (a ^ r - 1) b`. -/
@[expose] def pocklingtonGoodBases (b r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (b - 1)).filter fun a ↦
    a ^ (b - 1) ≡ 1 [MOD b] ∧ Nat.Coprime (a ^ r - 1) b

theorem pocklingtonGoodBases_def :
    pocklingtonGoodBases = fun b r ↦
      (Finset.Icc 1 (b - 1)).filter fun a ↦
        a ^ (b - 1) ≡ 1 [MOD b] ∧ Nat.Coprime (a ^ r - 1) b := rfl

@[simp]
theorem mem_pocklingtonGoodBases {b r a : ℕ} :
    a ∈ pocklingtonGoodBases b r ↔
      1 ≤ a ∧ a ≤ b - 1 ∧ a ^ (b - 1) ≡ 1 [MOD b] ∧ Nat.Coprime (a ^ r - 1) b := by
  simp [pocklingtonGoodBases, and_assoc]

private lemma flt_of_mem_Icc {b a : ℕ} (hb : Nat.Prime b) (ha1 : 1 ≤ a) (ha2 : a ≤ b - 1) :
    a ^ (b - 1) ≡ 1 [MOD b] := by
  have : Fact b.Prime := ⟨hb⟩
  have hb2 : 2 ≤ b := hb.two_le
  have hnot_dvd : ¬ b ∣ a := fun hdvd ↦ by
    have : b ≤ a := Nat.le_of_dvd (by omega) hdvd; omega
  have ha_ne : (a : ZMod b) ≠ 0 := fun h0 ↦ hnot_dvd ((ZMod.natCast_eq_zero_iff a b).mp h0)
  rw [← ZMod.natCast_eq_natCast_iff]; push_cast
  exact ZMod.pow_card_sub_one_eq_one ha_ne

private lemma coprime_pow_sub_one_iff {b r a : ℕ} (hb : Nat.Prime b) (ha1 : 1 ≤ a) :
    Nat.Coprime (a ^ r - 1) b ↔ (a : ZMod b) ^ r ≠ 1 := by
  have : Fact b.Prime := ⟨hb⟩
  have har_pos : 1 ≤ a ^ r := Nat.one_le_pow r a (by omega)
  rw [Nat.coprime_comm, hb.coprime_iff_not_dvd, not_iff_not, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub har_pos]
  push_cast
  exact sub_eq_zero

private lemma exists_zmod_prime_gen {p : ℕ} [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- **Proposition 1.1(3) (, exact witness count).**
When `b = 1 + r * q` is prime with `0 < r` and `0 < q`, there are exactly `r * (q - 1)` bases
`a ∈ Finset.Icc 1 (b - 1)` satisfying `a ^ (b - 1) ≡ 1 [MOD b]` and `Nat.Coprime (a ^ r - 1) b`. -/
theorem card_pocklingtonGoodBases {b r q : ℕ} (hb : Nat.Prime b)
    (hb_eq : b = 1 + r * q) (hr : 0 < r) (hq : 0 < q) :
    (pocklingtonGoodBases b r).card = r * (q - 1) := by
  have : Fact b.Prime := ⟨hb⟩
  have hb2 : 2 ≤ b := hb.two_le
  obtain ⟨g, hord_g0⟩ := exists_zmod_prime_gen (p := b)
  have hord_g : orderOf g = r * q := by omega
  let φ : ℕ → ℕ := fun k ↦ ((g ^ k : (ZMod b)ˣ) : ZMod b).val
  have hφ_mem : ∀ k ∈ Finset.range (r * q), φ k ∈ Finset.Icc 1 (b - 1) := by
    intro k _
    have hval_pos : 0 < φ k := ZMod.val_pos.mpr (Units.ne_zero _)
    have hval_lt : φ k < b := ZMod.val_lt _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hφ_sub_zero : ∀ {i j : ℕ}, i ≤ j → i < r * q → j < r * q → φ i = φ j → j - i = 0 := by
    intro i j hij _ hj heq
    have hval_eq : (g ^ i : (ZMod b)ˣ) = g ^ j := Units.ext (ZMod.val_injective b heq)
    have hpow_sub : g ^ (j - i) = 1 := by rw [pow_sub _ hij, hval_eq, mul_inv_cancel]
    exact Nat.eq_zero_of_dvd_of_lt (hord_g ▸ orderOf_dvd_of_pow_eq_one hpow_sub) (by omega)
  have hφ_inj : Set.InjOn φ (Finset.range (r * q)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rcases le_total k₁ k₂ with hle | hle
    · have := hφ_sub_zero hle hk₁ hk₂ heq; omega
    · have := hφ_sub_zero hle hk₂ hk₁ heq.symm; omega
  have hφ_image : (Finset.range (r * q)).image φ = Finset.Icc 1 (b - 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩; exact hφ_mem k hk
    · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_range, Nat.card_Icc]; omega
  have hgood_image :
      ((Finset.range (r * q)).filter (fun k ↦ ¬ q ∣ k)).image φ = pocklingtonGoodBases b r := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, mem_pocklingtonGoodBases]
    constructor
    · rintro ⟨k, ⟨hk, hndvd⟩, rfl⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hφ_mem k (Finset.mem_range.mpr hk))
      refine ⟨ha1, ha2, flt_of_mem_Icc hb ha1 ha2, (coprime_pow_sub_one_iff hb ha1).mpr ?_⟩
      rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val]
      intro hpow1
      have hdvd_kr : r * q ∣ k * r :=
        hord_g ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact Units.ext hpow1)
      rw [mul_comm r q] at hdvd_kr
      exact hndvd (Nat.dvd_of_mul_dvd_mul_right hr hdvd_kr)
    · rintro ⟨ha1, ha2, _, hcop⟩
      have ha_mem : a ∈ (Finset.range (r * q)).image φ :=
        hφ_image ▸ Finset.mem_Icc.mpr ⟨ha1, ha2⟩
      rcases Finset.mem_image.mp ha_mem with ⟨k, hk, rfl⟩
      refine ⟨k, ⟨Finset.mem_range.mp hk, ?_⟩, rfl⟩
      have hne1 := (coprime_pow_sub_one_iff hb ha1).mp hcop
      rintro ⟨c, rfl⟩
      apply hne1
      rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, ← pow_mul,
        show q * c * r = (r * q) * c by ring, pow_mul, ← hord_g,
        pow_orderOf_eq_one, one_pow, Units.val_one]
  rw [← hgood_image, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
  have hmult_image :
      (Finset.range r).image (fun j ↦ j * q) = (Finset.range (r * q)).filter (fun k ↦ q ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_right hj hq, dvd_mul_left q j⟩
    · rintro ⟨hk, ⟨j, rfl⟩⟩
      rw [mul_comm r q] at hk
      exact ⟨j, Nat.lt_of_mul_lt_mul_left hk, mul_comm j q⟩
  have hcard_dvd : ((Finset.range (r * q)).filter (fun k ↦ q ∣ k)).card = r := by
    rw [← hmult_image,
      Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hq h),
      Finset.card_range]
  have hsdiff :
      (Finset.range (r * q)).filter (fun k ↦ ¬ q ∣ k) =
        Finset.range (r * q) \ (Finset.range (r * q)).filter (fun k ↦ q ∣ k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, not_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range, hcard_dvd]
  cases q with
  | zero => omega
  | succ q' => simp [Nat.mul_add]

/-- **Proposition 1.1(3) (, uniform witness probability).**
When `b = 1 + r * q` is prime with `0 < r` and `0 < q`, the proportion of bases in
`Finset.Icc 1 (b - 1)` satisfying `a ^ (b - 1) ≡ 1 [MOD b]` and `Nat.Coprime (a ^ r - 1) b`
equals `(q - 1) / q`. -/
theorem prob_pocklingtonGoodBases {b r q : ℕ} (hb : Nat.Prime b)
    (hb_eq : b = 1 + r * q) (hr : 0 < r) (hq : 0 < q) :
    ((pocklingtonGoodBases b r).card : ℚ) / (Finset.Icc 1 (b - 1)).card =
      ((q : ℚ) - 1) / (q : ℚ) := by
  have hcard_icc : (Finset.Icc 1 (b - 1)).card = r * q := by rw [Nat.card_Icc]; omega
  rw [card_pocklingtonGoodBases hb hb_eq hr hq, hcard_icc]
  have hq_cast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (Nat.succ_le_of_lt hq)
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; rw [hq_cast]; field_simp [hr_ne, hq_ne]

/-- **Proposition 1.1(3) (, interior failure bound).**
For prime `b = 1 + r * q` with `1 < r`, `Even r`, and `0 < q`, the endpoints `1` and `b - 1`
both fail `Nat.Coprime (a ^ r - 1) b`, so at most `r - 2` interior bases `a ∈ Finset.Ioo 1 (b - 1)`
fail `Nat.Coprime (a ^ r - 1) b`. -/
theorem card_pocklingtonBadInteriorBases {b r q : ℕ} (hb : Nat.Prime b)
    (hb_eq : b = 1 + r * q) (hr : 1 < r) (hr_even : Even r) (hq : 0 < q) :
    ((Finset.Ioo 1 (b - 1)).filter (fun a ↦ ¬ Nat.Coprime (a ^ r - 1) b)).card ≤ r - 2 := by
  have : Fact b.Prime := ⟨hb⟩
  have hb3 : 3 ≤ b := by have : 2 * 1 ≤ r * q := Nat.mul_le_mul hr hq; omega
  let badAll := (Finset.Icc 1 (b - 1)).filter (fun a ↦ ¬ Nat.Coprime (a ^ r - 1) b)
  let badInt := (Finset.Ioo 1 (b - 1)).filter (fun a ↦ ¬ Nat.Coprime (a ^ r - 1) b)
  have hbad1 : 1 ∈ badAll := by simp [badAll]; omega
  have hbad_end : b - 1 ∈ badAll := by
    simp only [badAll, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, le_rfl⟩, ?_⟩
    rw [coprime_pow_sub_one_iff hb (by omega), not_not]
    have hcast : ((b - 1 : ℕ) : ZMod b) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast]; exact hr_even.neg_one_pow
  have hsub : insert 1 (insert (b - 1) badInt) ⊆ badAll := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hbad1
    · rcases Finset.mem_insert.mp ha' with rfl | ha_int
      · exact hbad_end
      · simp only [badInt, Finset.mem_filter, Finset.mem_Ioo] at ha_int
        simp only [badAll, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ha_int.2⟩
  have hcard_ins : (insert 1 (insert (b - 1) badInt)).card = badInt.card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] <;> simp [badInt]; omega
  have hbadAll_eq : badAll = Finset.Icc 1 (b - 1) \ pocklingtonGoodBases b r := by
    ext a
    simp only [badAll, mem_pocklingtonGoodBases, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1, fun hg ↦ h.2 hg.2.2.2⟩,
      fun h ↦ ⟨h.1, fun hc ↦ h.2 ⟨h.1.1, h.1.2, flt_of_mem_Icc hb h.1.1 h.1.2, hc⟩⟩⟩
  have hsub_good : pocklingtonGoodBases b r ⊆ Finset.Icc 1 (b - 1) := Finset.filter_subset _ _
  have hcard_badAll : badAll.card = r := by
    rw [hbadAll_eq, Finset.card_sdiff_of_subset hsub_good,
      card_pocklingtonGoodBases hb hb_eq (by omega) hq, Nat.card_Icc]
    have hsub_eq : b - 1 + 1 - 1 = r * q := by omega
    rw [hsub_eq]; cases q with | zero => omega | succ q' => simp [Nat.mul_add]
  have hle : badInt.card + 2 ≤ r := by
    rw [← hcard_ins, ← hcard_badAll]; exact Finset.card_le_card hsub
  change badInt.card ≤ r - 2; omega

/-- **Proposition 1.1(3) (, interior failure probability bound).**
For prime `b = 1 + r * q` with `1 < r`, `Even r`, and `1 < q`, the proportion of failing interior
bases in `Finset.Ioo 1 (b - 1)` is at most `(r - 2) / (b - 3)`, which is strictly less than
`1 / q`. -/
theorem prob_pocklingtonBadInteriorBases_le {b r q : ℕ} (hb : Nat.Prime b)
    (hb_eq : b = 1 + r * q) (hr : 1 < r) (hr_even : Even r) (hq : 1 < q) :
    (((Finset.Ioo 1 (b - 1)).filter (fun a ↦ ¬ Nat.Coprime (a ^ r - 1) b)).card : ℚ) /
        (Finset.Ioo 1 (b - 1)).card ≤ ((r : ℚ) - 2) / ((b : ℚ) - 3) ∧
      ((r : ℚ) - 2) / ((b : ℚ) - 3) < 1 / (q : ℚ) := by
  have hcard_le := card_pocklingtonBadInteriorBases hb hb_eq hr hr_even (by omega)
  have hb4 : 4 ≤ b := by have : 2 * 2 ≤ r * q := Nat.mul_le_mul hr hq; omega
  have hioo : (Finset.Ioo 1 (b - 1)).card = b - 3 := by rw [Nat.card_Ioo]; omega
  have hioo_cast : ((Finset.Ioo 1 (b - 1)).card : ℚ) = (b : ℚ) - 3 := by
    rw [hioo, Nat.cast_sub (by omega)]; norm_num
  have hden_pos : (0 : ℚ) < (b : ℚ) - 3 := by
    have : (4 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb4
    linarith
  have hr_cast : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have h1 : (((Finset.Ioo 1 (b - 1)).filter (fun a ↦ ¬ Nat.Coprime (a ^ r - 1) b)).card : ℚ) /
      (Finset.Ioo 1 (b - 1)).card ≤ ((r : ℚ) - 2) / ((b : ℚ) - 3) := by
    rw [hioo_cast]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    rw [← hr_cast]
    exact_mod_cast hcard_le
  have h2 : ((r : ℚ) - 2) / ((b : ℚ) - 3) < 1 / (q : ℚ) := by
    rw [div_lt_div_iff₀ hden_pos hq_pos, one_mul]
    have hb_q : (b : ℚ) = 1 + (r : ℚ) * (q : ℚ) := by exact_mod_cast hb_eq
    have hq_gt : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    nlinarith
  exact ⟨h1, h2⟩

/-! ### Recursive prime growth and Dirichlet progression -/

/-- Each recursive Pocklington step `b = 1 + r * q` (`q ≤ r`, `0 < q`) satisfies `q ^ 2 < b`. -/
theorem quadratic_prime_step {b q r : ℕ} (hb : b = 1 + r * q) (hqr : q ≤ r) (hq : 0 < q) :
    q ^ 2 < b := by
  nlinarith

/-- Any sequence `q : ℕ → ℕ` generated recursively by `q (n + 1) = 1 + r * q n` with `r ≥ q n`
and `0 < q 0` grows at least quadratically: `(q n) ^ 2 < q (n + 1)` for every `n`. -/
theorem quadratic_prime_chain {q : ℕ → ℕ} (hq0 : 0 < q 0)
    (hstep : ∀ n, ∃ r ≥ q n, q (n + 1) = 1 + r * q n) :
    ∀ n, (q n) ^ 2 < q (n + 1) := by
  have hpos : ∀ n, 0 < q n := by
    intro n; induction n with
    | zero => exact hq0
    | succ n ih => rcases hstep n with ⟨r, hqr, hqn⟩; nlinarith
  intro n; rcases hstep n with ⟨r, hqr, hqn⟩; exact quadratic_prime_step hqn hqr (hpos n)

/-- By Dirichlet's theorem on primes in arithmetic progressions, for every `q ≥ 1` and bound `N`,
there exists `t : ℕ` such that `N < 2 * q * t + 1` and `2 * q * t + 1` is prime. -/
theorem exists_prime_gt_two_mul_add_one {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∃ t : ℕ, N < 2 * q * t + 1 ∧ Nat.Prime (2 * q * t + 1) := by
  have : NeZero (2 * q) := ⟨by omega⟩
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 2 * q) (a := 1) isUnit_one (max N 1)
  have hN_lt : N < p := lt_of_le_of_lt (le_max_left N 1) hp_gt
  have h1_lt : 1 < p := lt_of_le_of_lt (le_max_right N 1) hp_gt
  have hmod_nat : p ≡ 1 [MOD 2 * q] := by rw [← ZMod.natCast_eq_natCast_iff]; simpa using hp_mod
  rcases (Nat.modEq_iff_dvd' (by omega)).mp hmod_nat.symm with ⟨t, ht⟩
  exact ⟨t, by omega, by rwa [show 2 * q * t + 1 = p by omega]⟩

/-- By Dirichlet's theorem, for every modulus `m ≥ 1` and bound `N`, there exists a prime `p > N`
satisfying `m ∣ p - 1` (so `p = 1 + m * r'` for some `r'`, as used in Section 1 and Section 3). -/
theorem exists_prime_dvd_sub_one {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ m ∣ p - 1 := by
  obtain ⟨t, hgt, hp⟩ := exists_prime_gt_two_mul_add_one hm N
  refine ⟨2 * m * t + 1, hgt, hp, ⟨2 * t, ?_⟩⟩
  rw [Nat.add_sub_cancel]
  ring

/-- By Dirichlet's theorem, for any modulus `d ≥ 1` and count `s`, there exist `s` pairwise
coprime primes `t : Fin s → ℕ` such that `t i ≡ 1 [MOD d]` and `Nat.Coprime (t i) d` for all `i`
(Section 3, Version 2 setup, line 289). -/
theorem exists_primes_modEq_one {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    ∃ t : Fin s → ℕ, (∀ i, Nat.Prime (t i)) ∧
      Pairwise (Function.onFun Nat.Coprime t) ∧
      (∀ i, t i ≡ 1 [MOD d]) ∧ (∀ i, Nat.Coprime (t i) d) := by
  have hstep : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ p ≡ 1 [MOD d] := by
    intro N
    obtain ⟨p, hgt, hp, hdvd⟩ := exists_prime_dvd_sub_one hd N
    exact ⟨p, hgt, hp, ((Nat.modEq_iff_dvd' hp.pos).mpr hdvd).symm⟩
  let seq : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep prev).choose
  have hprime : ∀ k, Nat.Prime (seq k) := by
    intro k
    cases k with
    | zero => exact (hstep 0).choose_spec.2.1
    | succ k => exact (hstep (seq k)).choose_spec.2.1
  have hmod : ∀ k, seq k ≡ 1 [MOD d] := by
    intro k
    cases k with
    | zero => exact (hstep 0).choose_spec.2.2
    | succ k => exact (hstep (seq k)).choose_spec.2.2
  have hmono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (seq k)).choose_spec.1
  refine ⟨fun i ↦ seq i.val, fun i ↦ hprime i.val, ?_, fun i ↦ hmod i.val, fun i ↦ ?_⟩
  · intro i j hij
    have hne : seq i.val ≠ seq j.val := fun h ↦ hij (Fin.ext (hmono.injective h))
    exact (Nat.coprime_primes (hprime i.val) (hprime j.val)).mpr hne
  · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod i.val, ← Nat.gcd_rec, Nat.gcd_one_right]

/-! ### Cyclic subgroup construction in `(ZMod p)ˣ` -/

/-- Element `g ^ (r / d)` generating a cyclic subgroup of order `d` in a group of order `r`
with generator `g`. -/
@[expose] def subgroupGen {K : Type*} [Group K] (g : K) (r d : ℕ) : K :=
  g ^ (r / d)

theorem subgroupGen_def {K : Type*} [Group K] :
    (subgroupGen : K → ℕ → ℕ → K) = fun g r d ↦ g ^ (r / d) := rfl

@[simp]
theorem subgroupGen_apply {K : Type*} [Group K] (g : K) (r d : ℕ) :
    subgroupGen g r d = g ^ (r / d) := rfl

/-- If `d ∣ orderOf g` and `0 < orderOf g`, then `subgroupGen g (orderOf g) d` has exact
order `d`, and the cyclic subgroup `Subgroup.zpowers (subgroupGen g (orderOf g) d)` has
cardinality `d`. -/
theorem orderOf_subgroupGen {K : Type*} [Group K] (g : K) {d : ℕ}
    (hord : 0 < orderOf g) (hd : d ∣ orderOf g) :
    orderOf (subgroupGen g (orderOf g) d) = d ∧
      Nat.card (Subgroup.zpowers (subgroupGen g (orderOf g) d)) = d := by
  have h1 : orderOf (subgroupGen g (orderOf g) d) = d :=
    orderOf_pow_orderOf_div (Nat.ne_of_gt hord) hd
  exact ⟨h1, by rw [Nat.card_zpowers, h1]⟩

/-- For `t_i ∣ t` with `1 ≤ t`, `d = t - 1` is coprime to `t_i`. -/
theorem coprime_sub_one_of_dvd {t t_i : ℕ} (ht : 1 ≤ t) (hdvd : t_i ∣ t) :
    Nat.Coprime (t - 1) t_i :=
  ((Nat.coprime_self_sub_left ht).mpr (Nat.coprime_one_left t)).coprime_dvd_right hdvd

/-- For `t_i ∣ t`, `d = t + 1` is coprime to `t_i`. -/
theorem coprime_add_one_of_dvd {t t_i : ℕ} (hdvd : t_i ∣ t) :
    Nat.Coprime (t + 1) t_i :=
  ((Nat.coprime_self_add_left.mpr (Nat.coprime_one_left t)).coprime_dvd_right hdvd)

/-- Given a prime `p`, pairwise coprime orders `t : Fin s → ℕ`, and `d : ℕ` coprime to each `t i`
such that `d * (∏ i, t i) ∣ p - 1`, there exist elements `u : Fin s → (ZMod p)ˣ` and
`f₀ : (ZMod p)ˣ` with `orderOf (u i) = t i` and `orderOf f₀ = d`, generating cyclic subgroups with
pairwise trivial intersection. -/
theorem exists_zmod_prime_subgroups {p s : ℕ} [Fact p.Prime]
    {t : Fin s → ℕ} {d : ℕ}
    (ht_pair : Pairwise (fun i j ↦ Nat.Coprime (t i) (t j)))
    (hd_cop : ∀ i, Nat.Coprime d (t i))
    (hdvd : d * (∏ i, t i) ∣ p - 1) :
    ∃ (u : Fin s → (ZMod p)ˣ) (f₀ : (ZMod p)ˣ),
      (∀ i, orderOf (u i) = t i) ∧ orderOf f₀ = d ∧
      (∀ i j, i ≠ j → Subgroup.zpowers (u i) ⊓ Subgroup.zpowers (u j) = ⊥) ∧
      (∀ i, Subgroup.zpowers (u i) ⊓ Subgroup.zpowers f₀ = ⊥) := by
  obtain ⟨g, hord_g⟩ := exists_zmod_prime_gen (p := p)
  have hord_pos : 0 < orderOf g := hord_g ▸ Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  let u : Fin s → (ZMod p)ˣ := fun i ↦ subgroupGen g (orderOf g) (t i)
  let f₀ : (ZMod p)ˣ := subgroupGen g (orderOf g) d
  have hu : ∀ i, orderOf (u i) = t i := fun i ↦ (orderOf_subgroupGen g hord_pos (hord_g ▸
    dvd_trans (Finset.dvd_prod_of_mem t (Finset.mem_univ i)) (dvd_of_mul_left_dvd hdvd))).1
  have hf : orderOf f₀ = d :=
    (orderOf_subgroupGen g hord_pos (hord_g ▸ dvd_of_mul_right_dvd hdvd)).1
  refine ⟨u, f₀, hu, hf, ?_, ?_⟩
  · intro i j hij
    refine disjoint_iff.mp (Subgroup.disjoint_def.mpr fun {x} hxi hxj ↦ ?_)
    have hdvd_i : orderOf x ∣ t i := hu i ▸ orderOf_dvd_of_mem_zpowers hxi
    have hdvd_j : orderOf x ∣ t j := hu j ▸ orderOf_dvd_of_mem_zpowers hxj
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ((ht_pair hij).gcd_eq_one ▸
      Nat.dvd_gcd hdvd_i hdvd_j))
  · intro i
    refine disjoint_iff.mp (Subgroup.disjoint_def.mpr fun {x} hxi hxf ↦ ?_)
    have hdvd_i : orderOf x ∣ t i := hu i ▸ orderOf_dvd_of_mem_zpowers hxi
    have hdvd_d : orderOf x ∣ d := hf ▸ orderOf_dvd_of_mem_zpowers hxf
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ((hd_cop i).symm.gcd_eq_one ▸
      Nat.dvd_gcd hdvd_i hdvd_d))

/-- End-to-end prime-field platform existence (Section 1, line 184): given any pairwise coprime
positive orders `t : Fin s → ℕ`, a positive `d` coprime to each `t i`, and a lower bound `N`,
there exists a prime `p > N` with `d * ∏ i, t i ∣ p - 1` together with cyclic subgroups of orders
`t i` and `d` in `(ZMod p)ˣ` having pairwise trivial intersections. -/
theorem exists_prime_and_zmod_subgroups {s : ℕ} {t : Fin s → ℕ} {d : ℕ} (N : ℕ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : 0 < d)
    (ht_pair : Pairwise (fun i j ↦ Nat.Coprime (t i) (t j)))
    (hd_cop : ∀ i, Nat.Coprime d (t i)) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ d * (∏ i, t i) ∣ p - 1 ∧
      ∃ (u : Fin s → (ZMod p)ˣ) (f₀ : (ZMod p)ˣ),
        (∀ i, orderOf (u i) = t i) ∧ orderOf f₀ = d ∧
        (∀ i j, i ≠ j → Subgroup.zpowers (u i) ⊓ Subgroup.zpowers (u j) = ⊥) ∧
        (∀ i, Subgroup.zpowers (u i) ⊓ Subgroup.zpowers f₀ = ⊥) := by
  have hm_pos : 1 ≤ d * (∏ i, t i) :=
    Nat.mul_pos hd_pos (Finset.prod_pos fun i _ ↦ ht_pos i)
  obtain ⟨p, hp_gt, hp_prime, hdvd⟩ := exists_prime_dvd_sub_one hm_pos N
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨u, f₀, hu, hf, hdisj_u, hdisj_f⟩ := exists_zmod_prime_subgroups ht_pair hd_cop hdvd
  exact ⟨p, hp_gt, hp_prime, hdvd, u, f₀, hu, hf, hdisj_u, hdisj_f⟩

/-! ### CRT subgroup construction in `(ZMod (p * q))ˣ` -/

/-- Chinese Remainder Theorem lift of units `u : (ZMod p)ˣ` and `v : (ZMod q)ˣ` to a unit
`w : (ZMod (p * q))ˣ` satisfying `w ≡ u [MOD p]` and `w ≡ v [MOD q]`. -/
@[expose] def crtUnit {p q : ℕ} (hpq : Nat.Coprime p q) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ) :
    (ZMod (p * q))ˣ :=
  Units.map (ZMod.chineseRemainder hpq).symm.toMonoidHom (MulEquiv.prodUnits.symm (u, v))

theorem crtUnit_def {p q : ℕ} (hpq : Nat.Coprime p q) :
    crtUnit hpq = fun u v ↦
      Units.map (ZMod.chineseRemainder hpq).symm.toMonoidHom (MulEquiv.prodUnits.symm (u, v)) := rfl

@[simp]
theorem crtUnit_apply {p q : ℕ} (hpq : Nat.Coprime p q) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ) :
    crtUnit hpq u v =
      Units.map (ZMod.chineseRemainder hpq).symm.toMonoidHom (MulEquiv.prodUnits.symm (u, v)) := rfl

/-- First projection of `ZMod.chineseRemainder hpq` applied to `crtUnit hpq u v` recovers `u`. -/
theorem crtUnit_fst {p q : ℕ} (hpq : Nat.Coprime p q) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ) :
    (ZMod.chineseRemainder hpq (crtUnit hpq u v : ZMod (p * q))).1 = (u : ZMod p) :=
  congrArg Prod.fst ((ZMod.chineseRemainder hpq).apply_symm_apply ((u : ZMod p), (v : ZMod q)))

/-- Second projection of `ZMod.chineseRemainder hpq` applied to `crtUnit hpq u v` recovers `v`. -/
theorem crtUnit_snd {p q : ℕ} (hpq : Nat.Coprime p q) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ) :
    (ZMod.chineseRemainder hpq (crtUnit hpq u v : ZMod (p * q))).2 = (v : ZMod q) :=
  congrArg Prod.snd ((ZMod.chineseRemainder hpq).apply_symm_apply ((u : ZMod p), (v : ZMod q)))

/-- Order of the unit group `(ZMod (p * q))ˣ` for distinct primes `p ≠ q` equals
`φ(p * q) = (p - 1) * (q - 1)` (Section 1, line 192). -/
theorem card_units_zmod_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    Nat.card (ZMod (p * q))ˣ = (p - 1) * (q - 1) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
    Nat.totient_prime hp, Nat.totient_prime hq]

/-- When `orderOf u` and `orderOf v` are coprime, `crtUnit hpq u v` has order
`orderOf u * orderOf v`. -/
theorem orderOf_crtUnit {p q : ℕ} (hpq : Nat.Coprime p q) (u : (ZMod p)ˣ) (v : (ZMod q)ˣ)
    (hco : Nat.Coprime (orderOf u) (orderOf v)) :
    orderOf (crtUnit hpq u v) = orderOf u * orderOf v := by
  let e : (ZMod p)ˣ × (ZMod q)ˣ ≃* (ZMod (p * q))ˣ :=
    MulEquiv.prodUnits.symm.trans (Units.mapEquiv (ZMod.chineseRemainder hpq).symm.toMulEquiv)
  have heq : crtUnit hpq u v = e (u, v) := Units.ext rfl
  rw [heq, MulEquiv.orderOf_eq, Prod.orderOf, hco.lcm_eq_mul]

/-- Given distinct primes `p ≠ q` and coprime pairs `(t i, s i)` with `∏ i, t i ∣ p - 1` and
`∏ i, s i ∣ q - 1`, there exist elements `w : Fin k → (ZMod (p * q))ˣ` with
`orderOf (w i) = t i * s i` (generating cyclic subgroups `W_i` of order `r_i = t_i * s_i`). -/
theorem exists_zmod_mul_subgroups {p q k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) {t s : Fin k → ℕ}
    (hco : ∀ i, Nat.Coprime (t i) (s i))
    (ht_dvd : (∏ i, t i) ∣ p - 1) (hs_dvd : (∏ i, s i) ∣ q - 1) :
    ∃ w : Fin k → (ZMod (p * q))ˣ,
      ∀ i, orderOf (w i) = t i * s i ∧ Nat.card (Subgroup.zpowers (w i)) = t i * s i := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨gp, hord_gp⟩ := exists_zmod_prime_gen (p := p)
  obtain ⟨gq, hord_gq⟩ := exists_zmod_prime_gen (p := q)
  have hgp_pos : 0 < orderOf gp := hord_gp ▸ Nat.sub_pos_of_lt hp.one_lt
  have hgq_pos : 0 < orderOf gq := hord_gq ▸ Nat.sub_pos_of_lt hq.one_lt
  let u : Fin k → (ZMod p)ˣ := fun i ↦ subgroupGen gp (orderOf gp) (t i)
  let v : Fin k → (ZMod q)ˣ := fun i ↦ subgroupGen gq (orderOf gq) (s i)
  refine ⟨fun i ↦ crtUnit hcop_pq (u i) (v i), fun i ↦ ?_⟩
  have hu_ord : orderOf (u i) = t i := (orderOf_subgroupGen gp hgp_pos
    (hord_gp ▸ dvd_trans (Finset.dvd_prod_of_mem t (Finset.mem_univ i)) ht_dvd)).1
  have hv_ord : orderOf (v i) = s i := (orderOf_subgroupGen gq hgq_pos
    (hord_gq ▸ dvd_trans (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) hs_dvd)).1
  have hw_ord : orderOf (crtUnit hcop_pq (u i) (v i)) = t i * s i := by
    rw [orderOf_crtUnit hcop_pq (u i) (v i) (hu_ord.symm ▸ hv_ord.symm ▸ hco i), hu_ord, hv_ord]
  exact ⟨hw_ord, by rw [Nat.card_zpowers, hw_ord]⟩

/-! ### Concrete intended-domain non-vacuity checks -/

/-- Non-vacuity check for Proposition 1.1 (`q = 3`, `r = 4`, `b = 13`, base `a = 2`). -/
example : Nat.Prime 13 ∧ (pocklingtonGoodBases 13 4).card = 8 ∧
    ((pocklingtonGoodBases 13 4).card : ℚ) / (Finset.Icc 1 12).card = 2 / 3 := by
  have hb : Nat.Prime 13 := pocklington_isPrime (a := 2) (b := 13) (q := 3) (r := 4)
    ⟨6, rfl⟩ rfl (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide) (by decide)
  have hprob := prob_pocklingtonGoodBases hb (r := 4) (q := 3) rfl (by decide) (by decide)
  norm_num at hprob
  exact ⟨hb, card_pocklingtonGoodBases hb (r := 4) (q := 3) rfl (by decide) (by decide), hprob⟩

/-- Non-vacuity check for `(ZMod 31)ˣ` subgroup generation (`t = ![2, 3]`, `d = 5`). -/
example : ∃ (u : Fin 2 → (ZMod 31)ˣ) (f₀ : (ZMod 31)ˣ),
    orderOf (u 0) = 2 ∧ orderOf (u 1) = 3 ∧ orderOf f₀ = 5 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨u, f₀, hu, hf, _, _⟩ := exists_zmod_prime_subgroups (p := 31) (t := ![2, 3]) (d := 5)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    (by decide) (by decide)
  exact ⟨u, f₀, hu 0, hu 1, hf⟩

/-- Non-vacuity check for CRT subgroup generation in `(ZMod (7 * 13))ˣ` (`t = ![2]`, `s = ![3]`). -/
example : ∃ w : Fin 1 → (ZMod (7 * 13))ˣ,
    orderOf (w 0) = 6 ∧ Nat.card (Subgroup.zpowers (w 0)) = 6 := by
  obtain ⟨w, hw⟩ := exists_zmod_mul_subgroups (p := 7) (q := 13) (by decide) (by decide) (by decide)
    (t := ![2]) (s := ![3]) (by decide) (by decide) (by decide)
  exact ⟨w, hw 0⟩

end Papers.arxiv_2210_06889

end
