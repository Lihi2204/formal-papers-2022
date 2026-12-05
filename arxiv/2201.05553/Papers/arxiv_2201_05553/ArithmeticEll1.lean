module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Data.Nat.Prime.Defs
public import «Papers».arxiv_2201_05553.EllipticRings

import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic

/-!
# Arithmetical Properties of the Elliptic Ring `Ell₁(ℤ)`

Formalization of Section 13.2 of Ilia Pirashvili, *Elliptic groups and rings* (`arXiv:2201.05553`,
lines 899–953):

1. **Multiplicative arithmetic in `Ell₁(ℤ)`**: the elliptic multiplication
   `circOp a b = a + b - 3ab` (matching `∨ₑ` on `EllOne ℤ`), `∘`-divisibility (`CircDvd`),
   `∘`-primality (`CircPrime`), zero and cancellation laws (`circOp_eq_zero_iff`,
   `circOp_left_cancel`), and the multiplicative homomorphism `sigmaInt a = 1 - 3a` identifying
   `EllOne.initialHom (EllZero ℤ)`.
2. **Decomposition and characterization of `∘`-primes (Lemma `\label{le133_20}`, Theorem
   `\label{th1_20}` (i))**: `exists_sigmaInt_mul_of_sigmaInt_eq_mul`,
   `circPrime_iff_prime_natAbs`, and verification of concrete examples (`1, 2, 4, 6, 8, 10, 14`
   and `-2, -4, -6, -10`, while `¬ CircPrime 12` and `¬ CircPrime (-8)`).
3. **Unique `∘`-prime factorization (Theorem `\label{th1_20}` (ii))**: multiset `∘`-products
   `circProd`, existence (`circPrime_factorization_exists`), and uniqueness
   (`circPrime_factorization_unique`).
4. **Lemma `\label{2le_18}` and Euclid-style infinitude of `6t - 1` primes**:
   `circDvd_of_circDvd_op_zero`, `circPrime_and_odd_iff`, `circPrime_two_mul_iff`,
   `exists_circPrime_not_mem`, and `infinitely_many_primes_six_mul_sub_one` via the exact
   `1 ∘ q₁ ∘ ... ∘ q_r ⋆ 0` construction.

## Main declarations

- `EllipticGroup.circOp`, `EllipticGroup.CircDvd`, `EllipticGroup.CircPrime`,
  `EllipticGroup.sigmaInt`, `EllipticGroup.sigmaEllHom`, `EllipticGroup.circProd`.
- `EllipticGroup.circOp_eq_zero_iff`, `EllipticGroup.circOp_left_cancel`,
  `EllipticGroup.ne_zero_of_circDvd`.
- `EllipticGroup.exists_sigmaInt_mul_of_sigmaInt_eq_mul` (`\label{le133_20}`).
- `EllipticGroup.circPrime_iff_prime_natAbs` (`\label{th1_20}` (i)).
- `EllipticGroup.circPrime_factorization_exists`, `EllipticGroup.circPrime_factorization_unique`
  (`\label{th1_20}` (ii)).
- `EllipticGroup.circDvd_of_circDvd_op_zero` (`\label{2le_18}`).
- `EllipticGroup.circPrime_and_odd_iff`, `EllipticGroup.circPrime_two_mul_iff`,
  `EllipticGroup.exists_circPrime_not_mem`,
  `EllipticGroup.infinitely_many_primes_six_mul_sub_one`.
-/

public section

namespace Papers.arxiv_2201_05553

namespace EllipticGroup

open scoped EllipticGroup

/-! ### Multiplicative Structure on `Ell₁(ℤ)`, `∘`-Divisibility, and `Σ` -/

/-- The elliptic ring multiplication on `ℤ` underlying `Ell₁(ℤ)`: `a ∘ b = a + b - 3ab`. -/
def circOp (a b : ℤ) : ℤ := a + b - 3 * a * b

/-- Applied definitional form of `circOp`. -/
theorem circOp_apply (a b : ℤ) : circOp a b = a + b - 3 * a * b := by
  simp only [circOp]

/-- Unapplied definitional form of `circOp`. -/
theorem circOp_def : circOp = fun a b : ℤ ↦ a + b - 3 * a * b := by
  funext a b
  exact circOp_apply a b

/-- Compatibility between `∨ₑ` on `EllOne ℤ` and `circOp`. -/
theorem ellOne_ofRing_emul (a b : ℤ) :
    EllOne.ofRing a ∨ₑ EllOne.ofRing b = EllOne.ofRing (circOp a b) := by
  simp only [EllOne.emul_ofRing, circOp]

/-- Extracting the integer value of `x ∨ₑ y` in `EllOne ℤ` as `circOp`. -/
theorem val_ellOne_emul (x y : EllOne ℤ) : (x ∨ₑ y).val = circOp x.val y.val := by
  simp only [EllOne.val_emul, circOp]

/-- Commutativity of `circOp`, inherited from `IsCommEllipticRing (EllOne ℤ)`. -/
theorem circOp_comm (a b : ℤ) : circOp a b = circOp b a :=
  congrArg EllOne.val (EllipticRing.emul_comm (EllOne.ofRing a) (EllOne.ofRing b))

/-- Associativity of `circOp`, inherited from `EllipticRing (EllOne ℤ)`. -/
theorem circOp_assoc (a b c : ℤ) : circOp (circOp a b) c = circOp a (circOp b c) :=
  congrArg EllOne.val
    (EllipticRing.emul_assoc (EllOne.ofRing a) (EllOne.ofRing b) (EllOne.ofRing c))

/-- Left unit law `0 ∘ a = a`, inherited from `EllOne ℤ`. -/
@[simp, grind =]
theorem zero_circOp (a : ℤ) : circOp 0 a = a :=
  congrArg EllOne.val (EllipticRing.eone_emul (EllOne.ofRing a))

/-- Right unit law `a ∘ 0 = a`, inherited from `EllOne ℤ`. -/
@[simp, grind =]
theorem circOp_zero (a : ℤ) : circOp a 0 = a :=
  congrArg EllOne.val (EllipticRing.emul_eone (EllOne.ofRing a))

/-- Left distributivity of `circOp` over `⋆` on `ℤ`, from `EllOne ℤ`. -/
theorem circOp_op_left (a b c : ℤ) :
    circOp a (1 - b - c) = 1 - circOp a b - circOp a c :=
  congrArg EllOne.val
    (EllipticRing.left_distrib_op (EllOne.ofRing a) (EllOne.ofRing b) (EllOne.ofRing c))

/-- Right distributivity of `circOp` over `⋆` on `ℤ`, from `EllOne ℤ`. -/
theorem circOp_op_right (a b c : ℤ) :
    circOp (1 - a - b) c = 1 - circOp a c - circOp b c :=
  congrArg EllOne.val
    (EllipticRing.right_distrib_op (EllOne.ofRing a) (EllOne.ofRing b) (EllOne.ofRing c))

scoped instance instCommutativeCircOp : Std.Commutative circOp := ⟨circOp_comm⟩

scoped instance instAssociativeCircOp : Std.Associative circOp := ⟨circOp_assoc⟩

/-- The multiplicative map `Σ : ℤ → ℤ`, `Σ(a) = 1 - 3a`. -/
def sigmaInt (a : ℤ) : ℤ := 1 - 3 * a

/-- Applied definitional form of `sigmaInt`. -/
theorem sigmaInt_apply (a : ℤ) : sigmaInt a = 1 - 3 * a := by
  simp only [sigmaInt]

/-- Unapplied definitional form of `sigmaInt`. -/
theorem sigmaInt_def : sigmaInt = fun a : ℤ ↦ 1 - 3 * a := by
  funext a
  exact sigmaInt_apply a

@[simp, grind =]
theorem sigmaInt_zero : sigmaInt 0 = 1 := by simp [sigmaInt_apply]

theorem sigmaInt_one : sigmaInt 1 = -2 := by simp [sigmaInt_apply]

/-- `Σ` is injective on `ℤ`. -/
theorem sigmaInt_injective : Function.Injective sigmaInt := by
  intro a b h
  simp only [sigmaInt_apply] at h
  omega

/-- `Σ` converts `∘` into ordinary multiplication: `Σ(a ∘ b) = Σ(a) Σ(b)`. -/
theorem sigmaInt_circOp (a b : ℤ) : sigmaInt (circOp a b) = sigmaInt a * sigmaInt b := by
  simp only [sigmaInt_apply, circOp_apply]
  ring

/-- `Σ` converts `⋆` in `Ell₁(ℤ)` into `⋆` in `Ell₀(ℤ)`: `Σ(1 - a - b) = -Σ(a) - Σ(b)`. -/
theorem sigmaInt_op (a b : ℤ) : sigmaInt (1 - a - b) = -sigmaInt a - sigmaInt b := by
  simp only [sigmaInt_apply]
  ring

/-- Every value of `Σ` is congruent to `1` modulo `3`. -/
theorem sigmaInt_emod_three (a : ℤ) : sigmaInt a % 3 = 1 := by
  simp only [sigmaInt_apply]
  omega

/-- The image of `Σ` is the coset `1 + 3ℤ`, i.e. integers congruent to `1` modulo `3`. -/
theorem sigmaInt_mem_range_iff (m : ℤ) : m ∈ Set.range sigmaInt ↔ m % 3 = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact sigmaInt_emod_three a
  · intro hm
    refine ⟨(1 - m) / 3, ?_⟩
    simp only [sigmaInt_apply]
    omega

/-- `Σ(a)` is never `0`. -/
theorem sigmaInt_ne_zero (a : ℤ) : sigmaInt a ≠ 0 := by
  intro h
  have hm := sigmaInt_emod_three a
  rw [h] at hm
  norm_num at hm

/-- `Σ(a) = 1` if and only if `a = 0`. -/
@[simp]
theorem sigmaInt_eq_one_iff (a : ℤ) : sigmaInt a = 1 ↔ a = 0 := by
  simp only [sigmaInt_apply]
  omega

/-- `Σ(a)` is never `-1`. -/
theorem sigmaInt_ne_neg_one (a : ℤ) : sigmaInt a ≠ -1 := by
  simp only [sigmaInt_apply]
  omega

/-- `|Σ(a)| = 1` if and only if `a = 0`. -/
@[simp]
theorem sigmaInt_natAbs_eq_one_iff (a : ℤ) : (sigmaInt a).natAbs = 1 ↔ a = 0 := by
  simp only [sigmaInt_apply]
  omega

/-- `1 < |Σ(a)|` if and only if `a ≠ 0`. -/
theorem one_lt_sigmaInt_natAbs_iff (a : ℤ) : 1 < (sigmaInt a).natAbs ↔ a ≠ 0 := by
  have h0 : (sigmaInt a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sigmaInt_ne_zero a)
  constructor
  · intro hlt ha
    subst ha
    simp at hlt
  · intro ha
    have hne : (sigmaInt a).natAbs ≠ 1 := mt (sigmaInt_natAbs_eq_one_iff a).mp ha
    omega

/-- The map `a ↦ |Σ(a)|` is injective on `ℤ`, since `Σ(a) = -Σ(b)` has no integer solution. -/
theorem sigmaInt_natAbs_injective : Function.Injective fun a : ℤ ↦ (sigmaInt a).natAbs := by
  intro a b h
  simp only [sigmaInt_apply] at h
  omega

/-- `Σ` packaged as an elliptic ring homomorphism `Ell₁(ℤ) →ₑᵣ Ell₀(ℤ)`. -/
def sigmaEllHom : EllOne ℤ →ₑᵣ EllZero ℤ where
  toFun x := EllZero.ofRing (sigmaInt x.val)
  map_op' x y := EllZero.ext (by simp [sigmaInt_op])
  map_emul' x y := EllZero.ext (by simp [sigmaInt_apply]; ring)
  map_eone' := EllZero.ext (by simp [EllOne.eone_def, EllZero.eone_def])

@[simp, grind =]
theorem sigmaEllHom_apply (x : EllOne ℤ) :
    sigmaEllHom x = EllZero.ofRing (sigmaInt x.val) := by
  simp only [sigmaEllHom]; rfl

/-- By initiality of `Ell₁(ℤ)`, `sigmaEllHom` equals the canonical morphism
`EllOne.initialHom (EllZero ℤ)`. -/
theorem sigmaEllHom_eq_initialHom : sigmaEllHom = EllOne.initialHom (EllZero ℤ) :=
  EllOne.hom_eq_initialHom sigmaEllHom

/-- Evaluation of the initial morphism `Ell₁(ℤ) →ₑᵣ Ell₀(ℤ)` recovers `Σ`. -/
theorem ellOne_initialHom_ellZero (a : ℤ) :
    EllOne.initialHom (EllZero ℤ) (EllOne.ofRing a) = EllZero.ofRing (sigmaInt a) := by
  rw [← sigmaEllHom_eq_initialHom]
  rfl

/-- **Section 13.2 (L945)**: The equation `x ∘ y = 0` has only the trivial solution
`x = y = 0`. -/
theorem circOp_eq_zero_iff (x y : ℤ) : circOp x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hs : sigmaInt x * sigmaInt y = 1 := by
      rw [← sigmaInt_circOp, h, sigmaInt_zero]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hs with ⟨hx, hy⟩ | ⟨hx, _⟩
    · exact ⟨(sigmaInt_eq_one_iff x).mp hx, (sigmaInt_eq_one_iff y).mp hy⟩
    · exact absurd hx (sigmaInt_ne_neg_one x)
  · rintro ⟨rfl, rfl⟩
    simp

/-- Left cancellativity of `circOp` for all integers `a : ℤ`. -/
theorem circOp_left_cancel {a b c : ℤ} (h : circOp a b = circOp a c) : b = c := by
  have hs : sigmaInt a * sigmaInt b = sigmaInt a * sigmaInt c := by
    rw [← sigmaInt_circOp, ← sigmaInt_circOp, h]
  exact sigmaInt_injective (mul_left_cancel₀ (sigmaInt_ne_zero a) hs)

/-- Right cancellativity of `circOp` for all integers `c : ℤ`. -/
theorem circOp_right_cancel {a b c : ℤ} (h : circOp a c = circOp b c) : a = b := by
  rw [circOp_comm a c, circOp_comm b c] at h
  exact circOp_left_cancel h

/-- **Section 13.2 (L907)**: `b` is `∘`-divisible by `a` if `b = a ∘ c` for some `c : ℤ`. -/
def CircDvd (a b : ℤ) : Prop := ∃ c : ℤ, b = circOp a c

/-- Definitional characterization of `CircDvd`. -/
theorem circDvd_def (a b : ℤ) : CircDvd a b ↔ ∃ c : ℤ, b = circOp a c := Iff.rfl

/-- Reformulation of `CircDvd a b` in `EllOne ℤ`. -/
theorem circDvd_iff_ellOne (a b : ℤ) :
    CircDvd a b ↔ ∃ c : EllOne ℤ, EllOne.ofRing b = EllOne.ofRing a ∨ₑ c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨EllOne.ofRing c, congrArg EllOne.ofRing hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.val, congrArg EllOne.val hc⟩

/-- `CircDvd a b` holds if and only if `Σ(a) ∣ Σ(b)`. -/
theorem circDvd_iff_sigmaInt_dvd (a b : ℤ) : CircDvd a b ↔ sigmaInt a ∣ sigmaInt b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨sigmaInt c, sigmaInt_circOp a c⟩
  · rintro ⟨m, hm⟩
    have hm_mod : (sigmaInt a * m) % 3 = 1 := hm ▸ sigmaInt_emod_three b
    have ha_mod : sigmaInt a % 3 = 1 := sigmaInt_emod_three a
    have hm1 : m % 3 = 1 := by
      rw [Int.mul_emod, ha_mod, one_mul, Int.emod_emod] at hm_mod
      exact hm_mod
    obtain ⟨c, hc⟩ := (sigmaInt_mem_range_iff m).mpr hm1
    refine ⟨c, sigmaInt_injective ?_⟩
    rw [sigmaInt_circOp, hc, hm]

/-- Any `∘`-multiple of a nonzero integer is nonzero. -/
theorem ne_zero_of_circDvd {a b : ℤ} (ha : a ≠ 0) (hab : CircDvd a b) : b ≠ 0 := by
  rintro rfl
  rcases hab with ⟨c, hc⟩
  exact ha ((circOp_eq_zero_iff a c).mp hc.symm).1

@[simp]
theorem circDvd_refl (a : ℤ) : CircDvd a a := ⟨0, (circOp_zero a).symm⟩

theorem circDvd_trans {a b c : ℤ} (hab : CircDvd a b) (hbc : CircDvd b c) : CircDvd a c := by
  rcases hab with ⟨x, rfl⟩
  rcases hbc with ⟨y, rfl⟩
  exact ⟨circOp x y, circOp_assoc a x y⟩

theorem circDvd_circOp_left (a b : ℤ) : CircDvd a (circOp a b) := ⟨b, rfl⟩

theorem circDvd_circOp_right (a b : ℤ) : CircDvd b (circOp a b) := ⟨a, circOp_comm a b⟩

/-- Since `0` is the multiplicative unit of `Ell₁(ℤ)`, every integer is `∘`-divisible by `0`. -/
@[simp]
theorem zero_circDvd (b : ℤ) : CircDvd 0 b := ⟨b, (zero_circOp b).symm⟩

@[simp]
theorem circDvd_zero_iff (a : ℤ) : CircDvd a 0 ↔ a = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    exact ((circOp_eq_zero_iff a c).mp hc.symm).1
  · rintro rfl
    exact circDvd_refl 0

/-- An integer is `∘`-divisible by `1` if and only if it is odd (`1 ∘ c = 1 - 2c`). -/
theorem circDvd_one_iff (b : ℤ) : CircDvd 1 b ↔ Odd b := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    simp only [circOp_apply]
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    simp only [circOp_apply]
    ring

/-- **Section 13.2 (L907)**: A nonzero integer `a` is `∘`-prime if `a = b ∘ c` implies
`b = 0` or `c = 0`. -/
def CircPrime (a : ℤ) : Prop := a ≠ 0 ∧ ∀ b c : ℤ, a = circOp b c → b = 0 ∨ c = 0

/-- Definitional characterization of `CircPrime`. -/
theorem circPrime_def (a : ℤ) :
    CircPrime a ↔ a ≠ 0 ∧ ∀ b c : ℤ, a = circOp b c → b = 0 ∨ c = 0 := Iff.rfl

theorem CircPrime.ne_zero {a : ℤ} (ha : CircPrime a) : a ≠ 0 := ha.1

theorem CircPrime.eq_zero_or_eq_zero {a b c : ℤ} (ha : CircPrime a) (h : a = circOp b c) :
    b = 0 ∨ c = 0 := ha.2 b c h

/-! ### Lemma `\label{le133_20}` and Theorem `\label{th1_20}` (i) -/

/-- **Lemma `\label{le133_20}`**: If `Σ(a) = m n`, then either `m = Σ(b), n = Σ(c)` or
`m = -Σ(b), n = -Σ(c)` for some `b, c : ℤ`. -/
theorem exists_sigmaInt_mul_of_sigmaInt_eq_mul {a m n : ℤ} (h : sigmaInt a = m * n) :
    (∃ b c : ℤ, m = sigmaInt b ∧ n = sigmaInt c) ∨
      (∃ b c : ℤ, m = -sigmaInt b ∧ n = -sigmaInt c) := by
  have hmod : (m * n) % 3 = 1 := h ▸ sigmaInt_emod_three a
  rw [Int.mul_emod] at hmod
  have hm_lt : 0 ≤ m % 3 ∧ m % 3 < 3 :=
    ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
  have hn_lt : 0 ≤ n % 3 ∧ n % 3 < 3 :=
    ⟨Int.emod_nonneg n (by decide), Int.emod_lt_of_pos n (by decide)⟩
  have hcases : (m % 3 = 1 ∧ n % 3 = 1) ∨ (m % 3 = 2 ∧ n % 3 = 2) := by
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with hm0 | hm1 | hm2 <;>
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hn0 | hn1 | hn2 <;>
    simp_all
  rcases hcases with ⟨hm1, hn1⟩ | ⟨hm2, hn2⟩
  · left
    obtain ⟨b, hb⟩ := (sigmaInt_mem_range_iff m).mpr hm1
    obtain ⟨c, hc⟩ := (sigmaInt_mem_range_iff n).mpr hn1
    exact ⟨b, c, hb.symm, hc.symm⟩
  · right
    have hm_neg : (-m) % 3 = 1 := by omega
    have hn_neg : (-n) % 3 = 1 := by omega
    obtain ⟨b, hb⟩ := (sigmaInt_mem_range_iff (-m)).mpr hm_neg
    obtain ⟨c, hc⟩ := (sigmaInt_mem_range_iff (-n)).mpr hn_neg
    exact ⟨b, c, by omega, by omega⟩

/-- **Theorem `\label{th1_20}` (i)**: An integer `a` is `∘`-prime if and only if `|3a - 1|`
is prime in `ℕ`. -/
theorem circPrime_iff_prime_natAbs (a : ℤ) : CircPrime a ↔ Nat.Prime (3 * a - 1).natAbs := by
  have habs : (3 * a - 1).natAbs = (sigmaInt a).natAbs := by
    rw [show 3 * a - 1 = -sigmaInt a by simp [sigmaInt_apply], Int.natAbs_neg]
  rw [habs]
  constructor
  · intro ha
    rw [Nat.prime_def]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · have hgt := (one_lt_sigmaInt_natAbs_iff a).mpr ha.ne_zero
      omega
    · rcases hm with ⟨n, hn⟩
      have hex : ∃ m' n' : ℤ, m'.natAbs = m ∧ n'.natAbs = n ∧ sigmaInt a = m' * n' := by
        by_cases hs : 0 ≤ sigmaInt a
        · refine ⟨m, n, Int.natAbs_natCast m, Int.natAbs_natCast n, ?_⟩
          have hcast : sigmaInt a = ((m * n : ℕ) : ℤ) := by
            rw [← hn]
            exact (Int.natAbs_of_nonneg hs).symm
          simpa [Nat.cast_mul] using hcast
        · refine ⟨-(m : ℤ), n, by simp, Int.natAbs_natCast n, ?_⟩
          have hneg : sigmaInt a = -((m * n : ℕ) : ℤ) := by
            rw [← hn]
            have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hs)
            omega
          simpa [Nat.cast_mul, neg_mul] using hneg
      rcases hex with ⟨m', n', hm', hn', hmul⟩
      have hdecomp :
          ∃ b c : ℤ, a = circOp b c ∧ (sigmaInt b).natAbs = m ∧ (sigmaInt c).natAbs = n := by
        rcases exists_sigmaInt_mul_of_sigmaInt_eq_mul hmul with
          ⟨b, c, rfl, rfl⟩ | ⟨b, c, rfl, rfl⟩
        · refine ⟨b, c, sigmaInt_injective ?_, hm', hn'⟩
          rw [sigmaInt_circOp]
          exact hmul
        · refine ⟨b, c, sigmaInt_injective ?_, by simpa using hm', by simpa using hn'⟩
          rw [sigmaInt_circOp, hmul]
          ring
      rcases hdecomp with ⟨b, c, hbc, hbm, hcn⟩
      rcases ha.eq_zero_or_eq_zero hbc with rfl | rfl
      · left
        rw [← hbm, sigmaInt_zero, Int.natAbs_one]
      · right
        have hn1 : n = 1 := by rw [← hcn, sigmaInt_zero, Int.natAbs_one]
        rw [hn, hn1, mul_one]
  · intro hp
    refine ⟨(one_lt_sigmaInt_natAbs_iff a).mp hp.one_lt, fun b c hbc ↦ ?_⟩
    have hmul : (sigmaInt a).natAbs = (sigmaInt b).natAbs * (sigmaInt c).natAbs := by
      rw [hbc, sigmaInt_circOp, Int.natAbs_mul]
    rw [hmul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨_, hc1⟩ | ⟨_, hb1⟩
    · right; exact (sigmaInt_natAbs_eq_one_iff c).mp hc1
    · left; exact (sigmaInt_natAbs_eq_one_iff b).mp hb1

/-- Equivalent `Σ`-form of Theorem `\label{th1_20}` (i): `CircPrime a ↔ Nat.Prime |Σ(a)|`. -/
theorem circPrime_iff_prime_sigmaInt_natAbs (a : ℤ) :
    CircPrime a ↔ Nat.Prime (sigmaInt a).natAbs := by
  have habs : (sigmaInt a).natAbs = (3 * a - 1).natAbs := by
    rw [show 3 * a - 1 = -sigmaInt a by simp [sigmaInt_apply], Int.natAbs_neg]
  rw [habs, circPrime_iff_prime_natAbs]

/-! ### Concrete `∘`-Primes and Non-`∘`-Primes (L909) -/

theorem circPrime_one : CircPrime 1 := (circPrime_iff_prime_natAbs 1).mpr (by decide)
theorem circPrime_two : CircPrime 2 := (circPrime_iff_prime_natAbs 2).mpr (by decide)
theorem circPrime_four : CircPrime 4 := (circPrime_iff_prime_natAbs 4).mpr (by decide)
theorem circPrime_six : CircPrime 6 := (circPrime_iff_prime_natAbs 6).mpr (by decide)
theorem circPrime_eight : CircPrime 8 := (circPrime_iff_prime_natAbs 8).mpr (by decide)
theorem circPrime_ten : CircPrime 10 := (circPrime_iff_prime_natAbs 10).mpr (by decide)
theorem circPrime_fourteen : CircPrime 14 := (circPrime_iff_prime_natAbs 14).mpr (by decide)

theorem circPrime_neg_two : CircPrime (-2) := (circPrime_iff_prime_natAbs (-2)).mpr (by decide)
theorem circPrime_neg_four : CircPrime (-4) := (circPrime_iff_prime_natAbs (-4)).mpr (by decide)
theorem circPrime_neg_six : CircPrime (-6) := (circPrime_iff_prime_natAbs (-6)).mpr (by decide)
theorem circPrime_neg_ten : CircPrime (-10) := (circPrime_iff_prime_natAbs (-10)).mpr (by decide)

/-- Explicit nontrivial decomposition `12 = 2 ∘ (-2)`. -/
theorem twelve_eq_circOp : (12 : ℤ) = circOp 2 (-2) := by simp [circOp_apply]

theorem not_circPrime_twelve : ¬ CircPrime 12 := by
  intro h
  rcases h.eq_zero_or_eq_zero twelve_eq_circOp with h0 | h0 <;> omega

/-- Explicit nontrivial decomposition `-8 = 2 ∘ 2`. -/
theorem neg_eight_eq_circOp : (-8 : ℤ) = circOp 2 2 := by simp [circOp_apply]

theorem not_circPrime_neg_eight : ¬ CircPrime (-8) := by
  intro h
  rcases h.eq_zero_or_eq_zero neg_eight_eq_circOp with h0 | h0 <;> omega

/-! ### Multiset `∘`-Products and Unique `∘`-Prime Factorization (`\label{th1_20}` (ii)) -/

/-- The `∘`-product `q₁ ∘ ⋯ ∘ q_k` of a multiset of integers, with empty product `0`. -/
def circProd (s : Multiset ℤ) : ℤ := Multiset.fold circOp 0 s

/-- Unapplied definitional form of `circProd`. -/
theorem circProd_def : circProd = Multiset.fold circOp 0 := by
  funext s
  simp only [circProd]

@[simp, grind =]
theorem circProd_zero : circProd 0 = 0 := Multiset.fold_zero circOp 0

@[simp, grind =]
theorem circProd_cons (a : ℤ) (s : Multiset ℤ) :
    circProd (a ::ₘ s) = circOp a (circProd s) :=
  Multiset.fold_cons_left circOp 0 a s

theorem circProd_singleton (a : ℤ) : circProd {a} = a := by
  rw [circProd, Multiset.fold_singleton, circOp_zero]

theorem circProd_add (s₁ s₂ : Multiset ℤ) :
    circProd (s₁ + s₂) = circOp (circProd s₁) (circProd s₂) := by
  simpa only [circProd, zero_circOp] using Multiset.fold_add circOp 0 0 s₁ s₂

theorem circProd_coe (l : List ℤ) : circProd (l : Multiset ℤ) = l.foldr circOp 0 :=
  Multiset.coe_fold_r circOp 0 l

theorem ellOne_ofRing_circProd_cons (a : ℤ) (s : Multiset ℤ) :
    EllOne.ofRing (circProd (a ::ₘ s)) = EllOne.ofRing a ∨ₑ EllOne.ofRing (circProd s) := by
  rw [circProd_cons, ellOne_ofRing_emul]

theorem ellOne_ofRing_circProd_add (s₁ s₂ : Multiset ℤ) :
    EllOne.ofRing (circProd (s₁ + s₂)) =
      EllOne.ofRing (circProd s₁) ∨ₑ EllOne.ofRing (circProd s₂) := by
  rw [circProd_add, ellOne_ofRing_emul]

/-- `Σ` turns multiset `∘`-products into ordinary integer products:
`Σ(circProd s) = (s.map Σ).prod`. -/
theorem sigmaInt_circProd (s : Multiset ℤ) : sigmaInt (circProd s) = (s.map sigmaInt).prod := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a t ih
    rw [circProd_cons, sigmaInt_circOp, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Every member of a multiset `∘`-divides its `circProd`. -/
theorem circDvd_circProd_of_mem {a : ℤ} {s : Multiset ℤ} (ha : a ∈ s) :
    CircDvd a (circProd s) := by
  classical
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [circProd_cons]
  exact circDvd_circOp_left a (circProd t)

theorem circProd_eq_zero_iff (s : Multiset ℤ) : circProd s = 0 ↔ ∀ a ∈ s, a = 0 := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a t ih
    rw [circProd_cons, circOp_eq_zero_iff, ih]
    simp [Multiset.mem_cons]

theorem circProd_eq_zero_iff_of_ne_zero {s : Multiset ℤ} (hs : ∀ a ∈ s, a ≠ 0) :
    circProd s = 0 ↔ s = 0 := by
  rw [circProd_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hs a ha (h a ha)
  · rintro rfl _ ha
    simp at ha

private theorem natAbs_multiset_prod (s : Multiset ℤ) :
    s.prod.natAbs = (s.map Int.natAbs).prod := by
  refine Multiset.induction_on s (by simp) fun a t ih ↦ ?_
  rw [Multiset.prod_cons, Int.natAbs_mul, ih, Multiset.map_cons, Multiset.prod_cons]

private def liftCircPrime (p : ℕ) : ℤ :=
  if p % 3 = 1 then (1 - (p : ℤ)) / 3 else (1 + (p : ℤ)) / 3

private theorem sigmaInt_liftCircPrime_natAbs {p : ℕ} (hp3 : p % 3 ≠ 0) :
    (sigmaInt (liftCircPrime p)).natAbs = p := by
  have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hs : sigmaInt (liftCircPrime p) = (p : ℤ) := by
      simp only [liftCircPrime, h1, ↓reduceIte, sigmaInt_apply]
      omega
    rw [hs, Int.natAbs_natCast]
  · have hne : p % 3 ≠ 1 := by omega
    have hs : sigmaInt (liftCircPrime p) = -(p : ℤ) := by
      simp only [liftCircPrime, hne, ↓reduceIte, sigmaInt_apply]
      omega
    rw [hs, Int.natAbs_neg, Int.natAbs_natCast]

private theorem circPrime_liftCircPrime {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
    CircPrime (liftCircPrime p) := by
  have hmod : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · exact hp3 h.symm
  rw [circPrime_iff_prime_sigmaInt_natAbs, sigmaInt_liftCircPrime_natAbs hmod]
  exact hp

/-- **Theorem `\label{th1_20}` (ii) — Existence**: Every nonzero integer admits a nonempty
`∘`-prime factorization as a multiset `s : Multiset ℤ`. -/
theorem circPrime_factorization_exists {a : ℤ} (ha : a ≠ 0) :
    ∃ s : Multiset ℤ, s ≠ 0 ∧ (∀ q ∈ s, CircPrime q) ∧ circProd s = a := by
  let n : ℕ := (sigmaInt a).natAbs
  have hgt : 1 < n := (one_lt_sigmaInt_natAbs_iff a).mpr ha
  have hn0 : n ≠ 0 := by omega
  have h3not : ¬ 3 ∣ n := by
    intro h3
    have h3z : (3 : ℤ) ∣ sigmaInt a := Int.natCast_dvd.mpr h3
    have hm := Int.emod_eq_zero_of_dvd h3z
    rw [sigmaInt_emod_three] at hm
    norm_num at hm
  let s : Multiset ℤ := (n.primeFactorsList : Multiset ℕ).map liftCircPrime
  refine ⟨s, ?_, ?_, ?_⟩
  · have hne : n.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil n).mpr hgt
    intro hs0
    have hcard := congrArg Multiset.card hs0
    simp only [s, Multiset.card_map, Multiset.coe_card, Multiset.card_zero] at hcard
    exact hne (List.eq_nil_of_length_eq_zero hcard)
  · intro q hq
    simp only [s, Multiset.mem_map, Multiset.mem_coe] at hq
    rcases hq with ⟨p, hp_mem, rfl⟩
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp_mem
    have hp3 : p ≠ 3 := fun h ↦ h3not (h ▸ hp_dvd)
    exact circPrime_liftCircPrime hp hp3
  · apply sigmaInt_injective
    have habs : (sigmaInt (circProd s)).natAbs = (sigmaInt a).natAbs := by
      rw [sigmaInt_circProd, natAbs_multiset_prod, Multiset.map_map]
      have hcongr :
          Multiset.map (Int.natAbs ∘ sigmaInt) s = (n.primeFactorsList : Multiset ℕ) := by
        simp only [s, Multiset.map_map]
        have hfun :
            ∀ p ∈ (n.primeFactorsList : Multiset ℕ),
              ((Int.natAbs ∘ sigmaInt) ∘ liftCircPrime) p = id p := by
          intro p hp_mem
          rw [Multiset.mem_coe] at hp_mem
          have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
          have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp_mem
          have hp3 : p ≠ 3 := fun h ↦ h3not (h ▸ hp_dvd)
          have hmod : p % 3 ≠ 0 := by
            intro h0
            rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h
            · omega
            · exact hp3 h.symm
          exact sigmaInt_liftCircPrime_natAbs hmod
        rw [Multiset.map_congr rfl hfun, Multiset.map_id]
      rw [hcongr, Multiset.prod_coe, Nat.prod_primeFactorsList hn0]
    have hm1 := sigmaInt_emod_three (circProd s)
    have hm2 := sigmaInt_emod_three a
    omega

/-- **Theorem `\label{th1_20}` (ii) — Uniqueness**: Two `∘`-prime multisets with the same
`∘`-product are equal (including the empty multiset `0` with `circProd 0 = 0`). -/
theorem circPrime_factorization_unique {s₁ s₂ : Multiset ℤ}
    (h₁ : ∀ q ∈ s₁, CircPrime q) (h₂ : ∀ q ∈ s₂, CircPrime q)
    (hprod : circProd s₁ = circProd s₂) : s₁ = s₂ := by
  let f : ℤ → ℕ := fun q ↦ (sigmaInt q).natAbs
  let n : ℕ := (sigmaInt (circProd s₁)).natAbs
  have hf1 : (s₁.map f).prod = n := by
    simp only [n, f, sigmaInt_circProd, natAbs_multiset_prod, Multiset.map_map]
    rfl
  have hf2 : (s₂.map f).prod = n := by
    dsimp only [n]
    rw [hprod]
    simp only [f, sigmaInt_circProd, natAbs_multiset_prod, Multiset.map_map]
    rfl
  have hmap : s₁.map f = s₂.map f := by
    let l₁ := s₁.toList
    let l₂ := s₂.toList
    have hs₁ : (l₁ : Multiset ℤ) = s₁ := Multiset.coe_toList s₁
    have hs₂ : (l₂ : Multiset ℤ) = s₂ := Multiset.coe_toList s₂
    rw [← hs₁] at h₁ hf1
    rw [← hs₂] at h₂ hf2
    rw [← hs₁, ← hs₂]
    simp only [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_eq_coe,
      Multiset.mem_coe] at h₁ h₂ hf1 hf2 ⊢
    have hp1 : ∀ p ∈ l₁.map f, Nat.Prime p := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact (circPrime_iff_prime_sigmaInt_natAbs q).mp (h₁ q hq)
    have hp2 : ∀ p ∈ l₂.map f, Nat.Prime p := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact (circPrime_iff_prime_sigmaInt_natAbs q).mp (h₂ q hq)
    exact (Nat.primeFactorsList_unique hf1 hp1).trans
      (Nat.primeFactorsList_unique hf2 hp2).symm
  exact Multiset.map_injective sigmaInt_natAbs_injective hmap

/-- Bundled existence and uniqueness of `∘`-prime factorization for nonzero integers. -/
theorem circPrime_factorization_existsUnique {a : ℤ} (ha : a ≠ 0) :
    ∃! s : Multiset ℤ, (∀ q ∈ s, CircPrime q) ∧ circProd s = a := by
  obtain ⟨s, _, hs, hprod⟩ := circPrime_factorization_exists ha
  exact ⟨s, ⟨hs, hprod⟩, fun s' ⟨hs', hprod'⟩ ↦
    circPrime_factorization_unique hs' hs (hprod'.trans hprod.symm)⟩

/-! ### Lemma `\label{2le_18}`, Parity Corollaries, and Infinitude of `6t - 1` Primes -/

/-- **Lemma `\label{2le_18}`**: If `b` and `b ⋆ c = 1 - b - c` are `∘`-divisible by `a`,
then `c` is `∘`-divisible by `a` (generalized to all `a : ℤ`; see
`circDvd_ne_zero_of_circDvd_op_zero` for the nonzero case). -/
theorem circDvd_of_circDvd_op_zero {a b c : ℤ}
    (hb : CircDvd a b) (hbc : CircDvd a (1 - b - c)) : CircDvd a c := by
  rcases hb with ⟨x, rfl⟩
  rcases hbc with ⟨y, hy⟩
  refine ⟨1 - x - y, ?_⟩
  rw [circOp_op_left, ← hy]
  ring

/-- **Lemma `\label{2le_18}` (with `a ≠ 0`)**: When `a ≠ 0`, `CircDvd a b` and
`CircDvd a (1 - b - c)` yield `CircDvd a c` together with `c ≠ 0`. -/
theorem circDvd_ne_zero_of_circDvd_op_zero {a b c : ℤ} (ha : a ≠ 0)
    (hb : CircDvd a b) (hbc : CircDvd a (1 - b - c)) : CircDvd a c ∧ c ≠ 0 :=
  have hc := circDvd_of_circDvd_op_zero hb hbc
  ⟨hc, ne_zero_of_circDvd ha hc⟩

/-- **Section 13.2 (L945)**: The only odd `∘`-prime integer is `1`. -/
theorem circPrime_and_odd_iff (a : ℤ) : CircPrime a ∧ Odd a ↔ a = 1 := by
  constructor
  · rintro ⟨ha, hodd⟩
    have hp : Nat.Prime (3 * a - 1).natAbs := (circPrime_iff_prime_natAbs a).mp ha
    have heven : Even (3 * a - 1).natAbs := by
      rw [Int.natAbs_even]
      rcases hodd with ⟨k, rfl⟩
      refine ⟨3 * k + 1, ?_⟩
      ring
    have h2 : (3 * a - 1).natAbs = 2 := hp.even_iff.mp heven
    omega
  · rintro rfl
    exact ⟨circPrime_one, by decide⟩

/-- **Section 13.2 (L945)**: An even integer `2k` is `∘`-prime if and only if `|6k - 1|`
is prime. -/
theorem circPrime_two_mul_iff (k : ℤ) : CircPrime (2 * k) ↔ Nat.Prime (6 * k - 1).natAbs := by
  rw [circPrime_iff_prime_natAbs, show 3 * (2 * k) - 1 = 6 * k - 1 by ring]

/-- **Section 13.2 (L945)**: Euclid-style infinitude of `∘`-primes via `p₁ ∘ ⋯ ∘ p_k ⋆ 0`
and Lemma `\label{2le_18}`: no finite set of integers contains all `∘`-primes. -/
theorem exists_circPrime_not_mem (S : Finset ℤ) : ∃ q : ℤ, CircPrime q ∧ q ∉ S := by
  classical
  let T : Finset ℤ := insert 2 (S.filter CircPrime)
  let B : ℤ := circProd T.val
  let C : ℤ := 1 - B
  have h2T : (2 : ℤ) ∈ T.val := by simp [T]
  have hB_ne_one : B ≠ 1 := by
    intro hB1
    have h2dvd : CircDvd 2 B := circDvd_circProd_of_mem h2T
    have h5dvd : sigmaInt 2 ∣ sigmaInt 1 := (circDvd_iff_sigmaInt_dvd 2 1).mp (hB1 ▸ h2dvd)
    simp [sigmaInt_apply] at h5dvd
  have hC0 : C ≠ 0 := sub_ne_zero.mpr (Ne.symm hB_ne_one)
  obtain ⟨s, hs0, hs_prime, hs_prod⟩ := circPrime_factorization_exists hC0
  obtain ⟨q, hqs⟩ := Multiset.exists_mem_of_ne_zero hs0
  have hq_prime : CircPrime q := hs_prime q hqs
  refine ⟨q, hq_prime, fun hqS ↦ ?_⟩
  have hqT : q ∈ T.val := by
    simp only [T, Finset.mem_val, Finset.mem_insert, Finset.mem_filter]
    right
    exact ⟨hqS, hq_prime⟩
  have hqB : CircDvd q B := circDvd_circProd_of_mem hqT
  have hqBC : CircDvd q (1 - B - 0) := by
    rw [sub_zero]
    change CircDvd q C
    rw [← hs_prod]
    exact circDvd_circProd_of_mem hqs
  have hq0 : CircDvd q 0 := circDvd_of_circDvd_op_zero hqB hqBC
  exact hq_prime.ne_zero ((circDvd_zero_iff q).mp hq0)

private theorem list_prod_even_odd_sign {l : List ℤ} (hl : ∀ x ∈ l, x < 0) :
    (Even l.length → 0 < l.prod) ∧ (Odd l.length → l.prod < 0) := by
  induction l with
  | nil =>
      refine ⟨fun _ ↦ by simp, fun hodd ↦ ?_⟩
      simp at hodd
  | cons a t ih =>
      have ha : a < 0 := hl a (by simp)
      have ht := ih fun x hx ↦ hl x (by simp [hx])
      refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
      · have htodd : Odd t.length := by
          rw [List.length_cons, Nat.even_add_one] at heven
          exact Nat.not_even_iff_odd.mp heven
        rw [List.prod_cons]
        exact mul_pos_of_neg_of_neg ha (ht.2 htodd)
      · have hteven : Even t.length := by
          rw [List.length_cons, Nat.odd_add_one] at hodd
          exact Nat.not_odd_iff_even.mp hodd
        rw [List.prod_cons]
        exact mul_neg_of_neg_of_pos ha (ht.1 hteven)

private theorem multiset_prod_neg_of_odd_card {u : Multiset ℤ} (hu : ∀ x ∈ u, x < 0)
    (hodd : Odd u.card) : u.prod < 0 := by
  refine Quotient.inductionOn u (fun l hl hodd' ↦ ?_) hu hodd
  exact (list_prod_even_odd_sign hl).2 hodd'

/-- **Section 13.2 (L945)**: Euclid-style proof that there are infinitely many primes of the
form `6t - 1`, using the `∘`-product `(1 ∘ q₁ ∘ ⋯ ∘ q_r) ⋆ 0` (duplicating one factor if `r`
is even) and Lemma `\label{2le_18}`. -/
theorem infinitely_many_primes_six_mul_sub_one :
    ∀ N : ℕ, ∃ t : ℕ, 0 < t ∧ Nat.Prime (6 * t - 1) ∧ N ≤ 6 * t - 1 := by
  intro N
  classical
  let M : ℕ := max N 6
  let S : Finset ℕ := (Finset.range M).filter fun t ↦ 0 < t ∧ Nat.Prime (6 * t - 1)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.one_pos, by decide⟩
    omega
  let L₀ : List ℕ := S.toList
  have hL₀_ne : L₀ ≠ [] := List.ne_nil_of_mem (Finset.mem_toList.mpr h1S)
  let L₁ : List ℕ := if Even L₀.length then L₀.head hL₀_ne :: L₀ else L₀
  have hL₁_odd : Odd L₁.length := by
    by_cases he : Even L₀.length
    · simp only [L₁, he, ↓reduceIte, List.length_cons]
      exact Nat.not_even_iff_odd.mp (by rw [Nat.even_add_one]; exact not_not.mpr he)
    · simp only [L₁, he, ↓reduceIte]
      exact Nat.not_even_iff_odd.mp he
  have hL₁_mem : ∀ t ∈ L₁, t ∈ S := by
    intro t ht
    by_cases he : Even L₀.length
    · simp only [L₁, he, ↓reduceIte, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact Finset.mem_toList.mp (List.head_mem hL₀_ne)
      · exact Finset.mem_toList.mp ht'
    · simp only [L₁, he, ↓reduceIte] at ht
      exact Finset.mem_toList.mp ht
  let qs : Multiset ℤ := (L₁.map fun t : ℕ ↦ 2 * (t : ℤ) : List ℤ)
  let B : ℤ := circOp 1 (circProd qs)
  let C : ℤ := 1 - B
  have hqs_neg : ∀ y ∈ qs.map sigmaInt, y < 0 := by
    intro y hy
    simp only [qs, Multiset.mem_map, Multiset.mem_coe, List.mem_map] at hy
    rcases hy with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have ht_pos : 0 < t := (Finset.mem_filter.mp (hL₁_mem t ht)).2.1
    simp only [sigmaInt_apply]
    omega
  have hqs_odd : Odd (qs.map sigmaInt).card := by
    simpa [qs] using hL₁_odd
  have hprod_neg : (qs.map sigmaInt).prod < 0 := multiset_prod_neg_of_odd_card hqs_neg hqs_odd
  have hsigB_pos : 0 < sigmaInt B := by
    rw [show B = circOp 1 (circProd qs) from rfl, sigmaInt_circOp, sigmaInt_one,
      sigmaInt_circProd]
    exact mul_pos_of_neg_of_neg (by decide) hprod_neg
  have hB_ne0 : B ≠ 0 := by
    intro h0
    have h1 := ((circOp_eq_zero_iff 1 (circProd qs)).mp h0).1
    omega
  have hB_neg : B < 0 := by
    simp only [sigmaInt_apply] at hsigB_pos
    omega
  have hC_pos : 0 < C := by
    dsimp [C]
    omega
  have hC_ne0 : C ≠ 0 := ne_of_gt hC_pos
  have hsigC_neg : sigmaInt C < 0 := by
    simp only [sigmaInt_apply]
    omega
  have hB_odd : Odd B := (circDvd_one_iff B).mp (circDvd_circOp_left 1 (circProd qs))
  have hC_even : Even C := by
    dsimp [C]
    rw [Int.even_sub']
    exact iff_of_true (by decide) hB_odd
  obtain ⟨s, _, hs_prime, hs_prod⟩ := circPrime_factorization_exists hC_ne0
  have hq_exists : ∃ q ∈ s, sigmaInt q < 0 := by
    by_contra hnone
    push Not at hnone
    have hnonneg : ∀ y ∈ s.map sigmaInt, 0 ≤ y := by
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨q, hqs', rfl⟩
      exact hnone q hqs'
    have h0 : 0 ≤ sigmaInt C := by
      rw [← hs_prod, sigmaInt_circProd]
      exact Multiset.prod_nonneg hnonneg
    omega
  rcases hq_exists with ⟨q, hqs_mem, hq_sig⟩
  have hq_prime : CircPrime q := hs_prime q hqs_mem
  have hq_pos : 0 < q := by
    simp only [sigmaInt_apply] at hq_sig
    omega
  have hq_ne1 : q ≠ 1 := by
    rintro rfl
    have h1C : CircDvd 1 C := by
      rw [← hs_prod]
      exact circDvd_circProd_of_mem hqs_mem
    have hC_odd : Odd C := (circDvd_one_iff C).mp h1C
    exact (Int.not_even_iff_odd.mpr hC_odd) hC_even
  have hq_even : Even q := by
    rw [← Int.not_odd_iff_even]
    intro hodd
    exact hq_ne1 ((circPrime_and_odd_iff q).mp ⟨hq_prime, hodd⟩)
  rcases even_iff_exists_two_mul.mp hq_even with ⟨k, rfl⟩
  have hk_pos : 0 < k := by omega
  lift k to ℕ using le_of_lt hk_pos with t
  have ht_pos : 0 < t := by omega
  have hpt : Nat.Prime (6 * t - 1) := by
    have hp := (circPrime_two_mul_iff (t : ℤ)).mp hq_prime
    have habs : (6 * (t : ℤ) - 1).natAbs = 6 * t - 1 := by omega
    rwa [habs] at hp
  have ht_not_lt : ¬ t < M := by
    intro hlt
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ht_pos, hpt⟩
    have htL₁ : t ∈ L₁ := by
      by_cases he : Even L₀.length
      · simp only [L₁, he, ↓reduceIte, List.mem_cons]
        right
        exact Finset.mem_toList.mpr htS
      · simp only [L₁, he, ↓reduceIte]
        exact Finset.mem_toList.mpr htS
    have hq_in_qs : 2 * (t : ℤ) ∈ qs := by
      simp only [qs, Multiset.mem_coe, List.mem_map]
      exact ⟨t, htL₁, rfl⟩
    have hqB : CircDvd (2 * (t : ℤ)) B :=
      circDvd_trans (circDvd_circProd_of_mem hq_in_qs) (circDvd_circOp_right 1 (circProd qs))
    have hqBC : CircDvd (2 * (t : ℤ)) (1 - B - 0) := by
      rw [sub_zero]
      change CircDvd (2 * (t : ℤ)) C
      rw [← hs_prod]
      exact circDvd_circProd_of_mem hqs_mem
    have hq0 : CircDvd (2 * (t : ℤ)) 0 := circDvd_of_circDvd_op_zero hqB hqBC
    exact hq_prime.ne_zero ((circDvd_zero_iff (2 * (t : ℤ))).mp hq0)
  refine ⟨t, ht_pos, hpt, ?_⟩
  omega

end EllipticGroup

end Papers.arxiv_2201_05553
