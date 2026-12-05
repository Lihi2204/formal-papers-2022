module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Maffei, A. W. Roscoe, "Delay Encryption
   by Cubing", arXiv:2205.05594, https://arxiv.org/abs/2205.05594. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Safe Primes and Section 2

This module formalizes Section 2 of Ivo Maffei and A. W. Roscoe,
*Delay Encryption by Cubing* (`arXiv:2205.05594`, `main.tex`).

## Main definitions

* `Papers.arxiv_2205_05594.MulDag`: parallel modular-multiplication DAG model for Section 2's
  sequentiality conjecture (`\label{seqAssump}`, `main.tex:115-117`).
* `Papers.arxiv_2205_05594.IsSafePrime`: safe prime predicate (`p` and `(p - 1) / 2` both prime).
* `Papers.arxiv_2205_05594.decryptExp`: decryption exponent `b = (1 + 2 * (p - 1)) / 3`.
* `Papers.arxiv_2205_05594.invExpSet`, `maxInvBitsize`, `hardSet`, `easyCount`: formalizations
  of `\mathcal{B}_m`, `H_m`, `\mathcal{H}_m^\epsilon`, and `K_m^\epsilon` (`main.tex:211-216`).

## Main results

* `Papers.arxiv_2205_05594.mulDag_depth_ge_log`: unconditional sequential-depth lower bound
  `⌊log₂ y⌋` for parallel modular-multiplication DAGs computing `x ↦ x^y mod p`.
* `Papers.arxiv_2205_05594.cubing_decrypt_eq`: decryption correctness `(x^3)^b = x` in `ZMod p`
  for every safe prime `p ≠ 7`, plus `not_cubing_injective_seven` noting the `p = 7` boundary.
* `Papers.arxiv_2205_05594.theorem_safe_prime_minimal`: repaired Theorem 1 (`\label{th:safe}`,
  `main.tex:218-239`), proving `K_m^ε = 2` for safe primes with `3 ≤ ε < H_m`, `K_{m'}^ε ≥ 2` for
  all moduli `m'` with `ε < H_{m'}`, and explicit counterexamples (`counterexample_safe_prime_prime`
  at `m = 59, m' = 41, ε = 5` and `counterexample_safe_prime_composite` at `m = 23, m' = 16, ε = 3`)
  when competing moduli `m'` of the same bitsize satisfy `H_{m'} ≤ ε`.
* `Papers.arxiv_2205_05594.card_order_q_eq_order_two_q` and `padding_order_check_iff`: order
  distribution and padding check (`main.tex:244-248`).
* `Papers.arxiv_2205_05594.randomised_padding_bound_iff`: seed-length bound (`main.tex:266-270`).
-/

public section

namespace Papers.arxiv_2205_05594

/-! ### Section 2: Sequentiality Conjecture (`\label{seqAssump}`, `main.tex:115-117`) -/

/-- A parallel modular-multiplication DAG (straight-line program with constant `1`, input `x`,
and binary modular multiplication gates). Its depth measures the number of sequential modular
multiplications along the longest path. -/
inductive MulDag : Type where
  /-- Constant `1`. -/
  | one : MulDag
  /-- Input base `x`. -/
  | input : MulDag
  /-- Modular multiplication of two previously computed subexpressions. -/
  | mul : MulDag → MulDag → MulDag
  deriving DecidableEq

/-- Sequential multiplication depth of a `MulDag`. -/
def MulDag.depth : MulDag → ℕ
  | .one => 0
  | .input => 0
  | .mul a b => max a.depth b.depth + 1

/-- Evaluation of a `MulDag` at `x : ZMod p`. -/
def MulDag.eval (p : ℕ) (x : ZMod p) : MulDag → ZMod p
  | .one => 1
  | .input => x
  | .mul a b => a.eval p x * b.eval p x

/-- Exact exponent computed by a `MulDag` as a monomial `x ^ exp`. -/
def MulDag.exp : MulDag → ℕ
  | .one => 0
  | .input => 1
  | .mul a b => a.exp + b.exp

/-- Every `MulDag` evaluates to `x ^ d.exp` in `ZMod p`. -/
theorem MulDag.eval_eq_pow (d : MulDag) (p : ℕ) (x : ZMod p) :
    d.eval p x = x ^ d.exp := by
  induction d with
  | one => simp [eval, exp]
  | input => simp [eval, exp]
  | mul a b iha ihb => simp [eval, exp, iha, ihb, pow_add]

/-- The exponent computed by a `MulDag` is bounded by `2 ^ d.depth`. -/
theorem MulDag.exp_le_two_pow_depth (d : MulDag) : d.exp ≤ 2 ^ d.depth := by
  induction d with
  | one => simp [exp, depth]
  | input => simp [exp, depth]
  | mul a b iha ihb =>
    simp only [exp, depth, pow_succ, mul_two]
    have ha : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hb : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega

/-- Unconditional sequentiality lower bound for parallel modular-multiplication DAGs
(`main.tex:115-117`): if a `MulDag` computes `x ↦ x ^ y` on `ZMod p` for a
prime `p` and `y < p - 1`, then its sequential multiplication depth is at least
`⌊log₂ y⌋ = Nat.log 2 y`. -/
theorem mulDag_depth_ge_log {p y : ℕ} (hp : p.Prime) (hyp : y < p - 1)
    (d : MulDag) (hd : ∀ x : ZMod p, d.eval p x = x ^ y) :
    Nat.log 2 y ≤ d.depth := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hpow_zmod : (g : ZMod p) ^ d.exp = (g : ZMod p) ^ y := by
    rw [← d.eval_eq_pow p (g : ZMod p), hd (g : ZMod p)]
  have hpow : g ^ d.exp = g ^ y :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow_zmod)
  have hmod : d.exp ≡ y [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
  have hle : y ≤ d.exp := by
    rw [Nat.ModEq, hord, Nat.mod_eq_of_lt hyp] at hmod
    exact hmod ▸ Nat.mod_le d.exp (p - 1)
  have hpow2 : y ≤ 2 ^ d.depth := hle.trans d.exp_le_two_pow_depth
  exact (Nat.log_mono_right hpow2).trans (by rw [Nat.log_pow (by omega)])

/-- Abstract statement of Conjecture 1 (Sequentiality, `main.tex:115-117`):
for a given sequential modular-multiplication cost function `cost p x y`, computing `x^y mod p`
requires at least `⌊log₂ y⌋` sequential modular multiplications. -/
def SequentialityConjecture (cost : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x y : ℕ, x < p → y < p → Nat.log 2 y ≤ cost p x y

/-- Characterization of `SequentialityConjecture`. -/
theorem sequentialityConjecture_iff (cost : ℕ → ℕ → ℕ → ℕ) :
    SequentialityConjecture cost ↔
      ∀ p : ℕ, p.Prime → ∀ x y : ℕ, x < p → y < p → Nat.log 2 y ≤ cost p x y :=
  Iff.rfl

/-! ### Sections 2.1–2.2: Safe Primes, Setup, Encryption, and Decryption (`main.tex:121-183`) -/

/-- A natural number `m` is a safe prime if `m` is prime and `(m - 1) / 2` (its Sophie Germain
prime) is also prime (`main.tex:138`). -/
def IsSafePrime (m : ℕ) : Prop :=
  m.Prime ∧ ((m - 1) / 2).Prime

/-- Equivalent `m = 2 * q + 1` characterization of safe primes. -/
theorem isSafePrime_iff {m : ℕ} :
    IsSafePrime m ↔ ∃ q : ℕ, q.Prime ∧ m.Prime ∧ m = 2 * q + 1 := by
  constructor
  · rintro ⟨hm, hq⟩
    refine ⟨(m - 1) / 2, hq, hm, ?_⟩
    have hm2 : 2 < m := by
      have := hq.two_le
      omega
    have hodd : Odd m := hm.odd_of_ne_two (by omega)
    rcases hodd with ⟨k, rfl⟩
    omega
  · rintro ⟨q, hq, hm, rfl⟩
    refine ⟨hm, ?_⟩
    simpa [Nat.add_sub_cancel] using hq

/-- Every safe prime satisfies `5 ≤ m`. -/
theorem IsSafePrime.five_le {m : ℕ} (hm : IsSafePrime m) : 5 ≤ m := by
  rcases isSafePrime_iff.mp hm with ⟨q, hq, _, rfl⟩
  have := hq.two_le
  omega

/-- Every safe prime is nonzero. -/
theorem IsSafePrime.ne_zero {m : ℕ} (hm : IsSafePrime m) : m ≠ 0 := by
  have := hm.five_le
  omega

/-- For any safe prime `m = 2 * q + 1 ≠ 7`, the Sophie Germain prime satisfies `q % 3 = 2`. -/
theorem IsSafePrime.sophieGermain_mod_three {m q : ℕ} (hm : m.Prime) (hq : q.Prime)
    (hmq : m = 2 * q + 1) (h7 : m ≠ 7) : q % 3 = 2 := by
  have hq3 : q ≠ 3 := by
    intro h
    subst h
    exact h7 (by omega)
  have hmod0 : q % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | h3
    · omega
    · exact hq3 h3.symm
  have hmod1 : q % 3 ≠ 1 := by
    intro h1
    have hdvd : 3 ∣ m := by omega
    rcases (Nat.dvd_prime hm).mp hdvd with h | h3
    · omega
    · have := hq.two_le
      omega
  omega

/-- For any safe prime `m ≠ 7`, `(m - 1) % 3 = 1`. -/
theorem IsSafePrime.sub_one_mod_three {m : ℕ} (hm : IsSafePrime m) (h7 : m ≠ 7) :
    (m - 1) % 3 = 1 := by
  rcases isSafePrime_iff.mp hm with ⟨q, hq, hmp, rfl⟩
  have hqmod := IsSafePrime.sophieGermain_mod_three hmp hq rfl h7
  omega

/-- For any safe prime `m ≠ 7`, `Nat.Coprime (m - 1) 3` (`main.tex:243`). -/
theorem IsSafePrime.coprime_sub_one_three {m : ℕ} (hm : IsSafePrime m) (h7 : m ≠ 7) :
    Nat.Coprime (m - 1) 3 := by
  have hmod := hm.sub_one_mod_three h7
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]
  norm_num

/-- Decryption exponent `b = (1 + 2 * (p - 1)) / 3` from Figure 1 (`main.tex:129`). -/
def decryptExp (p : ℕ) : ℕ :=
  (1 + 2 * (p - 1)) / 3

/-- Exact divisibility `3 * decryptExp p = 1 + 2 * (p - 1)` for safe primes `p ≠ 7`. -/
theorem three_mul_decryptExp {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7) :
    3 * decryptExp p = 1 + 2 * (p - 1) := by
  have hmod := hp.sub_one_mod_three h7
  unfold decryptExp
  omega

/-- Cubing encryption `m ↦ m ^ 3` on `ZMod p` (`main.tex:144`). -/
def encryptCube (p : ℕ) (m : ZMod p) : ZMod p :=
  m ^ 3

/-- Cubing decryption `c ↦ c ^ (decryptExp p)` on `ZMod p` (`main.tex:145`). -/
def decryptCube (p : ℕ) (c : ZMod p) : ZMod p :=
  c ^ decryptExp p

/-- Decryption correctness (`main.tex:179-180`): for every safe prime `p ≠ 7` and every
`x : ZMod p`, `decryptCube p (encryptCube p x) = x`. -/
theorem cubing_decrypt_eq {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7) (x : ZMod p) :
    decryptCube p (encryptCube p x) = x := by
  have : Fact p.Prime := ⟨hp.1⟩
  unfold decryptCube encryptCube
  rw [← pow_mul, three_mul_decryptExp hp h7]
  by_cases hx : x = 0
  · subst hx
    have hp5 : 5 ≤ p := hp.five_le
    rw [zero_pow (by omega)]
  · rw [pow_add, pow_one, mul_comm 2 (p - 1), pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow,
      mul_one]

/-- Encryption is also the right inverse of decryption for safe primes `p ≠ 7`. -/
theorem cubing_encrypt_decrypt_eq {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7) (c : ZMod p) :
    encryptCube p (decryptCube p c) = c := by
  have : Fact p.Prime := ⟨hp.1⟩
  unfold decryptCube encryptCube
  rw [← pow_mul, mul_comm, three_mul_decryptExp hp h7]
  by_cases hc : c = 0
  · subst hc
    have hp5 : 5 ≤ p := hp.five_le
    rw [zero_pow (by omega)]
  · rw [pow_add, pow_one, mul_comm 2 (p - 1), pow_mul, ZMod.pow_card_sub_one_eq_one hc, one_pow,
      mul_one]

/-- Cubing `x ↦ x ^ 3` is a permutation (bijection) of `ZMod p` for every safe prime `p ≠ 7`. -/
theorem cubing_bijective {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7) :
    Function.Bijective (encryptCube p) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨decryptCube p, cubing_decrypt_eq hp h7, cubing_encrypt_decrypt_eq hp h7⟩

/-- The cubing map `fun x : ZMod p => x ^ 3` is injective for every safe prime `p ≠ 7`. -/
theorem pow_three_injective {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7) :
    Function.Injective (fun x : ZMod p => x ^ 3) :=
  (cubing_bijective hp h7).1

/-- Boundary note (`main.tex:140` vs `main.tex:234,243`): `7` is a safe prime, yet cubing is not
injective on `ZMod 7` because `1 ^ 3 = 2 ^ 3` in `ZMod 7`. -/
theorem not_cubing_injective_seven : IsSafePrime 7 ∧ ¬ Function.Injective (encryptCube 7) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro hinj
  have h : encryptCube 7 (1 : ZMod 7) = encryptCube 7 (2 : ZMod 7) := by decide
  have h12 : (1 : ZMod 7) = (2 : ZMod 7) := hinj h
  exact absurd h12 (by decide)

/-- General exponent decryption (`main.tex:181`): for any unit `x : (ZMod p)ˣ` and any `a : ℕ`
with `3 * a ≡ 1 [MOD orderOf x]`, `(x ^ 3) ^ a = x`. -/
theorem unit_cube_pow_eq_of_modEq {p a : ℕ} (x : (ZMod p)ˣ)
    (ha : 3 * a ≡ 1 [MOD orderOf x]) : (x ^ 3) ^ a = x := by
  rw [← pow_mul]
  simpa [pow_one] using pow_eq_pow_iff_modEq.mpr ha

/-! ### Section 2.3.1: Theorem 1 (`\label{th:safe}`, `main.tex:211-249`) -/

/-- Explicit modular inverse of `3` modulo `d` (`main.tex:224-229`). -/
theorem three_inv_mod_formula {d : ℕ} (hd : 2 ≤ d) :
    (d % 3 = 1 → (2 * d + 1) / 3 < d ∧ 0 < (2 * d + 1) / 3 ∧
      3 * ((2 * d + 1) / 3) ≡ 1 [MOD d]) ∧
    (d % 3 = 2 → (d + 1) / 3 < d ∧ 0 < (d + 1) / 3 ∧
      3 * ((d + 1) / 3) ≡ 1 [MOD d]) ∧
    (d % 3 = 0 → ∀ b : ℕ, ¬ (3 * b ≡ 1 [MOD d])) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h0 b hb => ?_⟩
  · refine ⟨by omega, by omega, ?_⟩
    have hmul : 3 * ((2 * d + 1) / 3) = 2 * d + 1 := by omega
    rw [hmul, Nat.ModEq]
    simp
  · refine ⟨by omega, by omega, ?_⟩
    have hmul : 3 * ((d + 1) / 3) = d + 1 := by omega
    rw [hmul, Nat.ModEq]
    simp
  · have h3d : 3 ∣ d := Nat.dvd_of_mod_eq_zero h0
    have h3mod : 3 * b % 3 = 1 % 3 := hb.of_dvd h3d
    omega

/-- Uniqueness of the modular inverse `b < d` of `3` modulo `d`. -/
theorem three_inv_mod_unique {d b₁ b₂ : ℕ} (hb₁ : b₁ < d) (hb₂ : b₂ < d)
    (h1 : 3 * b₁ ≡ 1 [MOD d]) (h2 : 3 * b₂ ≡ 1 [MOD d]) : b₁ = b₂ := by
  have hcop : Nat.Coprime 3 d := by
    by_contra hnc
    have hdvd : 3 ∣ d := by
      have hne : Nat.gcd 3 d ≠ 1 := hnc
      have hle : Nat.gcd 3 d ∣ 3 := Nat.gcd_dvd_left 3 d
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hle with h | h
      · exact absurd h hne
      · exact h ▸ Nat.gcd_dvd_right 3 d
    have := h1.of_dvd hdvd
    rw [Nat.ModEq] at this
    omega
  have hmul : 3 * b₁ ≡ 3 * b₂ [MOD d] := h1.trans h2.symm
  have hcancel : b₁ ≡ b₂ [MOD d] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
  rw [Nat.ModEq, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hcancel
  exact hcancel

/-- Bitsize `⌊log₂ b⌋ + 1` of a positive integer `b` (`main.tex:211`). -/
def bitSize (b : ℕ) : ℕ :=
  Nat.log 2 b + 1

/-- The set `\mathcal{B}_m` of pairs `(⌊log₂ b⌋ + 1, x)` where `x ∈ (ZMod m)ˣ`, `0 < b < ord(x)`,
and `3 * b ≡ 1 [MOD ord(x)]` (`main.tex:211`). Requiring `0 < b` avoids evaluating `log₂ 0` at
`x = 1` (where `ord(1) = 1`), matching the intended domain where `b` is a positive exponent. -/
noncomputable def invExpSet (m : ℕ) [NeZero m] : Finset (ℕ × (ZMod m)ˣ) :=
  Finset.univ.biUnion fun x : (ZMod m)ˣ =>
    ((Finset.Ioo 0 (orderOf x)).filter fun b => 3 * b ≡ 1 [MOD orderOf x]).image
      fun b => (bitSize b, x)

/-- Membership characterization for `invExpSet m`. -/
theorem mem_invExpSet_iff {m d : ℕ} [NeZero m] {x : (ZMod m)ˣ} :
    (d, x) ∈ invExpSet m ↔
      ∃ b : ℕ, 0 < b ∧ b < orderOf x ∧ 3 * b ≡ 1 [MOD orderOf x] ∧ bitSize b = d := by
  simp only [invExpSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_Ioo, Prod.mk.injEq]
  constructor
  · rintro ⟨y, b, ⟨⟨hb0, hblt⟩, hmod⟩, rfl, rfl⟩
    exact ⟨b, hb0, hblt, hmod, rfl⟩
  · rintro ⟨b, hb0, hblt, hmod, rfl⟩
    exact ⟨x, b, ⟨⟨hb0, hblt⟩, hmod⟩, rfl, rfl⟩

/-- Maximal inversion-exponent bitsize `H_m = max { d | (d, x) ∈ B_m }` (`main.tex:212`). -/
noncomputable def maxInvBitsize (m : ℕ) [NeZero m] : ℕ :=
  (invExpSet m).sup Prod.fst

/-- Every `(d, x) ∈ invExpSet m` satisfies `d ≤ maxInvBitsize m`. -/
theorem le_maxInvBitsize {m d : ℕ} [NeZero m] {x : (ZMod m)ˣ} (h : (d, x) ∈ invExpSet m) :
    d ≤ maxInvBitsize m :=
  Finset.le_sup (f := Prod.fst) h

/-- The hard subset `\mathcal{H}_m^\epsilon` of units whose inverse-exponent bitsize lies strictly
within `ε` of `H_m` (`main.tex:213`). -/
noncomputable def hardSet (m : ℕ) [NeZero m] (ε : ℕ) : Finset (ZMod m)ˣ :=
  ((invExpSet m).filter fun p => maxInvBitsize m - p.1 < ε).image Prod.snd

/-- Membership characterization for `hardSet m ε`. -/
theorem mem_hardSet_iff {m ε : ℕ} [NeZero m] {x : (ZMod m)ˣ} :
    x ∈ hardSet m ε ↔ ∃ d, (d, x) ∈ invExpSet m ∧ maxInvBitsize m - d < ε := by
  simp only [hardSet, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨d, y, ⟨hmem, hlt⟩, rfl⟩
    exact ⟨d, hmem, hlt⟩
  · rintro ⟨d, hmem, hlt⟩
    exact ⟨d, x, ⟨hmem, hlt⟩, rfl⟩

/-- The easy-element count `K_m^\epsilon = |Z_m^*| - |H_m^\epsilon|` (`main.tex:216`). -/
noncomputable def easyCount (m : ℕ) [NeZero m] (ε : ℕ) : ℕ :=
  Fintype.card (ZMod m)ˣ - (hardSet m ε).card

/-- `1 : (ZMod m)ˣ` never belongs to `hardSet m ε`. -/
theorem one_not_mem_hardSet (m : ℕ) [NeZero m] (ε : ℕ) : (1 : (ZMod m)ˣ) ∉ hardSet m ε := by
  rw [mem_hardSet_iff]
  rintro ⟨d, hd, -⟩
  rcases mem_invExpSet_iff.mp hd with ⟨b, hb0, hblt, _, _⟩
  rw [orderOf_one] at hblt
  omega

/-- For `m ≥ 3`, `-1 ≠ 1` in `(ZMod m)ˣ` and `orderOf (-1 : (ZMod m)ˣ) = 2`. -/
theorem orderOf_neg_one_zmod_units {m : ℕ} (hm : 3 ≤ m) :
    (-1 : (ZMod m)ˣ) ≠ 1 ∧ orderOf (-1 : (ZMod m)ˣ) = 2 := by
  have : NeZero m := ⟨by omega⟩
  have hne : (-1 : (ZMod m)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod m) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod m) = 0 := by
      have : (1 : ZMod m) + 1 = 0 := by
        calc (1 : ZMod m) + 1 = (-1 : ZMod m) + 1 := by rw [hv]
        _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨hne, ?_⟩
  apply orderOf_eq_prime
  · simp
  · exact hne

/-- For `m ≥ 3` and `ε < maxInvBitsize m`, `-1 : (ZMod m)ˣ` does not belong to `hardSet m ε`. -/
theorem neg_one_not_mem_hardSet {m ε : ℕ} [NeZero m] (hm : 3 ≤ m) (hε : ε < maxInvBitsize m) :
    (-1 : (ZMod m)ˣ) ∉ hardSet m ε := by
  rw [mem_hardSet_iff]
  rintro ⟨d, hd, hlt⟩
  rcases mem_invExpSet_iff.mp hd with ⟨b, hb0, hblt, _, rfl⟩
  rw [(orderOf_neg_one_zmod_units hm).2] at hblt
  have hb1 : b = 1 := by omega
  subst hb1
  have hbit : bitSize 1 = 1 := by simp [bitSize]
  rw [hbit] at hlt
  omega

/-- Lower bound (`main.tex:232`): for every nonzero modulus `m` and every `ε < maxInvBitsize m`,
`2 ≤ easyCount m ε`. (Note that `ε < maxInvBitsize m` automatically forces `3 ≤ m`.) -/
theorem two_le_easyCount {m ε : ℕ} [NeZero m] (hε : ε < maxInvBitsize m) :
    2 ≤ easyCount m ε := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have h12 : m = 1 ∨ m = 2 := by omega
    have hcard : Fintype.card (ZMod m)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient]
      rcases h12 with rfl | rfl <;> decide
    have hH0 : maxInvBitsize m ≤ 0 := by
      unfold maxInvBitsize
      rw [Finset.sup_le_iff]
      rintro ⟨d, x⟩ hx
      rcases mem_invExpSet_iff.mp hx with ⟨b, hb0, hblt, _, _⟩
      have hdvd : orderOf x ∣ 1 := hcard ▸ orderOf_dvd_card
      have hord1 : orderOf x = 1 := Nat.eq_one_of_dvd_one hdvd
      omega
    omega
  have h1 : (1 : (ZMod m)ˣ) ∉ hardSet m ε := one_not_mem_hardSet m ε
  have hneg : (-1 : (ZMod m)ˣ) ∉ hardSet m ε := neg_one_not_mem_hardSet hm3 hε
  have hne : (-1 : (ZMod m)ˣ) ≠ 1 := (orderOf_neg_one_zmod_units hm3).1
  have hsub : ({1, -1} : Finset (ZMod m)ˣ) ⊆ Finset.univ \ hardSet m ε := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_sdiff]
    rcases hy with rfl | rfl
    · exact ⟨Finset.mem_univ _, h1⟩
    · exact ⟨Finset.mem_univ _, hneg⟩
  have hcard_pair : ({1, -1} : Finset (ZMod m)ˣ).card = 2 := Finset.card_pair hne.symm
  have hle : 2 ≤ (Finset.univ \ hardSet m ε).card := hcard_pair ▸ Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hle
  exact hle

/-- In `(ZMod m)ˣ` for a safe prime `m = 2 * q + 1`, every unit has order in `{1, 2, q, 2 * q}`
(`main.tex:234`). -/
theorem safePrime_unit_order_mem {m q : ℕ} (hm : m.Prime) (hq : q.Prime) (hmq : m = 2 * q + 1)
    (x : (ZMod m)ˣ) :
    orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = q ∨ orderOf x = 2 * q := by
  have : Fact m.Prime := ⟨hm⟩
  have hdvd : orderOf x ∣ 2 * q := by
    have h := orderOf_dvd_card (x := x)
    rw [ZMod.card_units] at h
    have heq : m - 1 = 2 * q := by omega
    exact heq ▸ h
  rcases (Nat.dvd_mul).mp hdvd with ⟨a, b, ha, hb, heq⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> omega

/-- For any safe prime `m = 2 * q + 1`, the only units of order `1` or `2` are `1` and `-1`
(`main.tex:237`). -/
theorem safePrime_order_one_or_two_iff {m : ℕ} (hm : IsSafePrime m) (x : (ZMod m)ˣ) :
    (orderOf x = 1 ∨ orderOf x = 2) ↔ x = 1 ∨ x = -1 := by
  have : Fact m.Prime := ⟨hm.1⟩
  have hm3 : 3 ≤ m := by have := hm.five_le; omega
  constructor
  · rintro (h1 | h2)
    · exact Or.inl (orderOf_eq_one_iff.mp h1)
    · have hsq : x ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one x
      have hsqv : (x : ZMod m) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
      rcases sq_eq_one_iff.mp hsqv with hv | hv
      · exact Or.inl (Units.ext hv)
      · exact Or.inr (Units.ext hv)
  · rintro (rfl | rfl)
    · exact Or.inl orderOf_one
    · exact Or.inr (orderOf_neg_one_zmod_units hm3).2

/-- Bitsize gap bound (`main.tex:236-237`): for `q % 3 = 2`,
`bitSize ((4 * q + 1) / 3) ≤ bitSize ((q + 1) / 3) + 2`. -/
theorem safePrime_inv_bitSize_gap {q : ℕ} (hq : q % 3 = 2) :
    bitSize ((4 * q + 1) / 3) ≤ bitSize ((q + 1) / 3) + 2 := by
  set b₁ := (q + 1) / 3
  set b₂ := (4 * q + 1) / 3
  have hb1_pos : 1 ≤ b₁ := by omega
  have hb2_lt : b₂ < 4 * b₁ := by omega
  have hlog : Nat.log 2 b₂ ≤ Nat.log 2 b₁ + 2 := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.log_lt_iff_lt_pow (by omega) (by omega)]
    have hlt1 : b₁ < 2 ^ (Nat.log 2 b₁ + 1) := Nat.lt_pow_succ_log_self (by omega) b₁
    calc b₂ < 4 * b₁ := hb2_lt
      _ < 4 * 2 ^ (Nat.log 2 b₁ + 1) := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      _ = 2 ^ (Nat.log 2 b₁ + 2 + 1) := by ring
  unfold bitSize
  omega

/-- For a safe prime `m = 2 * q + 1 > 7`, `maxInvBitsize m = bitSize ((4 * q + 1) / 3)`. -/
theorem maxInvBitsize_safePrime {m q : ℕ} [NeZero m] (hm : m.Prime) (hq : q.Prime)
    (hmq : m = 2 * q + 1) (h7 : 7 < m) :
    maxInvBitsize m = bitSize ((4 * q + 1) / 3) := by
  have : Fact m.Prime := ⟨hm⟩
  have hqmod : q % 3 = 2 := IsSafePrime.sophieGermain_mod_three hm hq hmq (by omega)
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  apply le_antisymm
  · unfold maxInvBitsize
    rw [Finset.sup_le_iff]
    rintro ⟨d, x⟩ hx
    rcases mem_invExpSet_iff.mp hx with ⟨b, hb0, hblt, hmod, rfl⟩
    have hord := safePrime_unit_order_mem hm hq hmq x
    have hble : b ≤ (4 * q + 1) / 3 := by
      rcases hord with h1 | h2 | hq' | h2q
      · omega
      · rw [h2] at hblt; omega
      · rw [hq'] at hblt hmod
        have hform := (three_inv_mod_formula (d := q) (by omega)).2.1 hqmod
        have heq := three_inv_mod_unique hblt hform.1 hmod hform.2.2
        omega
      · rw [h2q] at hblt hmod
        have h2qmod : (2 * q) % 3 = 1 := by omega
        have hform := (three_inv_mod_formula (d := 2 * q) (by omega)).1 h2qmod
        have heq := three_inv_mod_unique hblt hform.1 hmod hform.2.2
        omega
    unfold bitSize
    exact Nat.add_le_add_right (Nat.log_mono_right hble) 1
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod m)ˣ)
    have hordg : orderOf g = 2 * q := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      omega
    have h2qmod : (2 * q) % 3 = 1 := by omega
    have hform := (three_inv_mod_formula (d := 2 * q) (by omega)).1 h2qmod
    have hmem : (bitSize ((4 * q + 1) / 3), g) ∈ invExpSet m := by
      rw [mem_invExpSet_iff]
      refine ⟨(4 * q + 1) / 3, by omega, ?_, ?_, rfl⟩
      · rw [hordg]; omega
      · rw [hordg]; simpa [show 2 * (2 * q) + 1 = 4 * q + 1 by ring] using hform.2.2
    exact le_maxInvBitsize hmem

private lemma maxInvBitsize_five_le : maxInvBitsize 5 ≤ 2 := by
  unfold maxInvBitsize
  rw [Finset.sup_le_iff]
  rintro ⟨d, x⟩ hx
  rcases mem_invExpSet_iff.mp hx with ⟨b, hb0, hblt, _, rfl⟩
  have hord : orderOf x ≤ 4 := by
    have hd := orderOf_dvd_card (x := x)
    have hcard : Fintype.card (ZMod 5)ˣ = 4 := by decide
    exact Nat.le_of_dvd (by omega) (hcard ▸ hd)
  have hble : b ≤ 3 := by omega
  have hlog : Nat.log 2 b ≤ 1 := (Nat.log_mono_right hble).trans (by decide)
  unfold bitSize
  omega

private lemma maxInvBitsize_seven_le : maxInvBitsize 7 ≤ 1 := by
  unfold maxInvBitsize
  rw [Finset.sup_le_iff]
  rintro ⟨d, x⟩ hx
  rcases mem_invExpSet_iff.mp hx with ⟨b, hb0, hblt, hmod, rfl⟩
  have hdvd : orderOf x ∣ 6 := by
    have hcard : Fintype.card (ZMod 7)ˣ = 6 := by decide
    exact hcard ▸ orderOf_dvd_card (x := x)
  have hne0 : orderOf x % 3 ≠ 0 := by
    intro h0
    exact (three_inv_mod_formula (d := orderOf x) (by omega)).2.2 h0 b hmod
  have hle6 : orderOf x ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  have hord2 : orderOf x ≤ 2 := by
    have : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 6 := by
      interval_cases h : orderOf x <;> omega
    rcases this with h | h | h | h <;> omega
  have hb1 : b = 1 := by omega
  subst hb1
  simp [bitSize]

/-- For every safe prime `m` and `3 ≤ ε < maxInvBitsize m`, `easyCount m ε = 2`
(`main.tex:218-239`, Theorem 1 `\label{th:safe}`). -/
theorem easyCount_safePrime_eq_two {m ε : ℕ} [NeZero m] (hm : IsSafePrime m)
    (hε3 : 3 ≤ ε) (hεH : ε < maxInvBitsize m) :
    easyCount m ε = 2 := by
  rcases isSafePrime_iff.mp hm with ⟨q, hq, hmp, hmq⟩
  have h7 : 7 < m := by
    by_contra hle
    have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
    rcases hq23 with rfl | rfl
    · have hm5 : m = 5 := by omega
      subst hm5
      have := maxInvBitsize_five_le
      omega
    · have hm7 : m = 7 := by omega
      subst hm7
      have := maxInvBitsize_seven_le
      omega
  have hqmod : q % 3 = 2 := IsSafePrime.sophieGermain_mod_three hmp hq hmq (by omega)
  have hH : maxInvBitsize m = bitSize ((4 * q + 1) / 3) :=
    maxInvBitsize_safePrime hmp hq hmq h7
  have hhard : hardSet m ε = Finset.univ \ {1, -1} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rintro rfl; exact one_not_mem_hardSet m ε hx
      · rintro rfl; exact neg_one_not_mem_hardSet (by omega) hεH hx
    · rintro ⟨hx1, hxn1⟩
      have hnot12 : ¬ (orderOf x = 1 ∨ orderOf x = 2) := by
        rw [safePrime_order_one_or_two_iff hm]
        tauto
      have hord : orderOf x = q ∨ orderOf x = 2 * q := by
        rcases safePrime_unit_order_mem hmp hq hmq x with h1 | h2 | hq' | h2q
        · exact absurd (Or.inl h1) hnot12
        · exact absurd (Or.inr h2) hnot12
        · exact Or.inl hq'
        · exact Or.inr h2q
      rw [mem_hardSet_iff]
      rcases hord with hq' | h2q
      · refine ⟨bitSize ((q + 1) / 3), ?_, ?_⟩
        · rw [mem_invExpSet_iff]
          have hform := (three_inv_mod_formula (d := q) (by have := hq.two_le; omega)).2.1 hqmod
          exact ⟨(q + 1) / 3, hform.2.1, hq'.symm ▸ hform.1, hq'.symm ▸ hform.2.2, rfl⟩
        · rw [hH]
          have hgap := safePrime_inv_bitSize_gap hqmod
          omega
      · refine ⟨bitSize ((4 * q + 1) / 3), ?_, ?_⟩
        · rw [mem_invExpSet_iff]
          have h2qmod : (2 * q) % 3 = 1 := by omega
          have hform := (three_inv_mod_formula (d := 2 * q) (by have := hq.two_le; omega)).1 h2qmod
          refine ⟨(4 * q + 1) / 3, by omega, ?_, ?_, rfl⟩
          · rw [h2q]; omega
          · rw [h2q]; simpa [show 2 * (2 * q) + 1 = 4 * q + 1 by ring] using hform.2.2
        · rw [hH]; omega
  unfold easyCount
  rw [hhard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hne : (1 : (ZMod m)ˣ) ≠ -1 := (orderOf_neg_one_zmod_units (by omega)).1.symm
  have hpair : ({1, -1} : Finset (ZMod m)ˣ).card = 2 := Finset.card_pair hne
  have h2le : 2 ≤ Fintype.card (ZMod m)ˣ := by
    have : Fact m.Prime := ⟨hmp⟩
    rw [ZMod.card_units]
    omega
  rw [hpair]
  omega

/-- **Theorem 1 (`\label{th:safe}`, `main.tex:218-239`, repaired)**:
If `m` is a safe prime and `3 ≤ ε < H_m`, then `K_m^ε = 2` is minimal among all nonzero moduli
`m'` satisfying `ε < H_{m'}` (the exact condition used in the paper's lower-bound proof at
`main.tex:232`). Without `ε < H_{m'}` on competing moduli of the same bitsize, minimality fails;
see `counterexample_safe_prime_prime` and `counterexample_safe_prime_composite`. -/
theorem theorem_safe_prime_minimal {m ε : ℕ} [NeZero m] (hm : IsSafePrime m)
    (hε3 : 3 ≤ ε) (hεH : ε < maxInvBitsize m) :
    easyCount m ε = 2 ∧
      ∀ m' : ℕ, [NeZero m'] → ε < maxInvBitsize m' → easyCount m ε ≤ easyCount m' ε := by
  have h2 := easyCount_safePrime_eq_two hm hε3 hεH
  exact ⟨h2, fun m' _ hm' => h2.symm ▸ two_le_easyCount hm'⟩

private lemma easyCount_eq_one_of_card_coprime_three {m ε : ℕ} [NeZero m]
    (hcop : ¬ 3 ∣ Fintype.card (ZMod m)ˣ) (hε : 0 < ε) (hH : maxInvBitsize m ≤ ε) :
    easyCount m ε = 1 := by
  have hhard : hardSet m ε = Finset.univ \ {1} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro hx rfl
      exact one_not_mem_hardSet m ε hx
    · intro hx1
      have hord_pos : 0 < orderOf x := orderOf_pos x
      have hord_ne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
      have hord2 : 2 ≤ orderOf x := by omega
      have hndvd3 : orderOf x % 3 ≠ 0 := by
        intro h0
        exact hcop ((Nat.dvd_of_mod_eq_zero h0).trans orderOf_dvd_card)
      have hex : ∃ b, 0 < b ∧ b < orderOf x ∧ 3 * b ≡ 1 [MOD orderOf x] := by
        have hf := three_inv_mod_formula hord2
        have h12 : orderOf x % 3 = 1 ∨ orderOf x % 3 = 2 := by omega
        rcases h12 with h1 | h2
        · exact ⟨(2 * orderOf x + 1) / 3, (hf.1 h1).2.1, (hf.1 h1).1, (hf.1 h1).2.2⟩
        · exact ⟨(orderOf x + 1) / 3, (hf.2.1 h2).2.1, (hf.2.1 h2).1, (hf.2.1 h2).2.2⟩
      rcases hex with ⟨b, hb0, hblt, hmod⟩
      rw [mem_hardSet_iff]
      refine ⟨bitSize b, mem_invExpSet_iff.mpr ⟨b, hb0, hblt, hmod, rfl⟩, ?_⟩
      have hbit1 : 1 ≤ bitSize b := by unfold bitSize; omega
      omega
  unfold easyCount
  rw [hhard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
  have hpos : 1 ≤ Fintype.card (ZMod m)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
  omega

/-- Counterexample for unrestricted same-bitsize comparison (`main.tex:216,218-220`) using a
6-bit prime: `m = 59` is a 6-bit safe prime with `H_59 = 6`, `3 ≤ 5 < 6`, and `K_59^5 = 2`,
while the 6-bit prime `m' = 41` has `bitSize 41 = bitSize 59 = 6`, `H_41 ≤ 5`, and
`K_41^5 = 1 < 2 = K_59^5`. -/
theorem counterexample_safe_prime_prime :
    IsSafePrime 59 ∧ Nat.Prime 41 ∧ bitSize 59 = bitSize 41 ∧
    3 ≤ 5 ∧ 5 < maxInvBitsize 59 ∧ easyCount 41 5 < easyCount 59 5 := by
  have hH59 : maxInvBitsize 59 = 6 := by
    have h := maxInvBitsize_safePrime (m := 59) (q := 29) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hbit : bitSize ((4 * 29 + 1) / 3) = 6 := by decide
    exact h.trans hbit
  have hK59 : easyCount 59 5 = 2 :=
    easyCount_safePrime_eq_two ⟨by norm_num, by norm_num⟩ (by omega) (by omega)
  have hH41 : maxInvBitsize 41 ≤ 5 := by
    unfold maxInvBitsize
    rw [Finset.sup_le_iff]
    rintro ⟨d, x⟩ hx
    rcases mem_invExpSet_iff.mp hx with ⟨b, hb0, hblt, hmod, rfl⟩
    have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    have hcard : Fintype.card (ZMod 41)ˣ = 40 := by rw [ZMod.card_units]
    have hdvd : orderOf x ∣ 40 := hcard ▸ orderOf_dvd_card
    have hle40 : orderOf x ≤ 40 := Nat.le_of_dvd (by omega) hdvd
    have hble : b ≤ 27 := by
      by_cases h40 : orderOf x = 40
      · rw [h40] at hblt hmod
        have hform := (three_inv_mod_formula (d := 40) (by omega)).1 (by norm_num)
        have heq := three_inv_mod_unique hblt hform.1 hmod hform.2.2
        omega
      · have hle20 : orderOf x ≤ 20 := by
          rcases hdvd with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | k
            · omega
            · omega
            · omega
          nlinarith
        omega
    have hlog : Nat.log 2 b ≤ 4 := (Nat.log_mono_right hble).trans (by decide)
    unfold bitSize
    omega
  have hK41 : easyCount 41 5 = 1 := by
    have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    have hcard : Fintype.card (ZMod 41)ˣ = 40 := by rw [ZMod.card_units]
    exact easyCount_eq_one_of_card_coprime_three (by rw [hcard]; norm_num) (by omega) hH41
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by decide, by omega, by omega, by omega⟩

/-- Counterexample for unrestricted same-bitsize comparison (`main.tex:216,218-220`) using a
5-bit composite modulus: `m = 23` is a 5-bit safe prime with `H_23 = 4`, `ε = 3`, and
`K_23^3 = 2`, while `m' = 16` has `bitSize 16 = bitSize 23 = 5`, `H_16 ≤ 3`, and
`K_16^3 = 1 < 2 = K_23^3`. -/
theorem counterexample_safe_prime_composite :
    IsSafePrime 23 ∧ bitSize 23 = bitSize 16 ∧
    3 ≤ 3 ∧ 3 < maxInvBitsize 23 ∧ easyCount 16 3 < easyCount 23 3 := by
  have hH23 : maxInvBitsize 23 = 4 := by
    have h := maxInvBitsize_safePrime (m := 23) (q := 11) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hbit : bitSize ((4 * 11 + 1) / 3) = 4 := by decide
    exact h.trans hbit
  have hK23 : easyCount 23 3 = 2 :=
    easyCount_safePrime_eq_two ⟨by norm_num, by norm_num⟩ le_rfl (by omega)
  have hcard16 : Fintype.card (ZMod 16)ˣ = 8 := by decide
  have hH16 : maxInvBitsize 16 ≤ 3 := by
    unfold maxInvBitsize
    rw [Finset.sup_le_iff]
    rintro ⟨d, x⟩ hx
    rcases mem_invExpSet_iff.mp hx with ⟨b, hb0, hblt, _, rfl⟩
    have hdvd : orderOf x ∣ 8 := hcard16 ▸ orderOf_dvd_card
    have hle8 : orderOf x ≤ 8 := Nat.le_of_dvd (by omega) hdvd
    have hble : b ≤ 7 := by omega
    have hlog : Nat.log 2 b ≤ 2 := (Nat.log_mono_right hble).trans (by decide)
    unfold bitSize
    omega
  have hK16 : easyCount 16 3 = 1 :=
    easyCount_eq_one_of_card_coprime_three (by rw [hcard16]; norm_num) (by omega) hH16
  refine ⟨⟨by norm_num, by norm_num⟩, by decide, le_rfl, by omega, by omega⟩

/-- Non-vacuity witness for `theorem_safe_prime_minimal` at the safe prime `m = 23`, `ε = 3`. -/
theorem theorem_safe_prime_minimal_nonvacuous :
    ∃ m ε : ℕ, ∃ _ : NeZero m, IsSafePrime m ∧ 3 ≤ ε ∧ ε < maxInvBitsize m ∧
      easyCount m ε = 2 := by
  have hH23 : maxInvBitsize 23 = 4 := by
    have h := maxInvBitsize_safePrime (m := 23) (q := 11) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hbit : bitSize ((4 * 11 + 1) / 3) = 4 := by decide
    exact h.trans hbit
  exact ⟨23, 3, inferInstance, ⟨by norm_num, by norm_num⟩, le_rfl, by omega,
    easyCount_safePrime_eq_two ⟨by norm_num, by norm_num⟩ le_rfl (by omega)⟩

/-! ### Order Distribution and Padding Check (`main.tex:244-248`) -/

/-- For a safe prime `p = 2 * q + 1 > 7`, the number of units of order `q` and the number of
units of order `2 * q` are both equal to `q - 1` (`main.tex:244`). -/
theorem card_order_q_eq_order_two_q {p q : ℕ} [NeZero p] (hp : p.Prime) (hq : q.Prime)
    (hpq : p = 2 * q + 1) (h7 : 7 < p) :
    (Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = q).card = q - 1 ∧
    (Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = 2 * q).card = q - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq3 : 3 ≤ q := by omega
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  have hneg1_ord : orderOf (-1 : (ZMod p)ˣ) = 2 := (orderOf_neg_one_zmod_units (by omega)).2
  have hneg_map : ∀ x : (ZMod p)ˣ, orderOf x = q ↔ orderOf (-x) = 2 * q := by
    intro x
    have hcop : Nat.Coprime (orderOf (-1 : (ZMod p)ˣ)) (orderOf x) →
        orderOf (-x) = orderOf (-1 : (ZMod p)ˣ) * orderOf x := fun hc => by
      simpa [neg_one_mul] using
        (Commute.all (-1 : (ZMod p)ˣ) x).orderOf_mul_eq_mul_orderOf_of_coprime hc
    constructor
    · intro hx
      have hc : Nat.Coprime (orderOf (-1 : (ZMod p)ˣ)) (orderOf x) := by
        rw [hneg1_ord, hx]
        refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
        rcases hodd_q with ⟨k, rfl⟩
        omega
      rw [hcop hc, hneg1_ord, hx]
    · intro hnx
      have hordx := safePrime_unit_order_mem hp hq hpq x
      rcases hordx with h1 | h2 | hqx | h2qx
      · rw [orderOf_eq_one_iff.mp h1, hneg1_ord] at hnx; omega
      · have hx12 : x = 1 ∨ x = -1 := (safePrime_order_one_or_two_iff ⟨hp, by
          simpa [hpq] using hq⟩ x).mp (Or.inr h2)
        rcases hx12 with rfl | rfl
        · rw [orderOf_one] at h2; omega
        · simp at hnx; omega
      · exact hqx
      · have hsq : (-x) ^ q = 1 := by
          have hxq_sq : (x ^ q) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, ← h2qx, pow_orderOf_eq_one]
          have hxq_ne1 : x ^ q ≠ 1 := by
            intro h1
            have hd := orderOf_dvd_of_pow_eq_one h1
            rw [h2qx] at hd
            have := Nat.le_of_dvd (by omega) hd
            omega
          have hxq_neg1 : x ^ q = -1 := by
            have hval : ((x ^ q : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
              simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hxq_sq
            rcases sq_eq_one_iff.mp hval with h1 | hm1
            · exact absurd (Units.ext h1) hxq_ne1
            · exact Units.ext hm1
          rw [neg_pow, hodd_q.neg_one_pow, hxq_neg1]
          simp
        have hd := orderOf_dvd_of_pow_eq_one hsq
        rw [hnx] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
  set Sq := Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = q
  set S2q := Finset.univ.filter fun x : (ZMod p)ˣ => orderOf x = 2 * q
  have hbij : Sq.card = S2q.card := by
    refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
    · intro x hx
      simp only [Sq, S2q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hneg_map x).mp hx
    · intro x₁ _ x₂ _ h
      exact neg_injective h
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      simp only [Sq, S2q, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hneg_map (-y)).mpr (by simpa using hy)
  have hsum : Sq.card + S2q.card = 2 * (q - 1) := by
    have hunion : Sq ∪ S2q = Finset.univ \ {1, -1} := by
      ext x
      simp only [Sq, S2q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro (hqx | h2qx)
        · refine ⟨?_, ?_⟩
          · rintro rfl; rw [orderOf_one] at hqx; omega
          · rintro rfl; rw [hneg1_ord] at hqx; omega
        · refine ⟨?_, ?_⟩
          · rintro rfl; rw [orderOf_one] at h2qx; omega
          · rintro rfl; rw [hneg1_ord] at h2qx; omega
      · rintro ⟨hx1, hxn1⟩
        rcases safePrime_unit_order_mem hp hq hpq x with h1 | h2 | hqx | h2qx
        · exact absurd (orderOf_eq_one_iff.mp h1) hx1
        · rcases (safePrime_order_one_or_two_iff ⟨hp, by simpa [hpq] using hq⟩ x).mp (Or.inr h2)
            with rfl | rfl
          · exact absurd rfl hx1
          · exact absurd rfl hxn1
        · exact Or.inl hqx
        · exact Or.inr h2qx
    have hdisj : Disjoint Sq S2q := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Sq, S2q, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega
    have hpair : ({1, -1} : Finset (ZMod p)ˣ).card = 2 :=
      Finset.card_pair (orderOf_neg_one_zmod_units (by omega)).1.symm
    have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, hcard_u, hpair]
    omega
  exact ⟨by omega, by omega⟩

/-- Padding check (`main.tex:247-248`): for a safe prime `p` and a unit `x : (ZMod p)ˣ`,
`x` does not have order `1` or `2` if and only if `(x : ZMod p) ^ 2 - 1 ≠ 0`
(equivalently `p` does not divide `x.val ^ 2 - 1`). -/
theorem padding_order_check_iff {p : ℕ} (hp : IsSafePrime p) (x : (ZMod p)ˣ) :
    (orderOf x ≠ 1 ∧ orderOf x ≠ 2) ↔ (x : ZMod p) ^ 2 - 1 ≠ 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  rw [← not_or, safePrime_order_one_or_two_iff hp, sub_ne_zero]
  constructor
  · intro h hsq
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h (Or.inl (Units.ext h1))
    · exact h (Or.inr (Units.ext hm1))
  · rintro h (rfl | rfl)
    · exact h (by simp)
    · exact h (by simp)

/-! ### Section 2.3.2: Randomisation in the Padding Scheme (`main.tex:266-270`) -/

/-- Padding randomness seed-length bound (`main.tex:266-270`): for `C > 0`, `n > 1`, and `ε > 0`,
Bob's guessing probability `C * (n - 1) / 2 ^ (l + 1)` is strictly bounded by `ε` if and only if
`l > log₂ C + log₂ (n - 1) - log₂ ε - 1`. -/
theorem randomised_padding_bound_iff {C n ε l : ℝ} (hC : 0 < C) (hn : 1 < n) (hε : 0 < ε) :
    C * ((n - 1) / (2 : ℝ) ^ (l + 1)) < ε ↔
      Real.logb 2 C + Real.logb 2 (n - 1) - Real.logb 2 ε - 1 < l := by
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hdiv : C * ((n - 1) / (2 : ℝ) ^ (l + 1)) < ε ↔
      C * (n - 1) / ε < (2 : ℝ) ^ (l + 1) := by
    rw [mul_div_assoc', div_lt_iff₀ h2pos, div_lt_iff₀ hε, mul_comm ε]
  rw [hdiv]
  have hposL : 0 < C * (n - 1) / ε := div_pos (mul_pos hC hn1) hε
  rw [← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hposL h2pos]
  rw [Real.logb_div (mul_pos hC hn1).ne' hε.ne', Real.logb_mul hC.ne' hn1.ne',
    Real.logb_rpow (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2205_05594
