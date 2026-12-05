module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01076.RabinCertificates

/-!
# Kronecker Big-`Nat` Polynomial Arithmetic over `ZMod 3`

Base-`2^24` Kronecker substitution encoding polynomials in `(ZMod 3)[X]` as single natural numbers,
enabling fast kernel reduction (`decide`) for high-degree polynomial multiplication, normalization,
translation `X ↦ X + 1`, sign-flip `X ↦ -X`, and product verification.

## Main declarations

* `base24`, `powB`, `pow4`, `powB3`: radix constants and precomputed power tables.
* `normTree`, `negTailTree`, `unpack4ToB`, `negOddTree`, `compAddOneRaw`: tree operators.
* `polyOfNat`, `DigitsLe`, `digitsLeBool`: semantic decoding to `(ZMod 3)[X]` and digit bounds.
* `packB`, `brkNat`, `mulN`, `addN`, `prodN` with `*_spec`, `normTree_pres`, and `polyOfNat_inj`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Base-`2^24` Radix Constants and Precomputed Power Tables -/

/-- The Kronecker packing radix `2^24`. -/
@[expose] def base24 : ℕ := 0x1000000

/-- Chunk radix `16^95` used to represent large powers cleanly. -/
@[expose] def limbBase : ℕ :=
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Reconstruct a natural number from little-endian base-`limbBase` chunks. -/
@[expose] def fromChunks : List ℕ → ℕ
  | [] => 0
  | a :: l => a + limbBase * fromChunks l

/-- Precomputed table of `base24 ^ (2 ^ k)` for `k ≤ 9`. -/
@[expose] def powB : ℕ → ℕ
  | 0 => base24
  | 1 => fromChunks [0x1000000000000]
  | 2 => fromChunks [0x1000000000000000000000000]
  | 3 => fromChunks [0x1000000000000000000000000000000000000000000000000]
  | 4 => fromChunks [0x0, 0x10]
  | 5 => fromChunks [0x0, 0x0, 0x100]
  | 6 => fromChunks [0x0, 0x0, 0x0, 0x0, 0x10000]
  | 7 => fromChunks [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x100000000]
  | 8 => fromChunks [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10000000000000000]
  | 9 => fromChunks [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x100000000000000000000000000000000]
  | _ => 0

/-- Precomputed table of `4 ^ (2 ^ k)` for `k ≤ 7`, used to unpack base-`4` certificates. -/
@[expose] def pow4 : ℕ → ℕ
  | 0 => 0x4
  | 1 => 0x10
  | 2 => 0x100
  | 3 => 0x10000
  | 4 => 0x100000000
  | 5 => 0x10000000000000000
  | 6 => 0x100000000000000000000000000000000
  | 7 => 0x10000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

/-- Precomputed table of `base24 ^ (3 ^ k)` for `k ≤ 4`, used for `X ↦ X + 1` composition. -/
@[expose] def powB3 : ℕ → ℕ
  | 0 => base24
  | 1 => fromChunks [0x1000000000000000000]
  | 2 => fromChunks [0x1000000000000000000000000000000000000000000000000000000]
  | 3 => fromChunks [
    0x0, 0x10000000000000000000000000000000000000000000000000000000000000000000]
  | 4 => fromChunks [0, 0, 0, 0, 0, 0x100000000000]
  | _ => 0

private lemma powB_step : ∀ k ≤ 8, powB (k + 1) = powB k * powB k := by decide

/-- `powB k` equals `base24 ^ (2 ^ k)` for `k ≤ 9`. -/
theorem powB_eq {k : ℕ} (hk : k ≤ 9) : powB k = base24 ^ (2 ^ k) := by
  induction k with
  | zero => decide
  | succ j ih => rw [pow_succ, mul_two, pow_add, ← ih (by omega), powB_step j (by omega)]

private lemma powB3_step : ∀ k ≤ 3, powB3 (k + 1) = powB3 k * powB3 k * powB3 k := by decide

/-- `powB3 k` equals `base24 ^ (3 ^ k)` for `k ≤ 4`. -/
theorem powB3_eq {k : ℕ} (hk : k ≤ 4) : powB3 k = base24 ^ (3 ^ k) := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, show 3 ^ j * 3 = 3 ^ j + 3 ^ j + 3 ^ j from by ring,
      pow_add, pow_add, ← ih (by omega), powB3_step j (by omega)]

/-! ### 2. Divide-and-Conquer Tree Operators -/

private def normTree2 : ℕ → ℕ → ℕ
  | 0, n => n % 3
  | k + 1, n => let sh := powB k; normTree2 k (n % sh) + normTree2 k (n / sh) * sh

/-- Reduce every base-`base24` digit of a `2^k`-digit packed polynomial modulo `3`. -/
@[expose] def normTree : ℕ → ℕ → ℕ
  | 0, n => n % 3
  | 1, n => let sh := powB 0; (n % sh) % 3 + ((n / sh) % 3) * sh
  | k + 2, n =>
    let s1 := powB k; let s2 := s1 * s1; let s3 := s2 * s1
    let r0 := n % s1; let d1 := n / s1; let r1 := d1 % s1
    let d2 := d1 / s1; let r2 := d2 % s1; let r3 := d2 / s1
    (if r0 == 0 then 0 else normTree k r0) + (if r1 == 0 then 0 else normTree k r1 * s1) +
    (if r2 == 0 then 0 else normTree k r2 * s2) + (if r3 == 0 then 0 else normTree k r3 * s3)

private lemma normTree2_zero : ∀ k : ℕ, normTree2 k 0 = 0
  | 0 => rfl
  | j + 1 => by simp [normTree2, normTree2_zero j]

private lemma normTree_eq_normTree2 {k : ℕ} (hk : k ≤ 9) :
    ∀ n : ℕ, normTree k n = normTree2 k n := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n; rcases k with _ | _ | j
    · rfl
    · simp only [normTree, normTree2]
    · have hpow : powB (j + 1) = powB j * powB j := powB_step j (by omega)
      set s1 := powB j; set s2 := s1 * s1; have hz := normTree2_zero j
      have h0 : ∀ x : ℕ, (if (x == 0) = true then 0 else normTree j x) = normTree2 j x :=
        fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hz, ih j (by omega) (by omega)]
      have h0m : ∀ x m : ℕ,
          (if (x == 0) = true then 0 else normTree j x * m) = normTree2 j x * m :=
        fun x m ↦ by by_cases hx : x = 0 <;> simp [hx, hz, ih j (by omega) (by omega)]
      rw [normTree2, hpow, normTree2, Nat.mod_mod_of_dvd n (dvd_mul_right s1 s1),
        Nat.mod_mul_right_div_self, normTree2, (Nat.div_div_eq_div_mul n s1 s1).symm]
      dsimp only [normTree]
      rw [h0, h0m, h0m, h0m]; ring

/-- Negate every base-`base24` digit of a `2^k`-digit packed polynomial modulo `3`. -/
@[expose] def negTailTree : ℕ → ℕ → ℕ
  | 0, n => (3 - n % 3) % 3
  | k + 1, n =>
    let sh := powB k; let lo := n % sh; let hi := n / sh
    (if lo == 0 then 0 else negTailTree k lo) + (if hi == 0 then 0 else negTailTree k hi * sh)

/-- Unpack a base-`4` compact polynomial encoding of length `2^k` into base-`base24`. -/
@[expose] def unpack4ToB : ℕ → ℕ → ℕ
  | 0, n => n % 4
  | k + 1, n =>
    let s4 := pow4 k; let sB := powB k; let lo := n % s4; let hi := n / s4
    (if lo == 0 then 0 else unpack4ToB k lo) + (if hi == 0 then 0 else unpack4ToB k hi * sB)

/-- Negate every odd-indexed base-`base24` digit modulo `3`, realizing `f ↦ f(-X)`. -/
@[expose] def negOddTree : ℕ → ℕ → ℕ
  | 0, n => n % 3
  | 1, n => let sh := powB 0; (n % sh) % 3 + ((3 - (n / sh) % 3) % 3) * sh
  | k + 1, n =>
    let sh := powB k; let lo := n % sh; let hi := n / sh
    (if lo == 0 then 0 else negOddTree k lo) + (if hi == 0 then 0 else negOddTree k hi * sh)

/-! ### 3. Decoding to `(ZMod 3)[X]` and Digit-Bound Predicates -/

/-- Decode a base-`base24` natural number as a polynomial in `(ZMod 3)[X]`. -/
noncomputable def polyOfNat : ℕ → (ZMod 3)[X]
  | 0 => 0
  | n + 1 => C (((n + 1) % base24 : ℕ) : ZMod 3) + X * polyOfNat ((n + 1) / base24)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

/-- Decoding `0` gives the zero polynomial. -/
@[simp] theorem polyOfNat_zero : polyOfNat 0 = 0 := by rw [polyOfNat]

/-- Recursive expansion of `polyOfNat n` at the least-significant base-`base24` digit. -/
theorem polyOfNat_eq (n : ℕ) :
    polyOfNat n = C ((n % base24 : ℕ) : ZMod 3) + X * polyOfNat (n / base24) := by
  cases n with | zero => simp [polyOfNat_zero] | succ k => rw [polyOfNat]

/-- Decoding `1` gives the constant polynomial `1`. -/
@[simp] theorem polyOfNat_one : polyOfNat 1 = 1 := by
  rw [polyOfNat_eq 1, show 1 % base24 = 1 from rfl, show 1 / base24 = 0 from rfl,
    polyOfNat_zero, mul_zero, add_zero, Nat.cast_one, map_one]

/-- `DigitsLe m M n` holds when `n` has at most `m` base-`base24` digits, each bounded by `M`. -/
def DigitsLe : ℕ → ℕ → ℕ → Prop
  | 0, _, n => n = 0
  | m + 1, M, n => n % base24 ≤ M ∧ DigitsLe m M (n / base24)

/-- Base case for `DigitsLe`. -/
@[simp] theorem digitsLe_zero (M n : ℕ) : DigitsLe 0 M n ↔ n = 0 := Iff.rfl

/-- Successor unfolding for `DigitsLe`. -/
@[simp] theorem digitsLe_succ (m M n : ℕ) :
    DigitsLe (m + 1) M n ↔ n % base24 ≤ M ∧ DigitsLe m M (n / base24) := Iff.rfl

/-- Computable Boolean checker for `DigitsLe m M n`. -/
@[expose] def digitsLeBool : ℕ → ℕ → ℕ → Bool
  | 0, _, n => n == 0
  | m + 1, M, n => decide (n % base24 ≤ M) && digitsLeBool m M (n / base24)

/-- `digitsLeBool m M n = true` iff `DigitsLe m M n`. -/
theorem digitsLeBool_eq_true (m M n : ℕ) :
    digitsLeBool m M n = true ↔ DigitsLe m M n := by
  induction m generalizing n with
  | zero => simp [digitsLeBool]
  | succ k ih => simp [digitsLeBool, ih]

/-- Zero satisfies `DigitsLe m M 0` for all `m` and `M`. -/
theorem digitsLe_zero_val (m M : ℕ) : DigitsLe m M 0 := by
  induction m with | zero => rfl | succ _ ih => simp [ih]

/-- Monotonicity of `DigitsLe` in the digit bound `M`. -/
theorem digitsLe_mono {m M₁ M₂ n : ℕ} (hM : M₁ ≤ M₂) (h : DigitsLe m M₁ n) :
    DigitsLe m M₂ n := by
  induction m generalizing n with
  | zero => exact h
  | succ k ih => exact ⟨le_trans h.1 hM, ih h.2⟩

/-- Weakening `DigitsLe m M n` to `DigitsLe (m + 1) M n`. -/
theorem digitsLe_succ_right {m M n : ℕ} (hn : DigitsLe m M n) :
    DigitsLe (m + 1) M n := by
  induction m generalizing n with
  | zero => rw [digitsLe_zero] at hn; subst hn; exact digitsLe_zero_val 1 M
  | succ k ih => exact ⟨hn.1, ih hn.2⟩

/-- Weakening `DigitsLe m₁ M n` to any `m₂ ≥ m₁`. -/
theorem digitsLe_weaken {m₁ m₂ M n : ℕ} (hm : m₁ ≤ m₂) (hn : DigitsLe m₁ M n) :
    DigitsLe m₂ M n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hn
  | succ k ih => exact digitsLe_succ_right (ih (Nat.le_add_right _ _))

/-- If `DigitsLe m M n` with `M < base24`, then `n < base24 ^ m`. -/
theorem digitsLe_lt {m M n : ℕ} (hM : M < base24) (hn : DigitsLe m M n) :
    n < base24 ^ m := by
  induction m generalizing n with
  | zero => rw [digitsLe_zero] at hn; subst hn; decide
  | succ k ih =>
    have h1 := ih hn.2; have h2 := lt_of_le_of_lt hn.1 hM
    rw [pow_succ', ← Nat.div_add_mod n base24]; nlinarith

/-- Splitting `DigitsLe (a + b) M n` at radix `base24 ^ a`. -/
theorem digitsLe_add_split {a b M n : ℕ} :
    DigitsLe (a + b) M n ↔
      DigitsLe a M (n % base24 ^ a) ∧ DigitsLe b M (n / base24 ^ a) := by
  induction a generalizing n with
  | zero =>
    rw [zero_add, pow_zero, Nat.mod_one, Nat.div_one, digitsLe_zero]
    exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  | succ r ih =>
    rw [Nat.succ_add, digitsLe_succ, digitsLe_succ]
    have hmod : (n % base24 ^ (r + 1)) % base24 = n % base24 := by
      rw [pow_succ', Nat.mod_mod_of_dvd n (dvd_mul_right base24 (base24 ^ r))]
    have hdiv1 : (n % base24 ^ (r + 1)) / base24 = (n / base24) % base24 ^ r := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_div_self]
    have hdiv2 : n / base24 ^ (r + 1) = (n / base24) / base24 ^ r := by
      rw [pow_succ, mul_comm, Nat.div_div_eq_div_mul]
    rw [hmod, hdiv1, hdiv2, ih]; tauto

/-- Binary splitting of `DigitsLe (2 ^ (k + 1)) M n`. -/
theorem digitsLe_split {k M n : ℕ} :
    DigitsLe (2 ^ (k + 1)) M n ↔
      DigitsLe (2 ^ k) M (n % base24 ^ (2 ^ k)) ∧
      DigitsLe (2 ^ k) M (n / base24 ^ (2 ^ k)) := by
  rw [pow_succ, mul_two]; exact digitsLe_add_split

/-- Decoding a shifted concatenation `a + b * base24 ^ m` when `a` fits in `m` digits. -/
theorem polyOfNat_add_mul_pow {a b m M : ℕ} (ha : DigitsLe m M a) (_hM : M < base24) :
    polyOfNat (a + b * base24 ^ m) = polyOfNat a + X ^ m * polyOfNat b := by
  induction m generalizing a with
  | zero => rw [digitsLe_zero] at ha; subst ha; simp [polyOfNat_zero]
  | succ k ih =>
    have hmod : (a + b * base24 ^ (k + 1)) % base24 = a % base24 := by
      rw [pow_succ', mul_left_comm, Nat.add_mul_mod_self_left]
    have hdiv : (a + b * base24 ^ (k + 1)) / base24 = a / base24 + b * base24 ^ k := by
      rw [pow_succ', mul_left_comm, Nat.add_mul_div_left _ _ (by decide)]
    rw [polyOfNat_eq (a + b * base24 ^ (k + 1)), hmod, hdiv, ih ha.2, polyOfNat_eq a]
    rw [pow_succ', mul_add, ← mul_assoc, mul_comm X (X ^ k), add_assoc]

/-- `DigitsLe m M n` with `1 ≤ m` implies `(polyOfNat n).natDegree < m`. -/
theorem polyOfNat_natDegree_lt {m M n : ℕ} (hm : 1 ≤ m) (hn : DigitsLe m M n) :
    (polyOfNat n).natDegree < m := by
  induction m generalizing n with
  | zero => omega
  | succ k ih =>
    rw [polyOfNat_eq n]
    by_cases hk : k = 0
    · subst hk; have h0 : n / base24 = 0 := (digitsLe_zero M _).mp hn.2
      rw [h0, polyOfNat_zero, mul_zero, add_zero, natDegree_C]; omega
    · have hlt := ih (by omega) hn.2
      have hX : (X * polyOfNat (n / base24)).natDegree < k + 1 := by
        by_cases h0 : polyOfNat (n / base24) = 0
        · rw [h0, mul_zero, natDegree_zero]; omega
        · rw [mul_comm, natDegree_mul_X h0]; omega
      exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by rw [natDegree_C]; omega) hX)

/-! ### 4. Correctness of Arithmetic and Tree Operators -/

private lemma polyOfNat_of_lt {n : ℕ} (hn : n < base24) :
    polyOfNat n = C ((n : ℕ) : ZMod 3) := by
  rw [polyOfNat_eq n, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn, polyOfNat_zero, mul_zero, add_zero]

private lemma digitsLe_one_of_lt {M n : ℕ} (hn : n ≤ M) (hM : M < base24) :
    DigitsLe 1 M n :=
  (digitsLe_succ 0 M n).mpr ⟨by rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hn hM)]; exact hn,
    Nat.div_eq_of_lt (lt_of_le_of_lt hn hM)⟩

private lemma normTree2_spec {k M n : ℕ} (hk : k ≤ 9) (hM : M < base24)
    (hn : DigitsLe (2 ^ k) M n) :
    DigitsLe (2 ^ k) 2 (normTree2 k n) ∧ polyOfNat (normTree2 k n) = polyOfNat n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn ⊢
    have hn_lt : n < base24 := digitsLe_lt hM hn
    have h3 : n % 3 < 3 := Nat.mod_lt n (by decide)
    rw [normTree2]
    refine ⟨digitsLe_one_of_lt (by omega) (by decide), ?_⟩
    rw [polyOfNat_of_lt (lt_trans h3 (by decide)), polyOfNat_of_lt hn_lt]
    exact congrArg C (ZMod.natCast_mod n 3)
  | succ j ih =>
    rw [digitsLe_split] at hn
    obtain ⟨hlo_d, hlo_p⟩ := ih (by omega) hn.1
    obtain ⟨hhi_d, hhi_p⟩ := ih (by omega) hn.2
    rw [normTree2, powB_eq (by omega)]
    have hlt := digitsLe_lt (by decide : 2 < base24) hlo_d
    refine ⟨digitsLe_split.mpr ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
        Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hlt, zero_add]
      exact ⟨hlo_d, hhi_d⟩
    · rw [polyOfNat_add_mul_pow hlo_d (by decide : 2 < base24), hlo_p, hhi_p,
        ← polyOfNat_add_mul_pow hn.1 hM, add_comm, mul_comm, Nat.div_add_mod]

/-- Correctness of `normTree`: reduces all digits to `≤ 2` while preserving `polyOfNat`. -/
theorem normTree_spec {k M n : ℕ} (hk : k ≤ 9) (hM : M < base24)
    (hn : DigitsLe (2 ^ k) M n) :
    DigitsLe (2 ^ k) 2 (normTree k n) ∧ polyOfNat (normTree k n) = polyOfNat n := by
  rw [normTree_eq_normTree2 hk n]; exact normTree2_spec hk hM hn

/-- Carry-free Kronecker addition preserves `polyOfNat` when `M₁ + M₂ < base24`. -/
theorem digitsLe_add {m M₁ M₂ a b : ℕ} (hM : M₁ + M₂ < base24)
    (ha : DigitsLe m M₁ a) (hb : DigitsLe m M₂ b) :
    DigitsLe m (M₁ + M₂) (a + b) ∧ polyOfNat (a + b) = polyOfNat a + polyOfNat b := by
  induction m generalizing a b with
  | zero => rw [digitsLe_zero] at ha hb; subst ha hb; simp [polyOfNat_zero]
  | succ k ih =>
    have hlt : a % base24 + b % base24 < base24 := by have := ha.1; have := hb.1; omega
    have hmod : (a + b) % base24 = a % base24 + b % base24 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    have hdiv : (a + b) / base24 = a / base24 + b / base24 := by
      rw [Nat.add_div (by decide), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
    obtain ⟨hd, hp⟩ := ih ha.2 hb.2
    refine ⟨(digitsLe_succ k (M₁ + M₂) (a + b)).mpr
      ⟨by have := ha.1; have := hb.1; omega, by rwa [hdiv]⟩, ?_⟩
    rw [polyOfNat_eq (a + b), hmod, hdiv, hp, polyOfNat_eq a, polyOfNat_eq b]
    simp only [Nat.cast_add, map_add]; ring

/-- Carry-free scalar multiplication preserves `polyOfNat` when `c * M < base24`. -/
theorem digitsLe_mul_const {m M c a : ℕ} (hc : c * M < base24) (ha : DigitsLe m M a) :
    DigitsLe m (c * M) (c * a) ∧ polyOfNat (c * a) = C (c : ZMod 3) * polyOfNat a := by
  induction m generalizing a with
  | zero => rw [digitsLe_zero] at ha; subst ha; simp [polyOfNat_zero]
  | succ k ih =>
    have hlt : c * (a % base24) < base24 := lt_of_le_of_lt (Nat.mul_le_mul_left c ha.1) hc
    have hsplit : c * a = c * (a % base24) + (c * (a / base24)) * base24 := by
      conv_lhs => rw [← Nat.div_add_mod a base24]
      ring
    have hmod : (c * a) % base24 = c * (a % base24) := by
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : (c * a) / base24 = c * (a / base24) := by
      rw [hsplit, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
    obtain ⟨hd, hp⟩ := ih ha.2
    refine ⟨(digitsLe_succ k (c * M) (c * a)).mpr
      ⟨by rw [hmod]; exact Nat.mul_le_mul_left c ha.1, by rwa [hdiv]⟩, ?_⟩
    rw [polyOfNat_eq (c * a), hmod, hdiv, hp, polyOfNat_eq a]
    simp only [Nat.cast_mul, map_mul]; ring

/-- Multiplying by `base24` shifts a packed polynomial by `X`. -/
theorem digitsLe_mul_base {m M n : ℕ} (hn : DigitsLe m M n) :
    DigitsLe (m + 1) M (n * base24) ∧ polyOfNat (n * base24) = X * polyOfNat n := by
  rw [digitsLe_succ, Nat.mul_mod_left, Nat.mul_div_left _ (by decide)]
  refine ⟨⟨Nat.zero_le M, hn⟩, ?_⟩
  rw [polyOfNat_eq (n * base24), Nat.mul_mod_left, Nat.mul_div_left _ (by decide),
    Nat.cast_zero, map_zero, zero_add]

/-- Carry-free Kronecker multiplication preserves `polyOfNat` when `m₁ * M₁ * M₂ < base24`. -/
theorem digitsLe_mul {m₁ m₂ M₁ M₂ a b : ℕ} (hM : m₁ * M₁ * M₂ < base24)
    (ha : DigitsLe m₁ M₁ a) (hb : DigitsLe m₂ M₂ b) :
    DigitsLe (m₁ + m₂) (m₁ * M₁ * M₂) (a * b) ∧
      polyOfNat (a * b) = polyOfNat a * polyOfNat b := by
  induction m₁ generalizing a with
  | zero => rw [digitsLe_zero] at ha; subst ha; simp [polyOfNat_zero, digitsLe_zero_val]
  | succ k ih =>
    have h1 : (a % base24) * M₂ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ ha.1
    have h2 : (k + 1) * M₁ * M₂ = M₁ * M₂ + k * M₁ * M₂ := by ring
    obtain ⟨hmul0_d, hmul0_p⟩ := digitsLe_mul_const (by omega : (a % base24) * M₂ < base24) hb
    obtain ⟨hih_d, hih_p⟩ := ih (by omega : k * M₁ * M₂ < base24) ha.2
    obtain ⟨hsh_d, hsh_p⟩ := digitsLe_mul_base hih_d
    obtain ⟨hadd_d, hadd_p⟩ := digitsLe_add
      (by omega : (a % base24) * M₂ + k * M₁ * M₂ < base24)
      (digitsLe_weaken (by omega) hmul0_d) hsh_d
    have hsplit : a * b = (a % base24) * b + (a / base24 * b) * base24 := by
      conv_lhs => rw [← Nat.div_add_mod a base24]
      ring
    rw [← hsplit] at hadd_d hadd_p
    refine ⟨?_, by rw [hadd_p, hmul0_p, hsh_p, hih_p, polyOfNat_eq a]; ring⟩
    rw [show k + 1 + m₂ = k + m₂ + 1 from by omega]
    exact digitsLe_mono (by omega) hadd_d

private lemma negTailTree_zero : ∀ k : ℕ, negTailTree k 0 = 0
  | 0 => rfl
  | j + 1 => by simp [negTailTree]

/-- Correctness of `negTailTree`: negates a packed polynomial modulo `3`. -/
theorem negTailTree_spec {k n : ℕ} (hk : k ≤ 9) (hn : DigitsLe (2 ^ k) 2 n) :
    DigitsLe (2 ^ k) 2 (negTailTree k n) ∧ polyOfNat (negTailTree k n) = -polyOfNat n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn ⊢
    have hn_lt : n < base24 := digitsLe_lt (by decide : 2 < base24) hn
    rw [negTailTree]; set t := (3 - n % 3) % 3
    have ht3 : t < 3 := Nat.mod_lt _ (by decide)
    refine ⟨digitsLe_one_of_lt (by omega) (by decide), ?_⟩
    rw [polyOfNat_of_lt (lt_trans ht3 (by decide)), polyOfNat_of_lt hn_lt, ← C_neg]
    congr 1; dsimp only [t]
    have hn3 : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
      · rw [← ZMod.natCast_mod n 3, h]; decide
  | succ j ih =>
    rw [digitsLe_split] at hn
    obtain ⟨hlo_d, hlo_p⟩ := ih (by omega) hn.1
    obtain ⟨hhi_d, hhi_p⟩ := ih (by omega) hn.2
    rw [negTailTree, powB_eq (by omega)]
    have h0 : ∀ x : ℕ, (if (x == 0) = true then 0 else negTailTree j x) = negTailTree j x :=
      fun x ↦ by by_cases hx : x = 0 <;> simp [hx, negTailTree_zero j]
    have h0m : ∀ x m : ℕ,
        (if (x == 0) = true then 0 else negTailTree j x * m) = negTailTree j x * m :=
      fun x m ↦ by by_cases hx : x = 0 <;> simp [hx, negTailTree_zero j]
    rw [h0, h0m]
    have hlt := digitsLe_lt (by decide : 2 < base24) hlo_d
    refine ⟨digitsLe_split.mpr ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
        Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hlt, zero_add]
      exact ⟨hlo_d, hhi_d⟩
    · rw [polyOfNat_add_mul_pow hlo_d (by decide : 2 < base24), hlo_p, hhi_p]
      have hsub := polyOfNat_add_mul_pow (b := n / base24 ^ (2 ^ j)) hn.1
        (by decide : 2 < base24)
      rw [mul_comm (n / base24 ^ (2 ^ j)), Nat.mod_add_div] at hsub
      rw [hsub]; ring

/-- `base24 ^ d` has `d + 1` digits bounded by `2` and decodes to `X ^ d`. -/
theorem polyOfNat_pow_base (d : ℕ) :
    DigitsLe (d + 1) 2 (base24 ^ d) ∧ polyOfNat (base24 ^ d) = X ^ d := by
  have h1 := polyOfNat_add_mul_pow (a := 0) (b := 1) (m := d) (M := 2) (digitsLe_zero_val d 2)
    (by decide)
  rw [zero_add, one_mul, polyOfNat_zero, polyOfNat_one, zero_add, mul_one] at h1
  refine ⟨?_, h1⟩
  have hpos : 0 < base24 ^ d := pow_pos (by decide) d
  exact (digitsLe_add_split (a := d) (b := 1) (M := 2) (n := base24 ^ d)).mpr
    ⟨by rw [Nat.mod_self]; exact digitsLe_zero_val d 2,
     by rw [Nat.div_self hpos]; exact digitsLe_one_of_lt (by decide) (by decide)⟩

/-- If `X ^ m * a = b` and `b.natDegree < m`, then `a = 0`. -/
theorem eq_zero_of_X_pow_mul_natDegree_lt {m : ℕ} {a b : (ZMod 3)[X]}
    (hb : b.natDegree < m) (heq : X ^ m * a = b) : a = 0 := by
  by_contra ha0
  have hdeg_lhs : (X ^ m * a).natDegree = m + a.natDegree := by
    rw [natDegree_mul (pow_ne_zero m X_ne_zero) ha0, natDegree_X_pow]
  have hdeg_rhs : (X ^ m * a).natDegree < m := heq ▸ hb
  omega

private lemma digitsLe_normTree2_pres :
    ∀ k m M n, k ≤ 9 → m ≤ 2 ^ k → M < base24 → DigitsLe m M n → DigitsLe m 2 (normTree2 k n)
  | 0, 0, _, _, _, _, _, hn => by rw [digitsLe_zero] at hn; subst hn; rfl
  | 0, 1, M, n, hk, _, hM, hn => (normTree2_spec hk hM hn).1
  | 0, _ + 2, _, _, _, hm, _, _ => by omega
  | j + 1, m, M, n, hk, hm, hM, hn => by
    by_cases hm_le : m ≤ 2 ^ j
    · have hlt : n < base24 ^ (2 ^ j) := lt_of_lt_of_le (digitsLe_lt hM hn)
        (Nat.pow_le_pow_right (by decide : 1 ≤ base24) hm_le)
      rw [normTree2, powB_eq (by omega), Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt,
        normTree2_zero, zero_mul, add_zero]
      exact digitsLe_normTree2_pres j m M n (by omega) hm_le hM hn
    · have hm_gt : 2 ^ j ≤ m := by omega
      obtain ⟨h1, h2⟩ := (digitsLe_add_split (a := 2 ^ j) (b := m - 2 ^ j)).mp
        (by rwa [Nat.add_sub_cancel' hm_gt])
      have ih1 := (normTree2_spec (by omega : j ≤ 9) hM h1).1
      have ih2 := digitsLe_normTree2_pres j (m - 2 ^ j) M _ (by omega)
        (by rw [pow_succ, mul_two] at hm; omega) hM h2
      have hlt := digitsLe_lt (by decide : 2 < base24) ih1
      rw [normTree2, powB_eq (by omega), ← Nat.add_sub_cancel' hm_gt, digitsLe_add_split,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
        Nat.add_mul_div_right _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hlt, zero_add]
      exact ⟨ih1, ih2⟩

/-- Length-preserving `normTree` specification: keeps digit count `m ≤ 2^k` and reduces digits to
`≤ 2`. -/
theorem normTree_pres {k m M n : ℕ} (hk : k ≤ 9) (hm : m ≤ 2 ^ k) (hM : M < base24)
    (hn : DigitsLe m M n) :
    DigitsLe m 2 (normTree k n) ∧ polyOfNat (normTree k n) = polyOfNat n := by
  rw [normTree_eq_normTree2 hk n]
  exact ⟨digitsLe_normTree2_pres k m M n hk hm hM hn,
    (normTree2_spec hk hM (digitsLe_weaken hm hn)).2⟩

/-- Injectivity of `polyOfNat` on normalized (`DigitsLe m 2`) packed polynomials. -/
theorem polyOfNat_inj :
    ∀ m a b : ℕ, DigitsLe m 2 a → DigitsLe m 2 b → polyOfNat a = polyOfNat b → a = b
  | 0, a, b, ha, hb, _ => by rw [digitsLe_zero] at ha hb; rw [ha, hb]
  | k + 1, a, b, ha, hb, hp => by
    rw [polyOfNat_eq a, polyOfNat_eq b] at hp
    have hc : ((a % base24 : ℕ) : ZMod 3) = ((b % base24 : ℕ) : ZMod 3) := by
      simpa using congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) hp
    have hm : a % base24 = b % base24 := by
      have ha3 : a % base24 < 3 := by have := ha.1; omega
      have hb3 : b % base24 < 3 := by have := hb.1; omega
      have hval := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt ha3, ZMod.val_natCast_of_lt hb3] at hval
    have hp_div : polyOfNat (a / base24) = polyOfNat (b / base24) := by
      rw [hm] at hp; exact mul_left_cancel₀ X_ne_zero (add_left_cancel hp)
    have hd := polyOfNat_inj k (a / base24) (b / base24) ha.2 hb.2 hp_div
    rw [← Nat.div_add_mod a base24, ← Nat.div_add_mod b base24, hm, hd]

/-- Concatenation `a + b * base24 ^ m` preserves digit bounds and decodes to
`polyOfNat a + X ^ m * polyOfNat b`. -/
theorem digitsLe_add_mul_pow {a b m r M : ℕ} (ha : DigitsLe m M a) (hb : DigitsLe r M b)
    (hM : M < base24) :
    DigitsLe (m + r) M (a + b * base24 ^ m) ∧
      polyOfNat (a + b * base24 ^ m) = polyOfNat a + X ^ m * polyOfNat b := by
  have hlt := digitsLe_lt hM ha
  refine ⟨digitsLe_add_split.mpr ⟨?_, ?_⟩, polyOfNat_add_mul_pow ha hM⟩
  · rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rwa [Nat.add_mul_div_right _ _ (pow_pos (by decide) m), Nat.div_eq_of_lt hlt, zero_add]

/-! ### 5. Translation `X ↦ X + 1`, Sign-Flip `X ↦ -X`, and Product Builders -/

/-- Unnormalized 3-way divide-and-conquer composition `f ↦ f(X + 1)` over `ZMod 3` on `3^k`
digits. -/
@[expose] def compAddOneRaw : ℕ → ℕ → ℕ
  | 0, n => n % 3
  | k + 1, n =>
    let s := powB3 k; let p0 := compAddOneRaw k (n % s)
    let r1 := n / s; let p1 := compAddOneRaw k (r1 % s); let p2 := compAddOneRaw k (r1 / s)
    p0 + (s + 1) * p1 + (s * s + 2 * s + 1) * p2

/-- Correctness of `compAddOneRaw`: satisfies `DigitsLe (3^k) (2 * 3^k)` and decodes to
`(polyOfNat n).comp (X + 1)`. -/
theorem compAddOneRaw_spec :
    ∀ k n : ℕ, k ≤ 5 → DigitsLe (3 ^ k) 2 n →
      DigitsLe (3 ^ k) (2 * 3 ^ k) (compAddOneRaw k n) ∧
        polyOfNat (compAddOneRaw k n) = (polyOfNat n).comp (X + 1)
  | 0, n, _, hn => by
    rw [pow_zero] at hn ⊢
    rcases (digitsLe_succ 0 2 n).mp hn with ⟨hn0, hn1⟩
    rw [digitsLe_zero] at hn1
    have hlt : n < 3 := by
      have : n = n % base24 := by
        conv_lhs => rw [← Nat.div_add_mod n base24]
        rw [hn1, mul_zero, zero_add]
      omega
    rw [compAddOneRaw, Nat.mod_eq_of_lt hlt, mul_one]
    exact ⟨hn, by rw [polyOfNat_eq n, hn1, polyOfNat_zero, mul_zero, add_zero, C_comp]⟩
  | k + 1, n, hk, hn => by
    have hpow_eq : 3 ^ (k + 1) = 3 ^ k + (3 ^ k + 3 ^ k) := by rw [pow_succ]; ring
    rw [hpow_eq, digitsLe_add_split, digitsLe_add_split] at hn
    obtain ⟨hn0, hn1, hn2⟩ := hn
    set s := powB3 k
    have hs : s = base24 ^ (3 ^ k) := powB3_eq (by omega)
    rw [← hs] at hn0 hn1 hn2
    obtain ⟨hp0_d, hp0_p⟩ := compAddOneRaw_spec k (n % s) (by omega) hn0
    obtain ⟨hp1_d, hp1_p⟩ := compAddOneRaw_spec k ((n / s) % s) (by omega) hn1
    obtain ⟨hp2_d, hp2_p⟩ := compAddOneRaw_spec k ((n / s) / s) (by omega) hn2
    set p0 := compAddOneRaw k (n % s); set p1 := compAddOneRaw k ((n / s) % s)
    set p2 := compAddOneRaw k ((n / s) / s)
    have hM3 : 2 * 3 ^ (k + 1) < base24 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hk)) (by decide)
    have h3M : 2 * 3 ^ k + 2 * 3 ^ k + 2 * 3 ^ k = 2 * 3 ^ (k + 1) := by rw [pow_succ]; ring
    obtain ⟨h01_d, h01_p⟩ := digitsLe_add (by omega) hp0_d hp1_d
    obtain ⟨ha0_d, ha0_p⟩ := digitsLe_add (by omega) h01_d hp2_d
    obtain ⟨h2p2_d, h2p2_p⟩ := digitsLe_mul_const (by omega : 2 * (2 * 3 ^ k) < base24) hp2_d
    obtain ⟨ha1_d, ha1_p⟩ := digitsLe_add (by omega) hp1_d h2p2_d
    obtain ⟨h01s_d, h01s_p⟩ := digitsLe_add_mul_pow
      (digitsLe_mono (by rw [← h3M]) ha0_d) (digitsLe_mono (by rw [← h3M]; omega) ha1_d) hM3
    obtain ⟨htot_d, htot_p⟩ := digitsLe_add_mul_pow h01s_d
      (digitsLe_mono (by rw [← h3M]; omega) hp2_d) hM3
    have hraw_eq : compAddOneRaw (k + 1) n =
        (p0 + p1 + p2) + (p1 + 2 * p2) * base24 ^ (3 ^ k) + p2 * base24 ^ (3 ^ k + 3 ^ k) := by
      change p0 + (s + 1) * p1 + (s * s + 2 * s + 1) * p2 = _
      rw [pow_add, ← hs]; ring
    have hpow_tot : 3 ^ k + 3 ^ k + 3 ^ k = 3 ^ (k + 1) := by rw [pow_succ]; ring
    refine ⟨by rw [hraw_eq]; exact hpow_tot ▸ htot_d, ?_⟩
    rw [hraw_eq, htot_p, h01s_p, ha0_p, h01_p, ha1_p, h2p2_p]
    have hn_poly : polyOfNat n = polyOfNat (n % s) + X ^ (3 ^ k) * polyOfNat ((n / s) % s) +
        X ^ (3 ^ k + 3 ^ k) * polyOfNat ((n / s) / s) := by
      have hp_lo := polyOfNat_add_mul_pow (b := (n / s) % s + ((n / s) / s) * s)
        (hs ▸ hn0) (by decide : 2 < base24)
      have hp_hi := polyOfNat_add_mul_pow (b := (n / s) / s) (hs ▸ hn1) (by decide : 2 < base24)
      rw [← hs] at hp_lo hp_hi
      have hn_s : n = n % s + ((n / s) % s + ((n / s) / s) * s) * s := by
        conv_lhs => rw [← Nat.mod_add_div n s, ← Nat.mod_add_div (n / s) s]
        ring
      rw [← hn_s] at hp_lo; rw [hp_lo, hp_hi, pow_add]; ring
    have hXpow : ((X + 1 : (ZMod 3)[X]) ^ (3 ^ k)) = X ^ (3 ^ k) + 1 := by
      rw [add_pow_char_pow, one_pow]
    have hXpow2 : ((X + 1 : (ZMod 3)[X]) ^ (3 ^ k + 3 ^ k)) =
        X ^ (3 ^ k + 3 ^ k) + 2 * X ^ (3 ^ k) + 1 := by rw [pow_add, hXpow]; ring
    have h2C : C ((2 : ℕ) : ZMod 3) = (2 : (ZMod 3)[X]) := by rw [← map_ofNat C 2]; rfl
    rw [hn_poly, add_comp, add_comp, mul_comp, mul_comp, X_pow_comp, X_pow_comp,
      hXpow, hXpow2, ← hp0_p, ← hp1_p, ← hp2_p, h2C, pow_add]; ring

private lemma negOddTree_zero : ∀ k, negOddTree k 0 = 0
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => by simp [negOddTree]

/-- Correctness of `negOddTree`: preserves `DigitsLe (2^k) 2` and decodes to
`(polyOfNat n).comp (-X)`. -/
theorem negOddTree_spec :
    ∀ k n : ℕ, 1 ≤ k → k ≤ 9 → DigitsLe (2 ^ k) 2 n →
      DigitsLe (2 ^ k) 2 (negOddTree k n) ∧
        polyOfNat (negOddTree k n) = (polyOfNat n).comp (-X)
  | 0, _, hk, _, _ => by omega
  | 1, n, _, _, hn => by
    rw [pow_one] at hn ⊢
    obtain ⟨hn0, hn1⟩ := (digitsLe_succ 1 2 n).mp hn
    obtain ⟨hn10, hn11⟩ := (digitsLe_succ 0 2 _).mp hn1
    rw [digitsLe_zero] at hn11
    have hdiv_lt : n / base24 < 3 := by
      have hq : n / base24 = n / base24 % base24 := by
        conv_lhs => rw [← Nat.div_add_mod (n / base24) base24]
        rw [hn11, mul_zero, zero_add]
      omega
    set a := (n % base24) % 3; set b := (3 - (n / base24) % 3) % 3
    have ha3 : a < 3 := Nat.mod_lt _ (by decide)
    have hb3 : b < 3 := Nat.mod_lt _ (by decide)
    rw [negOddTree, show powB 0 = base24 from rfl]
    change DigitsLe 2 2 (a + b * base24) ∧ polyOfNat (a + b * base24) = (polyOfNat n).comp (-X)
    obtain ⟨hab_d, hab_p⟩ := digitsLe_add_mul_pow
      (digitsLe_one_of_lt (by omega : a ≤ 2) (by decide))
      (digitsLe_one_of_lt (by omega : b ≤ 2) (by decide)) (by decide : 2 < base24)
    rw [pow_one] at hab_d hab_p
    refine ⟨hab_d, ?_⟩
    have ha_p : polyOfNat a = C ((n % base24 : ℕ) : ZMod 3) := by
      rw [polyOfNat_of_lt (lt_trans ha3 (by decide))]; exact congrArg C (ZMod.natCast_mod _ 3)
    have hb_p : polyOfNat b = -C ((n / base24 : ℕ) : ZMod 3) := by
      rw [polyOfNat_of_lt (lt_trans hb3 (by decide)), ← C_neg]
      congr 1; dsimp only [b]; rw [Nat.mod_eq_of_lt hdiv_lt]
      rcases (by exact (by omega : ∀ x < 3, x = 0 ∨ x = 1 ∨ x = 2) _ hdiv_lt) with h | h | h <;>
        · rw [h]; decide
    have hn_p : polyOfNat n =
        C ((n % base24 : ℕ) : ZMod 3) + X * C ((n / base24 : ℕ) : ZMod 3) := by
      rw [polyOfNat_eq n, polyOfNat_of_lt (lt_trans hdiv_lt (by decide))]
    rw [hab_p, ha_p, hb_p, hn_p, add_comp, mul_comp, C_comp, C_comp, X_comp]; ring
  | j + 2, n, _, hk, hn => by
    rw [digitsLe_split] at hn
    obtain ⟨hlo_d, hlo_p⟩ := negOddTree_spec (j + 1) (n % base24 ^ (2 ^ (j + 1)))
      (by omega) (by omega) hn.1
    obtain ⟨hhi_d, hhi_p⟩ := negOddTree_spec (j + 1) (n / base24 ^ (2 ^ (j + 1)))
      (by omega) (by omega) hn.2
    have hsh : powB (j + 1) = base24 ^ (2 ^ (j + 1)) := powB_eq (by omega)
    have hnz : ∀ x, (if (x == 0) = true then 0 else negOddTree (j + 1) x) =
        negOddTree (j + 1) x := fun x ↦ by by_cases hx : x = 0 <;> simp [hx, negOddTree_zero]
    have hnzm : ∀ x m, (if (x == 0) = true then 0 else negOddTree (j + 1) x * m) =
        negOddTree (j + 1) x * m := fun x m ↦ by by_cases hx : x = 0 <;> simp [hx, negOddTree_zero]
    have hstep : negOddTree (j + 2) n =
        negOddTree (j + 1) (n % base24 ^ (2 ^ (j + 1))) +
        negOddTree (j + 1) (n / base24 ^ (2 ^ (j + 1))) * base24 ^ (2 ^ (j + 1)) := by
      change (if (n % powB (j + 1) == 0) = true then 0
          else negOddTree (j + 1) (n % powB (j + 1))) +
        (if (n / powB (j + 1) == 0) = true then 0
          else negOddTree (j + 1) (n / powB (j + 1)) * powB (j + 1)) = _
      rw [hsh, hnz, hnzm]
    obtain ⟨htot_d, htot_p⟩ := digitsLe_add_mul_pow hlo_d hhi_d (by decide : 2 < base24)
    rw [← hstep, ← two_mul, ← pow_succ'] at htot_d
    refine ⟨htot_d, ?_⟩
    rw [hstep, htot_p, hlo_p, hhi_p]
    have hsub := polyOfNat_add_mul_pow (b := n / base24 ^ (2 ^ (j + 1))) hn.1
      (by decide : 2 < base24)
    rw [mul_comm (n / base24 ^ (2 ^ (j + 1))), Nat.mod_add_div] at hsub
    have heven : Even (2 ^ (j + 1)) := by rw [pow_succ']; exact even_two_mul _
    rw [hsub, add_comp, mul_comp, X_pow_comp, heven.neg_pow]

/-- Pack a list of `ZMod 3` coefficients into base-`base24`. -/
@[expose] def packB : List ℕ → ℕ
  | [] => 0
  | a :: l => a % 3 + base24 * packB l

/-- Correctness of `packB`: bridges `toNatPoly 3 l` to `polyOfNat (packB l)`. -/
theorem packB_spec :
    ∀ l : List ℕ, (∀ x ∈ l, x < 3) →
      DigitsLe l.length 2 (packB l) ∧ polyOfNat (packB l) = toNatPoly 3 l
  | [], _ => ⟨rfl, by simp [packB, polyOfNat_zero]⟩
  | a :: l, hl => by
    have ha3 : a < 3 := hl a (by simp)
    obtain ⟨hl_d, hl_p⟩ := packB_spec l (fun x hx ↦ hl x (by simp [hx]))
    have ha_d : DigitsLe 1 2 (a % 3) :=
      digitsLe_one_of_lt (by omega : a % 3 ≤ 2) (by decide)
    obtain ⟨hadd_d, hadd_p⟩ := digitsLe_add_mul_pow ha_d hl_d (by decide : 2 < base24)
    have hpack : packB (a :: l) = a % 3 + packB l * base24 ^ 1 := by simp [packB, mul_comm]
    rw [← hpack, show 1 + l.length = (a :: l).length from by simp; omega] at hadd_d
    refine ⟨hadd_d, ?_⟩
    rw [hpack, hadd_p, pow_one, hl_p, toNatPoly_cons,
      polyOfNat_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide)), Nat.mod_eq_of_lt ha3]

/-- Base-`base24` encoding of the Carlitz bracket polynomial `X ^ (3 ^ k) - X` over `ZMod 3`. -/
@[expose] def brkNat (k : ℕ) : ℕ := 2 * base24 + base24 ^ (3 ^ k)

/-- Correctness of `brkNat k` for `1 ≤ k`: decodes to `bracketPoly (ZMod 3) k`. -/
theorem brkNat_spec {k : ℕ} (hk : 1 ≤ k) :
    DigitsLe (3 ^ k + 1) 2 (brkNat k) ∧ polyOfNat (brkNat k) = bracketPoly (ZMod 3) k := by
  have hk2 : 2 ≤ 3 ^ k := le_trans (by decide : 2 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  have h1 := polyOfNat_pow_base 1
  have h1_p : polyOfNat base24 = X := by simpa only [pow_one] using h1.2
  obtain ⟨_, h2_p⟩ := digitsLe_mul_const (by decide : 2 * 2 < base24) h1.1
  rw [pow_one] at h2_p
  have h2_d2 : DigitsLe (3 ^ k) 2 (2 * base24) := by
    rw [show 2 * base24 = 0 + 2 * base24 ^ 1 from by ring]
    exact digitsLe_weaken hk2 (digitsLe_add_mul_pow (digitsLe_zero_val 1 2)
      (digitsLe_one_of_lt le_rfl (by decide)) (by decide : 2 < base24)).1
  obtain ⟨hb_d, hb_p⟩ := digitsLe_add_mul_pow h2_d2
    (digitsLe_one_of_lt (by decide : 1 ≤ 2) (by decide)) (by decide : 2 < base24)
  rw [one_mul] at hb_d; rw [one_mul, polyOfNat_one, mul_one] at hb_p
  refine ⟨hb_d, ?_⟩
  rw [brkNat, hb_p, h2_p, h1_p, bracketPoly_def, Nat.card_zmod,
    show C ((2 : ℕ) : ZMod 3) = (-1 : (ZMod 3)[X]) from by
      rw [← C_1, ← C_neg]; exact congrArg C (by decide)]
  ring

/-- Normalized multiplication of length-tracked packed polynomials (up to `512` digits). -/
@[expose] def mulN (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, normTree 9 (a.2 * b.2))

/-- First projection of `mulN`. -/
@[simp] theorem mulN_fst (a b : ℕ × ℕ) : (mulN a b).1 = a.1 + b.1 := rfl

/-- Normalized addition of length-tracked packed polynomials (up to `512` digits). -/
@[expose] def addN (a b : ℕ × ℕ) : ℕ × ℕ := (max a.1 b.1, normTree 9 (a.2 + b.2))

/-- First projection of `addN`. -/
@[simp] theorem addN_fst (a b : ℕ × ℕ) : (addN a b).1 = max a.1 b.1 := rfl

/-- Correctness of `mulN` for total digit count `≤ 512`. -/
theorem mulN_spec {a b : ℕ × ℕ} (ha : DigitsLe a.1 2 a.2) (hb : DigitsLe b.1 2 b.2)
    (hs : a.1 + b.1 ≤ 512) :
    DigitsLe (mulN a b).1 2 (mulN a b).2 ∧
      polyOfNat (mulN a b).2 = polyOfNat a.2 * polyOfNat b.2 := by
  have hm : a.1 * 2 * 2 < base24 := lt_of_le_of_lt (by nlinarith : a.1 * 2 * 2 ≤ 512 * 2 * 2)
    (by decide)
  obtain ⟨hd, hp⟩ := digitsLe_mul hm ha hb
  have hn := normTree_pres (k := 9) (by decide) (by simpa [mulN] using hs) hm hd
  exact ⟨hn.1, hn.2.trans hp⟩

/-- Correctness of `addN` for maximum digit count `≤ 512`. -/
theorem addN_spec {a b : ℕ × ℕ} (ha : DigitsLe a.1 2 a.2) (hb : DigitsLe b.1 2 b.2)
    (hs : max a.1 b.1 ≤ 512) :
    DigitsLe (addN a b).1 2 (addN a b).2 ∧
      polyOfNat (addN a b).2 = polyOfNat a.2 + polyOfNat b.2 := by
  obtain ⟨hd, hp⟩ := digitsLe_add (by decide : 2 + 2 < base24)
    (digitsLe_weaken (le_max_left _ _) ha) (digitsLe_weaken (le_max_right _ _) hb)
  have hn := normTree_pres (k := 9) (by decide) (by simpa [addN] using hs) (by decide) hd
  exact ⟨hn.1, hn.2.trans hp⟩

/-- Normalized product of a list of length-tracked packed polynomials. -/
@[expose] def prodN (l : List (ℕ × ℕ)) : ℕ × ℕ := l.foldr mulN (1, 1)

/-- Correctness of `prodN` for total digit count `+ 1 ≤ 512`. -/
theorem prodN_spec :
    ∀ l : List (ℕ × ℕ), (∀ x ∈ l, DigitsLe x.1 2 x.2) → (l.map Prod.fst).sum + 1 ≤ 512 →
      DigitsLe (prodN l).1 2 (prodN l).2 ∧ (prodN l).1 = (l.map Prod.fst).sum + 1 ∧
        polyOfNat (prodN l).2 = (l.map (fun x ↦ polyOfNat x.2)).prod
  | [], _, _ => ⟨digitsLe_one_of_lt (by decide) (by decide), rfl, by simp [prodN, polyOfNat_one]⟩
  | x :: l, hx, hsum => by
    have ih := prodN_spec l (fun z hz ↦ hx z (by simp [hz])) (by simp at hsum ⊢; omega)
    have hsum' : x.1 + (prodN l).1 ≤ 512 := by
      rw [ih.2.1]; simp only [List.map_cons, List.sum_cons] at hsum; omega
    have hm := mulN_spec (hx x (by simp)) ih.1 hsum'
    refine ⟨hm.1, ?_, ?_⟩
    · change x.1 + (prodN l).1 = _
      rw [ih.2.1]; simp only [List.map_cons, List.sum_cons]; omega
    · change polyOfNat (mulN x (prodN l)).2 = _
      rw [hm.2, ih.2.2, List.map_cons, List.prod_cons]

end Papers.arxiv_2211_01076

end
