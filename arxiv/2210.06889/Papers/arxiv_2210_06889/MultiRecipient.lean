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
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Multi-Recipient Encryption Protocol and Coalition Digital Signatures

Formalization of Section 3 (, lines 222–322) of Vitaly Roman'kov,
*Multi-recipient and threshold encryption based on hidden multipliers* (`arXiv:2210.06889v1`),
under standard Lean axioms.

## Main declarations

- **Base hidden-multiplier scheme and RSA comparison**:
  - `baseEncrypt`, `baseDecrypt`, `pow_mul_invMod_eq_self`, `baseDecrypt_baseEncrypt`,
    `baseDecrypt_baseEncrypt_of_pow_eq_one`, `baseDecrypt_baseEncrypt_units`,
    `exists_baseDecrypt_key`.
  - `rsa_ciphertext_orderOf`, `rsa_ciphertext_orderOf_of_coprime_card`, `rsa_one_time_decrypt`,
    `rsa_one_time_decrypt_exists`.
- **Version 1 multi-recipient protocol**:
  - `coalitionKeyProd`, `sequentialPow`, `sequentialPow_eq_pow_prod`, `encryptV1`.
  - `decryptV1_sub_one_eq`, `decryptV1_add_one_eq`.
  - `decryptV1_ne_of_missing_member`, `decryptV1_nonmonotone_sub_one`,
    `decryptV1_nonmonotone_of_two_le`, `decryptV1_nonmonotone_add_one`,
    `decryptV1_nonmonotone_add_one_of_two_le`.
- **Version 2 multi-recipient protocol**:
  - `encryptV2`, `decryptV2_step_one`, `decryptV2_step_one_orderOf`.
  - `decryptV2_eq`, `decryptV2_of_subset`, `decryptV2_ne_of_missing_member`.
- **Coalition digital signature**:
  - `coalitionSign`, `coalitionVerifyPow`.
  - `coalitionVerify_v2_eq`, `coalitionVerify_v2_subcoalition`,
    `coalitionVerify_v2_superset_verifier`.
  - `coalitionVerify_v1_eq`, `coalitionVerify_v1_full_sub_one`,
    `coalitionVerify_v1_full_add_one`, `coalitionVerify_v1_proper_counterexample`.

## Source correspondence

- Lines 225–236: Base two-party hidden-multiplier scheme over a commutative multiplicative group
  `K` with subgroups `F` and `H` of coprime exponents `k = exp(F)` and `l = exp(H)`.
- Lines 239–248: Element-order invariance `orderOf (m ^ e) = orderOf m` and one-time decryption
  key `e * d_m ≡ 1 [MOD orderOf m]` in RSA, plus the remark generalizing `K` to the unit group
  `Rˣ` of an arbitrary commutative ring `R`.
- Lines 255–280: Multi-recipient protocol Version 1 (`d = t - 1` or `d = t + 1`), sequential
  exponentiation by coalition keys `t_j`, missing-member failure, and non-monotonicity under
  outside interference.
- Lines 284–310: Multi-recipient protocol Version 2 (`t_i ≡ 1 [MOD d]`), first-step factor
  elimination with order preservation of remaining factors, full decryption, superset
  monotonicity, and missing-member failure.
- Lines 312–322: Coalition digital signature and verification, including sub-coalition
  verifiability under Version 2 and the Version 1 verification identity.

## Formalization Notes

- In the coalition digital signature paragraph (line 319), the paper states that raising
  `f_sign` to the coalition product `t = ∏_{j ∈ Q} t_j` recovers `f` in both Version 1 and
  Version 2. In Version 1, `coalitionVerify_v1_eq` yields `f ^ (∏_{j ∈ Q} t_j)`, which equals `f`
  for the full coalition `Q = univ` when `d = (∏ i, t_i) - 1` (`coalitionVerify_v1_full_sub_one`),
  but fails for proper coalitions `Q ⊂ univ` as shown by `coalitionVerify_v1_proper_counterexample`
  on `(ZMod 31)ˣ`.
-/

public section

namespace Papers.arxiv_2210_06889

/-! ### Base Two-Party Hidden-Multiplier Encryption and RSA Order Lemmas -/

/-- Hidden-multiplier ciphertext `c = h * f` formed by multiplying a plaintext `f` by a hidden
multiplier `h` in a commutative group `K`. -/
@[expose]
def baseEncrypt {K : Type*} [CommGroup K] (h f : K) : K := h * f

/-- Simplification lemma unfolding `baseEncrypt`. -/
@[simp]
theorem baseEncrypt_def {K : Type*} [CommGroup K] (h f : K) :
    baseEncrypt h f = h * f := rfl

/-- Hidden-multiplier decryption `c ^ (l * l')` using the exponent `l` of the hidden-multiplier
subgroup and its modular inverse `l'` modulo the message-space exponent. -/
@[expose]
def baseDecrypt {K : Type*} [CommGroup K] (l l' : ℕ) (c : K) : K := c ^ (l * l')

/-- Simplification lemma unfolding `baseDecrypt`. -/
@[simp]
theorem baseDecrypt_def {K : Type*} [CommGroup K] (l l' : ℕ) (c : K) :
    baseDecrypt l l' c = c ^ (l * l') := rfl

/-- If `f ^ k = 1` in a monoid and `l * l' ≡ 1 [MOD k]`, then `f ^ (l * l') = f`. -/
theorem pow_mul_invMod_eq_self {K : Type*} [Monoid K] {f : K} {k l l' : ℕ}
    (hf : f ^ k = 1) (hinv : l * l' ≡ 1 [MOD k]) :
    f ^ (l * l') = f := by
  calc
    f ^ (l * l') = f ^ (k * ((l * l') / k) + (l * l') % k) := by rw [Nat.div_add_mod]
    _ = (f ^ k) ^ ((l * l') / k) * f ^ ((l * l') % k) := by rw [pow_add, pow_mul]
    _ = f ^ (1 % k) := by rw [hf, one_pow, one_mul, hinv]
    _ = (f ^ k) ^ (1 / k) * f ^ (1 % k) := by rw [hf, one_pow, one_mul]
    _ = f ^ (k * (1 / k) + 1 % k) := by rw [← pow_mul, ← pow_add]
    _ = f ^ 1 := by rw [Nat.div_add_mod]
    _ = f := pow_one f

/-- Correctness of base hidden-multiplier decryption from explicit annihilating exponents
`h ^ l = 1` and `f ^ k = 1` with `l * l' ≡ 1 [MOD k]`. -/
theorem baseDecrypt_baseEncrypt_of_pow_eq_one {K : Type*} [CommGroup K] {h f : K} {k l l' : ℕ}
    (hh : h ^ l = 1) (hf : f ^ k = 1) (hinv : l * l' ≡ 1 [MOD k]) :
    baseDecrypt l l' (baseEncrypt h f) = f := by
  simp only [baseDecrypt_def, baseEncrypt_def, mul_pow]
  rw [pow_mul h l l', hh, one_pow, one_mul]
  exact pow_mul_invMod_eq_self hf hinv

/-- Correctness of base hidden-multiplier decryption for subgroups `F` and `H` of `K` when
`(Monoid.exponent H) * l' ≡ 1 [MOD Monoid.exponent F]`. -/
theorem baseDecrypt_baseEncrypt {K : Type*} [CommGroup K] (F H : Subgroup K) {f h : K}
    (hf : f ∈ F) (hh : h ∈ H) {l' : ℕ}
    (hinv : Monoid.exponent H * l' ≡ 1 [MOD Monoid.exponent F]) :
    baseDecrypt (Monoid.exponent H) l' (baseEncrypt h f) = f := by
  have hf_pow : f ^ Monoid.exponent F = 1 := by
    have h1 := Monoid.pow_exponent_eq_one (⟨f, hf⟩ : F)
    exact congrArg Subtype.val h1
  have hh_pow : h ^ Monoid.exponent H = 1 := by
    have h1 := Monoid.pow_exponent_eq_one (⟨h, hh⟩ : H)
    exact congrArg Subtype.val h1
  exact baseDecrypt_baseEncrypt_of_pow_eq_one hh_pow hf_pow hinv

/-- Instantiation of base hidden-multiplier encryption and decryption on the unit group `Rˣ` of
a commutative ring `R`. -/
theorem baseDecrypt_baseEncrypt_units {R : Type*} [CommRing R] (F H : Subgroup Rˣ) {f h : Rˣ}
    (hf : f ∈ F) (hh : h ∈ H) {l' : ℕ}
    (hinv : Monoid.exponent H * l' ≡ 1 [MOD Monoid.exponent F]) :
    baseDecrypt (Monoid.exponent H) l' (baseEncrypt h f) = f :=
  baseDecrypt_baseEncrypt F H hf hh hinv

private theorem exists_mul_modEq_one_of_coprime {a m : ℕ} (hcop : Nat.Coprime a m) :
    ∃ x : ℕ, a * x ≡ 1 [MOD m] := by
  match m with
  | 0 =>
    have ha : a = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨1, by simp [ha, Nat.ModEq]⟩
  | 1 => exact ⟨0, Nat.modEq_one⟩
  | m + 2 =>
    rcases Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega) with ⟨x, _, hx⟩
    exact ⟨x, by rw [Nat.ModEq, hx, Nat.mod_eq_of_lt (by omega)]⟩

/-- Existence of a private decryption key `l'` for the base hidden-multiplier scheme whenever the
message subgroup `F` and hidden-multiplier subgroup `H` have coprime exponents. -/
theorem exists_baseDecrypt_key {K : Type*} [CommGroup K] (F H : Subgroup K)
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H)) :
    ∃ l' : ℕ, Monoid.exponent H * l' ≡ 1 [MOD Monoid.exponent F] ∧
      ∀ f ∈ F, ∀ h ∈ H, baseDecrypt (Monoid.exponent H) l' (baseEncrypt h f) = f := by
  rcases exists_mul_modEq_one_of_coprime hcop.symm with ⟨l', hl'⟩
  exact ⟨l', hl', fun f hf h hh ↦ baseDecrypt_baseEncrypt F H hf hh hl'⟩

/-- In any group, raising a message `m` to an exponent `e` coprime to `orderOf m` preserves the
multiplicative order of the ciphertext `m ^ e`. -/
theorem rsa_ciphertext_orderOf {K : Type*} [Group K] (m : K) {e : ℕ}
    (he : Nat.Coprime e (orderOf m)) :
    orderOf (m ^ e) = orderOf m :=
  he.symm.orderOf_pow

/-- An attacker who recovers `orderOf m` and solves `e * d_m ≡ 1 [MOD orderOf m]` decrypts the
RSA ciphertext `m ^ e` via `(m ^ e) ^ d_m = m`. -/
theorem rsa_one_time_decrypt {K : Type*} [Group K] (m : K) {e d_m : ℕ}
    (hinv : e * d_m ≡ 1 [MOD orderOf m]) :
    (m ^ e) ^ d_m = m := by
  rw [← pow_mul]
  exact pow_mul_invMod_eq_self (pow_orderOf_eq_one m) hinv

/-- In a finite group `K`, raising a message `m` to an RSA encryption exponent `e` coprime to
`Nat.card K` preserves the multiplicative order `orderOf (m ^ e) = orderOf m`. -/
theorem rsa_ciphertext_orderOf_of_coprime_card {K : Type*} [Group K] [Finite K] (m : K) {e : ℕ}
    (he : Nat.Coprime e (Nat.card K)) :
    orderOf (m ^ e) = orderOf m := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at he
  exact rsa_ciphertext_orderOf m (he.coprime_dvd_right orderOf_dvd_card)

/-- Whenever an RSA encryption exponent `e` is coprime to `orderOf m`, there exists a one-time
decryption key `d_m` satisfying `e * d_m ≡ 1 [MOD orderOf m]` and `(m ^ e) ^ d_m = m`. -/
theorem rsa_one_time_decrypt_exists {K : Type*} [Group K] (m : K) {e : ℕ}
    (he : Nat.Coprime e (orderOf m)) :
    ∃ d_m : ℕ, e * d_m ≡ 1 [MOD orderOf m] ∧ (m ^ e) ^ d_m = m := by
  rcases exists_mul_modEq_one_of_coprime he with ⟨d_m, hd_m⟩
  exact ⟨d_m, hd_m, rsa_one_time_decrypt m hd_m⟩

/-! ### Multi-Recipient Encryption Protocol: Version 1 -/

/-- The combined key `∏ j ∈ Q, t j` of a coalition `Q`. -/
@[expose]
def coalitionKeyProd {ι : Type*} (t : ι → ℕ) (Q : Finset ι) : ℕ :=
  ∏ j ∈ Q, t j

/-- Simplification lemma unfolding `coalitionKeyProd`. -/
@[simp]
theorem coalitionKeyProd_def {ι : Type*} (t : ι → ℕ) (Q : Finset ι) :
    coalitionKeyProd t Q = ∏ j ∈ Q, t j := rfl

/-- Sequential exponentiation of a group element `c` by a list of participant keys `es`. -/
@[expose]
def sequentialPow {K : Type*} [Monoid K] (c : K) : List ℕ → K
  | [] => c
  | e :: es => sequentialPow (c ^ e) es

/-- Simplification lemma for `sequentialPow` on the empty list. -/
@[simp]
theorem sequentialPow_nil {K : Type*} [Monoid K] (c : K) :
    sequentialPow c [] = c := rfl

/-- Simplification lemma for `sequentialPow` on a non-empty list. -/
@[simp]
theorem sequentialPow_cons {K : Type*} [Monoid K] (c : K) (e : ℕ) (es : List ℕ) :
    sequentialPow c (e :: es) = sequentialPow (c ^ e) es := rfl

/-- Sequential exponentiation by a list of keys `es` equals raising `c` to the product
`es.prod`. -/
theorem sequentialPow_eq_pow_prod {K : Type*} [Monoid K] (c : K) (es : List ℕ) :
    sequentialPow c es = c ^ es.prod := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih =>
    simp [ih, pow_mul, List.prod_cons]

/-- Sequential exponentiation by any duplicate-free list `L` of coalition members equals raising
`c` to `coalitionKeyProd t L.toFinset`, independently of the order in which members act. -/
theorem sequentialPow_map_eq_pow_coalitionKeyProd {K ι : Type*} [Monoid K] [DecidableEq ι]
    (c : K) (t : ι → ℕ) (L : List ι) (hL : L.Nodup) :
    sequentialPow c (L.map t) = c ^ coalitionKeyProd t L.toFinset := by
  rw [sequentialPow_eq_pow_prod, coalitionKeyProd_def, List.prod_toFinset _ hL]

/-- Version 1 multi-recipient ciphertext for an authorized coalition `S`, hidden multipliers
`v : Fin s → K`, and message `f : K`: `c = (∏ i ∈ S, v i) * f ^ ((∏ i, t i) / ∏ i ∈ S, t i)`. -/
@[expose]
def encryptV1 {K : Type*} [CommGroup K] {s : ℕ} (t : Fin s → ℕ) (S : Finset (Fin s))
    (v : Fin s → K) (f : K) : K :=
  (∏ i ∈ S, v i) * f ^ ((∏ i : Fin s, t i) / ∏ i ∈ S, t i)

/-- Simplification lemma unfolding `encryptV1`. -/
@[simp]
theorem encryptV1_def {K : Type*} [CommGroup K] {s : ℕ} (t : Fin s → ℕ) (S : Finset (Fin s))
    (v : Fin s → K) (f : K) :
    encryptV1 t S v f = (∏ i ∈ S, v i) * f ^ ((∏ i : Fin s, t i) / ∏ i ∈ S, t i) := rfl

private theorem finset_prod_pow {M ι : Type*} [CommMonoid M] (S : Finset ι) (f : ι → M) (n : ℕ) :
    (∏ i ∈ S, f i) ^ n = ∏ i ∈ S, f i ^ n := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [mul_pow, ih]

private theorem pow_coalitionKeyProd_eq_one_of_subset {K : Type*} [CommGroup K] {ι : Type*}
    {t : ι → ℕ} {v : ι → K} {S Q : Finset ι} (hSQ : S ⊆ Q) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1) :
    ∏ i ∈ S, (v i) ^ coalitionKeyProd t Q = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  have hdvd : t i ∣ coalitionKeyProd t Q := Finset.dvd_prod_of_mem t (hSQ hi)
  rcases hdvd with ⟨m, hm⟩
  rw [hm, pow_mul, hv i hi, one_pow]

/-- Raising a Version 1 ciphertext for `S` to the coalition key product of any superset `Q ⊇ S`
eliminates the hidden multipliers and leaves `f ^ ((∏ i, t i) * coalitionKeyProd t (Q \ S))`. -/
theorem pow_encryptV1_of_subset {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} (hSQ : S ⊆ Q)
    (hv : ∀ i ∈ S, (v i) ^ (t i) = 1) :
    (encryptV1 t S v f) ^ coalitionKeyProd t Q =
      f ^ ((∏ i : Fin s, t i) * coalitionKeyProd t (Q \ S)) := by
  simp only [encryptV1_def, mul_pow, finset_prod_pow]
  rw [pow_coalitionKeyProd_eq_one_of_subset hSQ hv, one_mul, ← pow_mul]
  congr 1
  have hdvd : (∏ i ∈ S, t i) ∣ ∏ i : Fin s, t i :=
    Finset.prod_dvd_prod_of_subset S Finset.univ t (Finset.subset_univ S)
  have hsplit : (∏ i ∈ S, t i) * coalitionKeyProd t (Q \ S) = coalitionKeyProd t Q := by
    rw [coalitionKeyProd_def, mul_comm]
    exact Finset.prod_sdiff hSQ
  calc
    ((∏ i : Fin s, t i) / ∏ i ∈ S, t i) * coalitionKeyProd t Q
      = ((∏ i : Fin s, t i) / ∏ i ∈ S, t i) *
          ((∏ i ∈ S, t i) * coalitionKeyProd t (Q \ S)) := by rw [hsplit]
    _ = (((∏ i : Fin s, t i) / ∏ i ∈ S, t i) * ∏ i ∈ S, t i) *
          coalitionKeyProd t (Q \ S) := by rw [mul_assoc]
    _ = (∏ i : Fin s, t i) * coalitionKeyProd t (Q \ S) := by
          rw [Nat.div_mul_cancel hdvd]

/-- Decryption correctness for Version 1 when `d = (∏ i, t i) - 1`: raising `encryptV1 t S v f`
to `coalitionKeyProd t S` recovers `f`. -/
theorem decryptV1_sub_one_eq {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hv : ∀ i ∈ S, (v i) ^ (t i) = 1) (hfd : f ^ d = 1)
    (hd : d = (∏ i : Fin s, t i) - 1) (ht : 1 ≤ ∏ i : Fin s, t i) :
    (encryptV1 t S v f) ^ coalitionKeyProd t S = f := by
  rw [pow_encryptV1_of_subset (Finset.Subset.refl S) hv]
  have hprod : ∏ i : Fin s, t i = d + 1 := by omega
  simp [hprod, pow_succ, hfd]

/-- Decryption correctness for Version 1 when `d = (∏ i, t i) + 1`: raising `encryptV1 t S v f`
to `coalitionKeyProd t S` yields `f⁻¹`, whose inverse is `f`. -/
theorem decryptV1_add_one_eq {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hv : ∀ i ∈ S, (v i) ^ (t i) = 1) (hfd : f ^ d = 1)
    (hd : d = (∏ i : Fin s, t i) + 1) :
    (encryptV1 t S v f) ^ coalitionKeyProd t S = f⁻¹ ∧
      ((encryptV1 t S v f) ^ coalitionKeyProd t S)⁻¹ = f := by
  rw [pow_encryptV1_of_subset (Finset.Subset.refl S) hv]
  simp only [Finset.sdiff_self, coalitionKeyProd_def, Finset.prod_empty, mul_one]
  have hmul : f ^ (∏ i : Fin s, t i) * f = 1 := by
    rw [← pow_succ, ← hd, hfd]
  have hinv : f ^ (∏ i : Fin s, t i) = f⁻¹ := mul_eq_one_iff_eq_inv.mp hmul
  exact ⟨hinv, by rw [hinv, inv_inv]⟩

private theorem coprime_coalitionKeyProd_of_notMem {ι : Type*} {t : ι → ℕ} {i₀ : ι}
    {Q : Finset ι} (hi₀ : i₀ ∉ Q) (hcop : Pairwise (Function.onFun Nat.Coprime t)) :
    Nat.Coprime (t i₀) (coalitionKeyProd t Q) := by
  simp only [coalitionKeyProd_def]
  refine Finset.prod_induction t (fun x => Nat.Coprime (t i₀) x)
    (fun a b ha hb => ha.mul_right hb) (Nat.coprime_one_right _) ?_
  intro j hj
  have hne : i₀ ≠ j := fun h => hi₀ (h ▸ hj)
  exact hcop hne

private theorem eq_one_of_pow_mul_coprime_eq_one {K : Type*} [Group K] {x : K} {a b : ℕ}
    (hxa : x ^ a = 1) (hxb : x ^ b = 1) (hcop : Nat.Coprime a b) :
    x = 1 := by
  have hdvd_a : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one hxa
  have hdvd_b : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hxb
  have hdvd_one : orderOf x ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_a hdvd_b
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd_one)

/-- Missing-member security for Version 1: if `i₀ ∈ S \ Q` has nontrivial multiplier `v i₀ ≠ 1`,
raising `encryptV1 t S v f` to `coalitionKeyProd t Q` yields neither `f` nor `f⁻¹`. -/
theorem decryptV1_ne_of_missing_member {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ} {i₀ : Fin s}
    (hi₀ : i₀ ∈ S \ Q) (hv₀ : v i₀ ≠ 1) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1)
    (hfd : f ^ d = 1) (hcop_d : Nat.Coprime (t i₀) d)
    (hcop_t : Pairwise (Function.onFun Nat.Coprime t)) :
    (encryptV1 t S v f) ^ coalitionKeyProd t Q ≠ f ∧
      (encryptV1 t S v f) ^ coalitionKeyProd t Q ≠ f⁻¹ := by
  rcases Finset.mem_sdiff.mp hi₀ with ⟨hi₀S, hi₀Q⟩
  let E : ℕ := d * ∏ i ∈ S.erase i₀, t i
  have hpow_E : ((encryptV1 t S v f) ^ coalitionKeyProd t Q) ^ E =
      (v i₀) ^ (coalitionKeyProd t Q * E) := by
    rw [← pow_mul]
    simp only [encryptV1_def]
    rw [← Finset.mul_prod_erase S v hi₀S, mul_assoc, mul_pow, mul_pow, finset_prod_pow]
    have hother : ∏ i ∈ S.erase i₀, (v i) ^ (coalitionKeyProd t Q * E) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hdvd : t i ∣ coalitionKeyProd t Q * E :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem t hi) d) _
      rcases hdvd with ⟨m, hm⟩
      rw [hm, pow_mul, hv i (Finset.mem_of_mem_erase hi), one_pow]
    have hfE : (f ^ ((∏ i : Fin s, t i) / ∏ i ∈ S, t i)) ^ (coalitionKeyProd t Q * E) = 1 := by
      have hdvd : d ∣ ((∏ i : Fin s, t i) / ∏ i ∈ S, t i) * (coalitionKeyProd t Q * E) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right d _) _) _
      rw [← pow_mul]
      rcases hdvd with ⟨m, hm⟩
      rw [hm, pow_mul, hfd, one_pow]
    rw [hother, hfE, mul_one, mul_one]
  have hf_pow_E : f ^ E = 1 := by
    rcases dvd_mul_right d (∏ i ∈ S.erase i₀, t i) with ⟨m, hm⟩
    rw [show E = d * m from hm, pow_mul, hfd, one_pow]
  have hcop_E : Nat.Coprime (t i₀) (coalitionKeyProd t Q * E) := by
    refine Nat.Coprime.mul_right (coprime_coalitionKeyProd_of_notMem hi₀Q hcop_t) ?_
    refine Nat.Coprime.mul_right hcop_d ?_
    exact coprime_coalitionKeyProd_of_notMem (Finset.notMem_erase i₀ S) hcop_t
  have hv_ne : (v i₀) ^ (coalitionKeyProd t Q * E) ≠ 1 := by
    intro h1
    exact hv₀ (eq_one_of_pow_mul_coprime_eq_one (hv i₀ hi₀S) h1 hcop_E)
  refine ⟨fun heq => hv_ne ?_, fun heq => hv_ne ?_⟩
  · rw [← hpow_E, heq, hf_pow_E]
  · rw [← hpow_E, heq, inv_pow, hf_pow_E, inv_one]

/-- Non-monotonicity of Version 1 when `d = (∏ i, t i) - 1`: if a strict superset `Q ⊃ S`
participates in decryption and `1 < coalitionKeyProd t (Q \ S) < d`, the recovered group element
differs from `f`. -/
theorem decryptV1_nonmonotone_sub_one {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hSQ : S ⊂ Q) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1)
    (hd : d = (∏ i : Fin s, t i) - 1) (ht : 1 ≤ ∏ i : Fin s, t i)
    (hord : orderOf f = d)
    (hbounds : 1 < coalitionKeyProd t (Q \ S) ∧ coalitionKeyProd t (Q \ S) < d) :
    (encryptV1 t S v f) ^ coalitionKeyProd t Q ≠ f := by
  rw [pow_encryptV1_of_subset hSQ.subset hv]
  have hprod : ∏ i : Fin s, t i = d + 1 := by omega
  have hfd : f ^ d = 1 := hord ▸ pow_orderOf_eq_one f
  set m : ℕ := coalitionKeyProd t (Q \ S)
  have hfm : f ^ ((∏ i : Fin s, t i) * m) = f ^ m := by
    calc
      f ^ ((∏ i : Fin s, t i) * m) = f ^ (d * m + m) := by rw [hprod, add_mul, one_mul]
      _ = (f ^ d) ^ m * f ^ m := by rw [pow_add, pow_mul]
      _ = f ^ m := by rw [hfd, one_pow, one_mul]
  rw [hfm]
  intro heq
  have hm1 : 1 ≤ m := Nat.le_of_lt hbounds.1
  have hpow1 : f ^ (m - 1) = 1 := by
    apply mul_right_cancel (b := f)
    rw [← pow_succ, Nat.sub_add_cancel hm1, heq, one_mul]
  have hdvd : d ∣ m - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
  have hpos : 0 < m - 1 := by omega
  have hle : d ≤ m - 1 := Nat.le_of_dvd hpos hdvd
  omega

/-- Non-monotonicity corollary for Version 1 whenever `S` is non-empty, `S ⊂ Q`, and every
system key satisfies `t i ≥ 2`. -/
theorem decryptV1_nonmonotone_of_two_le {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hS : S.Nonempty) (hSQ : S ⊂ Q) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1)
    (hd : d = (∏ i : Fin s, t i) - 1) (hord : orderOf f = d)
    (ht2 : ∀ i : Fin s, 2 ≤ t i) :
    (encryptV1 t S v f) ^ coalitionKeyProd t Q ≠ f := by
  have hS_ge2 : 2 ≤ ∏ i ∈ S, t i := by
    rcases hS with ⟨i₀, hi₀⟩
    have h1 : ∀ i ∈ S, 1 ≤ t i := fun i _ => by have := ht2 i; omega
    calc
      2 ≤ t i₀ := ht2 i₀
      _ ≤ ∏ i ∈ S, t i := Finset.single_le_prod h1 hi₀
  have hDiff_ne : (Q \ S).Nonempty := Finset.sdiff_nonempty.mpr hSQ.not_subset
  have hDiff_ge2 : 2 ≤ coalitionKeyProd t (Q \ S) := by
    rcases hDiff_ne with ⟨j₀, hj₀⟩
    have h1 : ∀ i ∈ Q \ S, 1 ≤ t i := fun i _ => by have := ht2 i; omega
    calc
      2 ≤ t j₀ := ht2 j₀
      _ ≤ ∏ i ∈ Q \ S, t i := Finset.single_le_prod h1 hj₀
  have hQ_le : coalitionKeyProd t Q ≤ ∏ i : Fin s, t i := by
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ Q) ?_
    intro i _ _
    have := ht2 i
    omega
  have hsplit : (∏ i ∈ S, t i) * coalitionKeyProd t (Q \ S) = coalitionKeyProd t Q := by
    rw [coalitionKeyProd_def, mul_comm]
    exact Finset.prod_sdiff hSQ.subset
  have ht_ge : 2 * coalitionKeyProd t (Q \ S) ≤ ∏ i : Fin s, t i := by
    calc
      2 * coalitionKeyProd t (Q \ S) ≤ (∏ i ∈ S, t i) * coalitionKeyProd t (Q \ S) :=
        Nat.mul_le_mul_right _ hS_ge2
      _ = coalitionKeyProd t Q := hsplit
      _ ≤ ∏ i : Fin s, t i := hQ_le
  refine decryptV1_nonmonotone_sub_one hSQ hv hd (by omega) hord ⟨by omega, by omega⟩

/-- Non-monotonicity of Version 1 when `d = (∏ i, t i) + 1`: if a strict superset `Q ⊃ S`
participates in decryption and `1 < coalitionKeyProd t (Q \ S) < d`, taking the inverse of the
resulting group element differs from `f`. -/
theorem decryptV1_nonmonotone_add_one {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hSQ : S ⊂ Q) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1)
    (hd : d = (∏ i : Fin s, t i) + 1)
    (hord : orderOf f = d)
    (hbounds : 1 < coalitionKeyProd t (Q \ S) ∧ coalitionKeyProd t (Q \ S) < d) :
    ((encryptV1 t S v f) ^ coalitionKeyProd t Q)⁻¹ ≠ f := by
  rw [pow_encryptV1_of_subset hSQ.subset hv]
  have hfd : f ^ d = 1 := hord ▸ pow_orderOf_eq_one f
  have hfinv : f ^ (∏ i : Fin s, t i) = f⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_succ, ← hd, hfd]
  set m : ℕ := coalitionKeyProd t (Q \ S)
  have hfm : (f ^ ((∏ i : Fin s, t i) * m))⁻¹ = f ^ m := by
    rw [pow_mul, hfinv, inv_pow, inv_inv]
  rw [hfm]
  intro heq
  have hm1 : 1 ≤ m := Nat.le_of_lt hbounds.1
  have hpow1 : f ^ (m - 1) = 1 := by
    apply mul_right_cancel (b := f)
    rw [← pow_succ, Nat.sub_add_cancel hm1, heq, one_mul]
  have hdvd : d ∣ m - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
  have hpos : 0 < m - 1 := by omega
  have hle : d ≤ m - 1 := Nat.le_of_dvd hpos hdvd
  omega

/-- Non-monotonicity corollary for Version 1 when `d = (∏ i, t i) + 1`, whenever `S` is non-empty,
`S ⊂ Q`, and every system key satisfies `t i ≥ 2`. -/
theorem decryptV1_nonmonotone_add_one_of_two_le {K : Type*} [CommGroup K] {s : ℕ}
    {t : Fin s → ℕ} {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hS : S.Nonempty) (hSQ : S ⊂ Q) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1)
    (hd : d = (∏ i : Fin s, t i) + 1) (hord : orderOf f = d)
    (ht2 : ∀ i : Fin s, 2 ≤ t i) :
    ((encryptV1 t S v f) ^ coalitionKeyProd t Q)⁻¹ ≠ f := by
  have hS_ge2 : 2 ≤ ∏ i ∈ S, t i := by
    rcases hS with ⟨i₀, hi₀⟩
    have h1 : ∀ i ∈ S, 1 ≤ t i := fun i _ ↦ by have := ht2 i; omega
    calc
      2 ≤ t i₀ := ht2 i₀
      _ ≤ ∏ i ∈ S, t i := Finset.single_le_prod h1 hi₀
  have hDiff_ne : (Q \ S).Nonempty := Finset.sdiff_nonempty.mpr hSQ.not_subset
  have hDiff_ge2 : 2 ≤ coalitionKeyProd t (Q \ S) := by
    rcases hDiff_ne with ⟨j₀, hj₀⟩
    have h1 : ∀ i ∈ Q \ S, 1 ≤ t i := fun i _ ↦ by have := ht2 i; omega
    calc
      2 ≤ t j₀ := ht2 j₀
      _ ≤ ∏ i ∈ Q \ S, t i := Finset.single_le_prod h1 hj₀
  have hQ_le : coalitionKeyProd t Q ≤ ∏ i : Fin s, t i := by
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ Q) ?_
    intro i _ _
    have := ht2 i
    omega
  have hsplit : (∏ i ∈ S, t i) * coalitionKeyProd t (Q \ S) = coalitionKeyProd t Q := by
    rw [coalitionKeyProd_def, mul_comm]
    exact Finset.prod_sdiff hSQ.subset
  have ht_ge : 2 * coalitionKeyProd t (Q \ S) ≤ ∏ i : Fin s, t i := by
    calc
      2 * coalitionKeyProd t (Q \ S) ≤ (∏ i ∈ S, t i) * coalitionKeyProd t (Q \ S) :=
        Nat.mul_le_mul_right _ hS_ge2
      _ = coalitionKeyProd t Q := hsplit
      _ ≤ ∏ i : Fin s, t i := hQ_le
  exact decryptV1_nonmonotone_add_one hSQ hv hd hord ⟨by omega, by omega⟩

/-! ### Multi-Recipient Encryption Protocol: Version 2 -/

/-- Version 2 multi-recipient ciphertext for an authorized coalition `S`:
`c = (∏ i ∈ S, v i) * f`. -/
@[expose]
def encryptV2 {K : Type*} [CommGroup K] {s : ℕ} (S : Finset (Fin s))
    (v : Fin s → K) (f : K) : K :=
  (∏ i ∈ S, v i) * f

/-- Simplification lemma unfolding `encryptV2`. -/
@[simp]
theorem encryptV2_def {K : Type*} [CommGroup K] {s : ℕ} (S : Finset (Fin s))
    (v : Fin s → K) (f : K) :
    encryptV2 S v f = (∏ i ∈ S, v i) * f := rfl

private theorem pow_eq_self_of_modEq_one {K : Type*} [Monoid K] {f : K} {d m : ℕ}
    (hfd : f ^ d = 1) (hm : m ≡ 1 [MOD d]) :
    f ^ m = f := by
  have hm' : m * 1 ≡ 1 [MOD d] := by simpa using hm
  simpa using pow_mul_invMod_eq_self hfd hm'

/-- First step of Version 2 decryption: raising `encryptV2 S v f` to `t i₁` for `i₁ ∈ S`
eliminates `v i₁` and leaves `f` unchanged because `t i₁ ≡ 1 [MOD d]`. -/
theorem decryptV2_step_one {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ} {i₁ : Fin s}
    (hi₁ : i₁ ∈ S) (hv₁ : (v i₁) ^ (t i₁) = 1) (hfd : f ^ d = 1)
    (ht₁ : t i₁ ≡ 1 [MOD d]) :
    (encryptV2 S v f) ^ (t i₁) = (∏ j ∈ S.erase i₁, (v j) ^ (t i₁)) * f := by
  simp only [encryptV2_def]
  rw [← Finset.mul_prod_erase S v hi₁, mul_assoc, mul_pow, mul_pow, finset_prod_pow]
  rw [hv₁, one_mul, pow_eq_self_of_modEq_one hfd ht₁]

/-- After the first step of Version 2 decryption, each remaining factor `(v j) ^ (t i₁)` preserves
the exact multiplicative order of `v j` whenever `Nat.Coprime (t i₁) (t j)`. -/
theorem decryptV2_step_one_orderOf {K : Type*} [Group K] {v_j : K} {t_i t_j : ℕ}
    (hvj : v_j ^ t_j = 1) (hcop : Nat.Coprime t_i t_j) :
    orderOf (v_j ^ t_i) = orderOf v_j := by
  have hdvd : orderOf v_j ∣ t_j := orderOf_dvd_of_pow_eq_one hvj
  have hcop' : Nat.Coprime (orderOf v_j) t_i := (hcop.coprime_dvd_right hdvd).symm
  exact hcop'.orderOf_pow

private theorem modEq_one_coalitionKeyProd {ι : Type*} {t : ι → ℕ} {Q : Finset ι} {d : ℕ}
    (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d]) :
    coalitionKeyProd t Q ≡ 1 [MOD d] := by
  simp only [coalitionKeyProd_def]
  refine Finset.prod_induction t (fun x => x ≡ 1 [MOD d]) (fun a b ha hb => ?_) rfl htQ
  simpa using ha.mul hb

/-- General coalition action in Version 2: raising `encryptV2 S v f` to `coalitionKeyProd t Q`
eliminates all factors in `S ∩ Q` and leaves `(∏ i ∈ S \ Q, (v i) ^ coalitionKeyProd t Q) * f`. -/
theorem decryptV2_eq {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hv : ∀ i ∈ S, (v i) ^ (t i) = 1) (hfd : f ^ d = 1)
    (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d]) :
    (encryptV2 S v f) ^ coalitionKeyProd t Q =
      (∏ i ∈ S \ Q, (v i) ^ coalitionKeyProd t Q) * f := by
  simp only [encryptV2_def, mul_pow]
  have hfQ : f ^ coalitionKeyProd t Q = f :=
    pow_eq_self_of_modEq_one hfd (modEq_one_coalitionKeyProd htQ)
  rw [hfQ]
  congr 1
  have hpart : (∏ i ∈ S ∩ Q, v i) * (∏ i ∈ S \ Q, v i) = ∏ i ∈ S, v i :=
    Finset.prod_inter_mul_prod_sdiff S Q v
  rw [← hpart, mul_pow, finset_prod_pow, finset_prod_pow]
  have hcancel : ∏ i ∈ S ∩ Q, (v i) ^ coalitionKeyProd t Q = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiS, hiQ⟩
    rcases Finset.dvd_prod_of_mem t hiQ with ⟨m, hm⟩
    rw [coalitionKeyProd_def, hm, pow_mul, hv i hiS, one_pow]
  rw [hcancel, one_mul]

/-- Monotonicity and decryption correctness for Version 2: any coalition `Q ⊇ S` recovers the
exact message `f`. -/
theorem decryptV2_of_subset {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ}
    (hSQ : S ⊆ Q) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1) (hfd : f ^ d = 1)
    (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d]) :
    (encryptV2 S v f) ^ coalitionKeyProd t Q = f := by
  rw [decryptV2_eq hv hfd htQ, Finset.sdiff_eq_empty_iff_subset.mpr hSQ]
  simp

/-- Missing-member security for Version 2: if `i₀ ∈ S \ Q` has nontrivial multiplier `v i₀ ≠ 1`,
raising `encryptV2 S v f` to `coalitionKeyProd t Q` does not recover `f`. -/
theorem decryptV2_ne_of_missing_member {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {S Q : Finset (Fin s)} {v : Fin s → K} {f : K} {d : ℕ} {i₀ : Fin s}
    (hi₀ : i₀ ∈ S \ Q) (hv₀ : v i₀ ≠ 1) (hv : ∀ i ∈ S, (v i) ^ (t i) = 1)
    (hfd : f ^ d = 1) (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d])
    (hcop_t : Pairwise (Function.onFun Nat.Coprime t)) :
    (encryptV2 S v f) ^ coalitionKeyProd t Q ≠ f := by
  rw [decryptV2_eq hv hfd htQ]
  intro heq
  have hprod_one : ∏ i ∈ S \ Q, (v i) ^ coalitionKeyProd t Q = 1 := by
    apply mul_right_cancel (b := f)
    rw [heq, one_mul]
  rcases Finset.mem_sdiff.mp hi₀ with ⟨hi₀S, hi₀Q⟩
  let E : ℕ := ∏ i ∈ (S \ Q).erase i₀, t i
  have hpow_E : (v i₀) ^ (coalitionKeyProd t Q * E) = 1 := by
    have h1 : (∏ i ∈ S \ Q, (v i) ^ coalitionKeyProd t Q) ^ E = 1 := by
      rw [hprod_one, one_pow]
    rw [← Finset.mul_prod_erase (S \ Q) _ hi₀, mul_pow, finset_prod_pow, ← pow_mul] at h1
    have hother : ∏ i ∈ (S \ Q).erase i₀, ((v i) ^ coalitionKeyProd t Q) ^ E = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hiS : i ∈ S := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1
      rcases Finset.dvd_prod_of_mem t hi with ⟨m, hm⟩
      have hexp : coalitionKeyProd t Q * E = t i * (coalitionKeyProd t Q * m) := by
        dsimp [E, coalitionKeyProd]
        rw [hm, ← mul_assoc, mul_comm (∏ j ∈ Q, t j) (t i), mul_assoc]
      rw [← pow_mul, hexp, pow_mul, hv i hiS, one_pow]
    rw [hother, mul_one] at h1
    exact h1
  have hcop_E : Nat.Coprime (t i₀) (coalitionKeyProd t Q * E) :=
    Nat.Coprime.mul_right (coprime_coalitionKeyProd_of_notMem hi₀Q hcop_t)
      (coprime_coalitionKeyProd_of_notMem (Finset.notMem_erase i₀ (S \ Q)) hcop_t)
  exact hv₀ (eq_one_of_pow_mul_coprime_eq_one (hv i₀ hi₀S) hpow_E hcop_E)

/-! ### Coalition Digital Signature -/

/-- Coalition digital signature `f_sign = (∏ j ∈ Q, a j) * f` produced by a coalition `Q` on a
document `f ∈ F`. -/
@[expose]
def coalitionSign {K : Type*} [CommGroup K] {s : ℕ} (Q : Finset (Fin s))
    (a : Fin s → K) (f : K) : K :=
  (∏ j ∈ Q, a j) * f

/-- Simplification lemma unfolding `coalitionSign`. -/
@[simp]
theorem coalitionSign_def {K : Type*} [CommGroup K] {s : ℕ} (Q : Finset (Fin s))
    (a : Fin s → K) (f : K) :
    coalitionSign Q a f = (∏ j ∈ Q, a j) * f := rfl

/-- Coalition signature verification element `f_sign ^ (∏ j ∈ Q, t j)` computed by the
verifier using the coalition key product. -/
@[expose]
def coalitionVerifyPow {K : Type*} [CommGroup K] {s : ℕ} (t : Fin s → ℕ)
    (Q : Finset (Fin s)) (fSign : K) : K :=
  fSign ^ coalitionKeyProd t Q

/-- Simplification lemma unfolding `coalitionVerifyPow`. -/
@[simp]
theorem coalitionVerifyPow_def {K : Type*} [CommGroup K] {s : ℕ} (t : Fin s → ℕ)
    (Q : Finset (Fin s)) (fSign : K) :
    coalitionVerifyPow t Q fSign = fSign ^ coalitionKeyProd t Q := rfl

/-- Verification of a coalition signature under Version 2 (`t j ≡ 1 [MOD d]`): raising
`coalitionSign Q a f` to `coalitionKeyProd t Q` recovers `f`. -/
theorem coalitionVerify_v2_eq {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {Q : Finset (Fin s)} {a : Fin s → K} {f : K} {d : ℕ}
    (ha : ∀ j ∈ Q, (a j) ^ (t j) = 1) (hfd : f ^ d = 1)
    (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d]) :
    coalitionVerifyPow t Q (coalitionSign Q a f) = f :=
  decryptV2_of_subset (Finset.Subset.refl Q) ha hfd htQ

/-- Sub-coalition verifiability under Version 2: any sub-coalition `Q' ⊆ Q` can validly sign `f`
and be verified by its own key product `coalitionKeyProd t Q'`. -/
theorem coalitionVerify_v2_subcoalition {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {Q' Q : Finset (Fin s)} {a : Fin s → K} {f : K} {d : ℕ}
    (hQ'Q : Q' ⊆ Q) (ha : ∀ j ∈ Q', (a j) ^ (t j) = 1) (hfd : f ^ d = 1)
    (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d]) :
    coalitionVerifyPow t Q' (coalitionSign Q' a f) = f :=
  decryptV2_of_subset (Finset.Subset.refl Q') ha hfd (fun j hj => htQ j (hQ'Q hj))

/-- Superset verifier acceptance under Version 2: a signature formed by a sub-coalition `Q' ⊆ Q`
is also accepted by a verifier raising to `coalitionKeyProd t Q`. -/
theorem coalitionVerify_v2_superset_verifier {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {Q' Q : Finset (Fin s)} {a : Fin s → K} {f : K} {d : ℕ}
    (hQ'Q : Q' ⊆ Q) (ha : ∀ j ∈ Q', (a j) ^ (t j) = 1) (hfd : f ^ d = 1)
    (htQ : ∀ j ∈ Q, t j ≡ 1 [MOD d]) :
    coalitionVerifyPow t Q (coalitionSign Q' a f) = f :=
  decryptV2_of_subset hQ'Q ha hfd htQ

/-- Exact verification formula for a coalition signature under Version 1: raising
`coalitionSign Q a f` to `coalitionKeyProd t Q` yields `f ^ coalitionKeyProd t Q`. -/
theorem coalitionVerify_v1_eq {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {Q : Finset (Fin s)} {a : Fin s → K} {f : K}
    (ha : ∀ j ∈ Q, (a j) ^ (t j) = 1) :
    coalitionVerifyPow t Q (coalitionSign Q a f) = f ^ coalitionKeyProd t Q := by
  simp only [coalitionVerifyPow_def, coalitionSign_def, mul_pow, finset_prod_pow]
  rw [pow_coalitionKeyProd_eq_one_of_subset (Finset.Subset.refl Q) ha, one_mul]

/-- In Version 1 with `d = (∏ j, t j) - 1`, signature verification succeeds for the full
coalition `Q = Finset.univ`. -/
theorem coalitionVerify_v1_full_sub_one {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {a : Fin s → K} {f : K} {d : ℕ}
    (ha : ∀ j : Fin s, (a j) ^ (t j) = 1) (hfd : f ^ d = 1)
    (hd : d = (∏ j : Fin s, t j) - 1) (ht : 1 ≤ ∏ j : Fin s, t j) :
    coalitionVerifyPow t Finset.univ (coalitionSign Finset.univ a f) = f := by
  rw [coalitionVerify_v1_eq (fun j _ => ha j)]
  have hprod : coalitionKeyProd t Finset.univ = d + 1 := by
    simp only [coalitionKeyProd_def]
    omega
  rw [hprod, pow_succ, hfd, one_mul]

/-- In Version 1 with `d = (∏ j, t j) + 1`, full-coalition signature verification yields `f⁻¹`,
whose inverse recovers `f`. -/
theorem coalitionVerify_v1_full_add_one {K : Type*} [CommGroup K] {s : ℕ} {t : Fin s → ℕ}
    {a : Fin s → K} {f : K} {d : ℕ}
    (ha : ∀ j : Fin s, (a j) ^ (t j) = 1) (hfd : f ^ d = 1)
    (hd : d = (∏ j : Fin s, t j) + 1) :
    coalitionVerifyPow t Finset.univ (coalitionSign Finset.univ a f) = f⁻¹ ∧
      (coalitionVerifyPow t Finset.univ (coalitionSign Finset.univ a f))⁻¹ = f := by
  rw [coalitionVerify_v1_eq (fun j _ ↦ ha j)]
  have hmul : f ^ coalitionKeyProd t Finset.univ * f = 1 := by
    rw [coalitionKeyProd_def, ← pow_succ, ← hd, hfd]
  have hinv : f ^ coalitionKeyProd t Finset.univ = f⁻¹ := mul_eq_one_iff_eq_inv.mp hmul
  exact ⟨hinv, by rw [hinv, inv_inv]⟩

/-- Counterexample to proper-coalition signature verification in Version 1: in
`(ZMod 31)ˣ` with `s = 2`, pairwise coprime keys `t = ![2, 3]`, `d = 5 = 2 * 3 - 1`, proper
coalition `Q = {0}`, nontrivial multiplier `a 0 = 30` (exact order `2 = t 0`), and document
`f = 2` (exact order `5 = d`), raising `coalitionSign Q a f` to `coalitionKeyProd t Q = 2` gives
`4 ≠ 2`. -/
theorem coalitionVerify_v1_proper_counterexample :
    let t : Fin 2 → ℕ := ![2, 3]
    let Q : Finset (Fin 2) := {0}
    let a : Fin 2 → (ZMod 31)ˣ := ![Units.mkOfMulEqOne 30 30 (by decide), 1]
    let f : (ZMod 31)ˣ := Units.mkOfMulEqOne 2 16 (by decide)
    Nat.Prime 31 ∧ Pairwise (Function.onFun Nat.Coprime t) ∧
      Q.Nonempty ∧ Q ⊂ Finset.univ ∧ (∏ i, t i) - 1 = 5 ∧
      orderOf (a 0) = t 0 ∧ a 0 ≠ 1 ∧ orderOf f = 5 ∧
      coalitionVerifyPow t Q (coalitionSign Q a f) ≠ f := by
  dsimp only
  have hpair : Pairwise (Function.onFun Nat.Coprime (![2, 3] : Fin 2 → ℕ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have ha0_ord : orderOf (Units.mkOfMulEqOne (30 : ZMod 31) 30 (by decide)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf_ord : orderOf (Units.mkOfMulEqOne (2 : ZMod 31) 16 (by decide)) = 5 :=
    orderOf_eq_prime (by decide) (by decide)
  exact ⟨by decide, hpair, by decide, by decide, by decide, ha0_ord, by decide, hf_ord, by decide⟩

/-! ### Concrete intended-domain non-vacuity checks -/

/-- Non-vacuity check for Version 1 encryption, decryption, and non-monotonicity on `(ZMod 31)ˣ`
(`s = 2`, `t = ![2, 3]`, `d = 5`, `S = {0}`, `Q = {0, 1}`). -/
example :
    let t : Fin 2 → ℕ := ![2, 3]
    let v : Fin 2 → (ZMod 31)ˣ := ![Units.mkOfMulEqOne 30 30 (by decide), 1]
    let f : (ZMod 31)ˣ := Units.mkOfMulEqOne 2 16 (by decide)
    (encryptV1 t ({0} : Finset (Fin 2)) v f) ^ coalitionKeyProd t ({0} : Finset (Fin 2)) = f ∧
      (encryptV1 t ({0} : Finset (Fin 2)) v f) ^
        coalitionKeyProd t ({0, 1} : Finset (Fin 2)) ≠ f := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf_ord : orderOf (Units.mkOfMulEqOne (2 : ZMod 31) 16 (by decide)) = 5 :=
    orderOf_eq_prime (by decide) (by decide)
  refine ⟨decryptV1_sub_one_eq (d := 5) (by decide) (by decide) (by decide) (by decide), ?_⟩
  exact decryptV1_nonmonotone_of_two_le (d := 5) (by decide) (by decide) (by decide) (by decide)
    hf_ord (fun i ↦ by fin_cases i <;> decide)

/-- Non-vacuity check for Version 2 encryption, monotonic decryption, and coalition signature
verification on `(ZMod 43)ˣ` (`s = 2`, `d = 2`, `t = ![3, 7]`, `t_i ≡ 1 [MOD 2]`). -/
example :
    let t : Fin 2 → ℕ := ![3, 7]
    let v : Fin 2 → (ZMod 43)ˣ :=
      ![ZMod.unitOfCoprime 6 (by decide), ZMod.unitOfCoprime 4 (by decide)]
    let f : (ZMod 43)ˣ := ZMod.unitOfCoprime 42 (by decide)
    (encryptV2 ({0} : Finset (Fin 2)) v f) ^ coalitionKeyProd t ({0, 1} : Finset (Fin 2)) = f ∧
      coalitionVerifyPow t ({0} : Finset (Fin 2))
        (coalitionSign ({0} : Finset (Fin 2)) v f) = f := by
  dsimp only
  refine ⟨decryptV2_of_subset (d := 2) (by decide) (by decide) (by decide)
      (fun j _ ↦ by fin_cases j <;> decide), ?_⟩
  exact coalitionVerify_v2_eq (d := 2) (by decide) (by decide) (fun j _ ↦ by fin_cases j <;> decide)

/-- Non-vacuity check for Version 1 (`d = t + 1`) decryption and non-monotonicity on `(ZMod 43)ˣ`
(`s = 2`, `t = ![2, 3]`, `d = 7`, `S = {0}`, `Q = {0, 1}`). -/
example :
    let t : Fin 2 → ℕ := ![2, 3]
    let v : Fin 2 → (ZMod 43)ˣ := ![Units.mkOfMulEqOne 42 42 (by decide), 1]
    let f : (ZMod 43)ˣ := Units.mkOfMulEqOne 4 11 (by decide)
    ((encryptV1 t ({0} : Finset (Fin 2)) v f) ^ coalitionKeyProd t ({0} : Finset (Fin 2)))⁻¹ = f ∧
      ((encryptV1 t ({0} : Finset (Fin 2)) v f) ^
        coalitionKeyProd t ({0, 1} : Finset (Fin 2)))⁻¹ ≠ f := by
  dsimp only
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf_ord : orderOf (Units.mkOfMulEqOne (4 : ZMod 43) 11 (by decide)) = 7 :=
    orderOf_eq_prime (by decide) (by decide)
  refine ⟨(decryptV1_add_one_eq (d := 7) (by decide) (by decide) (by decide)).2, ?_⟩
  exact decryptV1_nonmonotone_add_one_of_two_le (d := 7) (by decide) (by decide) (by decide)
    (by decide) hf_ord (fun i ↦ by fin_cases i <;> decide)

end Papers.arxiv_2210_06889

end
