module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahina, Shwetha U, Poorna, Supriya, Rama
   Moorthy H, Dr. Vasudeva, "Securing the data in cloud using Algebra Homomorphic Encryption
   scheme based on updated Elgamal(AHEE)", arXiv:2202.00250, https://arxiv.org/abs/2202.00250.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Core Definitions for the AHEE Homomorphic Encryption Scheme (`arXiv:2202.00250`)

This module formalizes the exact parameter generation, encryption, and decryption algorithms of
the Algebra Homomorphic Encryption scheme based on updated ElGamal (AHEE) specified in Figure 2
(Steps 1–6, `paper.md:107-125`) of `arXiv:2202.00250`:

- **Step 1 (`paper.md:109`)**: Select two prime numbers `p` and `q`.
- **Step 2 (`paper.md:110`)**: Compute the modulus `N = p * q`.
- **Step 3 (`paper.md:111`)**: Select a secret exponent `x < p` and a primitive root `g < p`
  of `GF(p)`.
- **Step 4 (`paper.md:112`)**: Compute the public key `y = g ^ x mod p`.
- **Step 5 (`paper.md:114-119`)**:
  1. `E₁(M) = (M + r * p) mod N` for random integer `r`.
  2. `E_g(M) = (a, b) = (g ^ k mod p, y ^ k * E₁(M) mod p)` for random integer `k`.
- **Step 6 (`paper.md:120`)**: `D_g(a, b) = b * (a ^ x)⁻¹ (mod p)`.

Both the literal natural-number modular formulas (`encryptE1Nat`, `encryptEgNat`, `decryptDgNat`)
and the canonical `ZMod N` / `ZMod p` algebraic formulations (`encryptE1`, `encryptEg`, `decryptDg`,
supporting arbitrary integer randomness `r k : ℤ`) are provided, together with exact cast bridges
and non-degenerate parameter existence and witness theorems under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2202_00250.AHEEGroup`: prime pair `(p, q)` and primitive root `g < p` of `GF(p)`.
- `Papers.arxiv_2202_00250.AHEEKey`: full AHEE key extending `AHEEGroup` with secret `x < p`.
- `Papers.arxiv_2202_00250.AHEEGroup.encryptE1` / `encryptE1Nat`: Step 5.1 inner encryption `E₁`.
- `Papers.arxiv_2202_00250.AHEEKey.encryptEg` / `encryptEgNat`: Step 5.2 outer encryption `E_g`.
- `Papers.arxiv_2202_00250.AHEEKey.decryptDg` / `decryptDgNat`: Step 6 decryption `D_g`.
- `Papers.arxiv_2202_00250.sampleKey`: concrete witness (`p = 7, q = 11, g = 3, x = 5`).

## Main results

- `Papers.arxiv_2202_00250.exists_aheeGroup`: every pair of primes `(p, q)` admits a valid
  `AHEEGroup` (i.e., a primitive root `g < p` of `GF(p)` exists).
- `Papers.arxiv_2202_00250.AHEEKey.decryptDgNat_eq_pow`: Fermat-inversion form
  `b * (a ^ x) ^ (p - 2) % p` matching Step 6 when `¬ p ∣ a`.
-/

public section

namespace Papers.arxiv_2202_00250

/-- Public and confidential group setup `(p, q, g)` for AHEE before sampling the secret exponent
`x` (Figure 2, Steps 1–3, `paper.md:109-111`, `arXiv:2202.00250`). -/
@[ext]
structure AHEEGroup where
  /-- Confidential first prime `p` (Figure 2, Step 1). -/
  p : ℕ
  /-- Confidential second prime `q` (Figure 2, Step 1). -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Primitive root `g` of `GF(p)` smaller than `p` (Figure 2, Step 3). -/
  g : ℕ
  /-- Bound `g < p` from Step 3. -/
  hg_lt : g < p
  /-- Primitive-root condition: `g` has multiplicative order `p - 1` in `ZMod p`. -/
  hg_prim : IsPrimitiveRoot (g : ZMod p) (p - 1)

/-- Full AHEE key material extending `AHEEGroup` with the secret exponent `x < p`
(Figure 2, Steps 1–4, `paper.md:109-112`, `arXiv:2202.00250`). -/
@[ext]
structure AHEEKey extends AHEEGroup where
  /-- Secret exponent `x < p` (Figure 2, Step 3). -/
  x : ℕ
  /-- Bound `x < p` from Step 3. -/
  hx : x < p

namespace AHEEGroup

variable (G : AHEEGroup)

/-- The public modulus `N = p * q` (Figure 2, Step 2, `paper.md:110`). -/
@[expose]
def modulus : ℕ := G.p * G.q

/-- Expanding equation for the public modulus `N = p * q`. -/
theorem modulus_eq : G.modulus = G.p * G.q := rfl

/-- Positivity of `p`. -/
theorem p_pos : 0 < G.p := G.hp.pos

/-- Positivity of `q`. -/
theorem q_pos : 0 < G.q := G.hq.pos

/-- Positivity of the modulus `N = p * q`. -/
theorem modulus_pos : 0 < G.modulus := Nat.mul_pos G.hp.pos G.hq.pos

/-- Nonzeroness of the modulus `N = p * q`. -/
theorem modulus_ne_zero : G.modulus ≠ 0 := G.modulus_pos.ne'

/-- The modulus satisfies `1 < N`. -/
theorem one_lt_modulus : 1 < G.modulus :=
  lt_of_lt_of_le G.hp.one_lt (Nat.le_mul_of_pos_right G.p G.hq.pos)

/-- The multiplicative order `p - 1` is positive. -/
theorem p_sub_one_pos : 0 < G.p - 1 := Nat.sub_pos_of_lt G.hp.one_lt

/-- The primitive root `g` is nonzero in `ZMod p`. -/
theorem g_cast_ne_zero : (G.g : ZMod G.p) ≠ 0 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  exact G.hg_prim.ne_zero G.p_sub_one_pos.ne'

/-- Positivity of the primitive root `g : ℕ`. -/
theorem g_pos : 0 < G.g := by
  by_contra h
  have hg0 : G.g = 0 := Nat.eq_zero_of_not_pos h
  exact G.g_cast_ne_zero (by simp [hg0])

/-- The primitive root `g` is coprime to `p`. -/
theorem g_coprime_p : G.g.Coprime G.p :=
  (G.hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt G.g_pos G.hg_lt)).symm

/-- The primitive root `g` as a unit in `(ZMod p)ˣ`. -/
def gUnit : (ZMod G.p)ˣ := ZMod.unitOfCoprime G.g G.g_coprime_p

/-- Coercion of `gUnit` to `ZMod p` equals `(g : ZMod p)`. -/
@[simp]
theorem coe_gUnit : ((G.gUnit : (ZMod G.p)ˣ) : ZMod G.p) = (G.g : ZMod G.p) := by
  simp [gUnit]

/-- Canonical ring projection `ZMod N →+* ZMod p` induced by `p ∣ p * q`. -/
def projModP : ZMod G.modulus →+* ZMod G.p :=
  ZMod.castHom (dvd_mul_right G.p G.q) (ZMod G.p)

/-- Step 5.1 inner encryption in `ℕ`: `E₁(M) = (M + r * p) mod N` (`paper.md:116`). -/
@[expose]
def encryptE1Nat (M r : ℕ) : ℕ := (M + r * G.p) % G.modulus

/-- Formula characterization of `encryptE1Nat`. -/
theorem encryptE1Nat_eq (M r : ℕ) : G.encryptE1Nat M r = (M + r * G.p) % G.modulus := rfl

/-- Step 5.1 inner encryption in `ZMod N` for integer plaintext `M` and random integer `r`
(`paper.md:116`). -/
@[expose]
def encryptE1 (M r : ℤ) : ZMod G.modulus := ((M + r * (G.p : ℤ) : ℤ) : ZMod G.modulus)

/-- Formula characterization of `encryptE1`. -/
theorem encryptE1_eq (M r : ℤ) :
    G.encryptE1 M r = ((M + r * (G.p : ℤ) : ℤ) : ZMod G.modulus) := rfl

/-- Cast bridge between `encryptE1Nat` and `encryptE1`. -/
@[simp]
theorem natCast_encryptE1Nat (M r : ℕ) :
    (G.encryptE1Nat M r : ZMod G.modulus) = G.encryptE1 (M : ℤ) (r : ℤ) := by
  let _ : NeZero G.modulus := ⟨G.modulus_ne_zero⟩
  simp [encryptE1Nat, encryptE1]

/-- Extend an `AHEEGroup` with a secret exponent `x < p` to form an `AHEEKey`. -/
@[expose]
def withSecret (x : ℕ) (hx : x < G.p) : AHEEKey where
  toAHEEGroup := G
  x := x
  hx := hx

/-- `withSecret` preserves the underlying group setup. -/
@[simp]
theorem withSecret_toAHEEGroup (x : ℕ) (hx : x < G.p) :
    (G.withSecret x hx).toAHEEGroup = G := rfl

/-- `withSecret` records the chosen secret exponent. -/
@[simp]
theorem withSecret_x (x : ℕ) (hx : x < G.p) : (G.withSecret x hx).x = x := rfl

/-- `withSecret` preserves the first prime `p`. -/
@[simp]
theorem withSecret_p (x : ℕ) (hx : x < G.p) : (G.withSecret x hx).p = G.p := rfl

/-- `withSecret` preserves the second prime `q`. -/
@[simp]
theorem withSecret_q (x : ℕ) (hx : x < G.p) : (G.withSecret x hx).q = G.q := rfl

/-- `withSecret` preserves the primitive root `g`. -/
@[simp]
theorem withSecret_g (x : ℕ) (hx : x < G.p) : (G.withSecret x hx).g = G.g := rfl

/-- `withSecret` preserves the unit primitive root `gUnit`. -/
@[simp]
theorem withSecret_gUnit (x : ℕ) (hx : x < G.p) : (G.withSecret x hx).gUnit = G.gUnit := rfl

end AHEEGroup

namespace AHEEKey

variable (K : AHEEKey)

/-- Step 4 public key in `ℕ`: `y = g ^ x mod p` (`paper.md:112`). -/
@[expose]
def publicKeyNat : ℕ := K.g ^ K.x % K.p

/-- Formula characterization of `publicKeyNat`. -/
theorem publicKeyNat_eq : K.publicKeyNat = K.g ^ K.x % K.p := rfl

/-- Step 4 public key in `ZMod p`: `y = g ^ x` (`paper.md:112`). -/
@[expose]
def publicKey : ZMod K.p := (K.g : ZMod K.p) ^ K.x

/-- Formula characterization of `publicKey`. -/
theorem publicKey_eq : K.publicKey = (K.g : ZMod K.p) ^ K.x := rfl

/-- Step 4 public key as a unit in `(ZMod p)ˣ`. -/
def yUnit : (ZMod K.p)ˣ := K.gUnit ^ K.x

/-- Formula characterization of `yUnit`. -/
theorem yUnit_eq : K.yUnit = K.gUnit ^ K.x := by rfl

/-- Coercion of `yUnit` to `ZMod p` equals `publicKey`. -/
@[simp]
theorem coe_yUnit : ((K.yUnit : (ZMod K.p)ˣ) : ZMod K.p) = K.publicKey := by
  simp [yUnit, publicKey]

/-- Cast bridge between `publicKeyNat` and `publicKey`. -/
@[simp]
theorem natCast_publicKeyNat : (K.publicKeyNat : ZMod K.p) = K.publicKey := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  simp [publicKeyNat, publicKey]

/-- The public key `y = g ^ x` is nonzero in `ZMod p`. -/
theorem publicKey_ne_zero : K.publicKey ≠ 0 := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  exact pow_ne_zero K.x K.g_cast_ne_zero

/-- Step 5.2 outer encryption in `ℕ`:
`E_g(M) = (g ^ k mod p, y ^ k * E₁(M) mod p)` (`paper.md:117`). -/
@[expose]
def encryptEgNat (M r k : ℕ) : ℕ × ℕ :=
  (K.g ^ k % K.p, (K.publicKeyNat ^ k * K.encryptE1Nat M r) % K.p)

/-- First-component formula for `encryptEgNat`. -/
theorem encryptEgNat_fst (M r k : ℕ) : (K.encryptEgNat M r k).1 = K.g ^ k % K.p := rfl

/-- Second-component formula for `encryptEgNat`. -/
theorem encryptEgNat_snd (M r k : ℕ) :
    (K.encryptEgNat M r k).2 = (K.publicKeyNat ^ k * K.encryptE1Nat M r) % K.p := rfl

/-- Step 5.2 outer encryption in `ZMod p × ZMod p` for arbitrary integer randomness `r k : ℤ`
(`paper.md:117`). -/
@[expose]
def encryptEg (M r k : ℤ) : ZMod K.p × ZMod K.p :=
  (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p),
    ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p) * K.projModP (K.encryptE1 M r))

/-- Formula characterization of `encryptEg`. -/
theorem encryptEg_eq (M r k : ℤ) :
    K.encryptEg M r k =
      (((K.gUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p),
        ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p) * K.projModP (K.encryptE1 M r)) := rfl

/-- First-component cast bridge between `encryptEgNat` and `encryptEg`. -/
@[simp]
theorem natCast_encryptEgNat_fst (M r k : ℕ) :
    ((K.encryptEgNat M r k).1 : ZMod K.p) = (K.encryptEg (M : ℤ) (r : ℤ) (k : ℤ)).1 := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  simp [encryptEgNat, encryptEg, zpow_natCast]

/-- Second-component cast bridge between `encryptEgNat` and `encryptEg`. -/
@[simp]
theorem natCast_encryptEgNat_snd (M r k : ℕ) :
    ((K.encryptEgNat M r k).2 : ZMod K.p) = (K.encryptEg (M : ℤ) (r : ℤ) (k : ℤ)).2 := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  have hproj : ((K.encryptE1Nat M r : ℕ) : ZMod K.p) =
      K.projModP (K.encryptE1 (M : ℤ) (r : ℤ)) := by
    rw [← K.natCast_encryptE1Nat M r, map_natCast]
  simp [encryptEgNat, encryptEg, zpow_natCast, hproj]

/-- The first ciphertext component `a = g ^ k mod p` is always nonzero in `ZMod p`. -/
theorem encryptEg_fst_ne_zero (M r k : ℤ) : (K.encryptEg M r k).1 ≠ 0 := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  exact Units.ne_zero _

/-- Step 6 decryption in `ZMod p`: `D_g(a, b) = b * (a ^ x)⁻¹` (`paper.md:120`). -/
@[expose]
def decryptDg (c : ZMod K.p × ZMod K.p) : ZMod K.p :=
  c.2 * (c.1 ^ K.x)⁻¹

/-- Formula characterization of `decryptDg`. -/
theorem decryptDg_eq (c : ZMod K.p × ZMod K.p) : K.decryptDg c = c.2 * (c.1 ^ K.x)⁻¹ := rfl

/-- Step 6 decryption in `ℕ`: canonical residue in `{0, …, p - 1}` of `b * (a ^ x)⁻¹ mod p`
(`paper.md:120`). -/
@[expose]
def decryptDgNat (c : ℕ × ℕ) : ℕ :=
  (K.decryptDg ((c.1 : ZMod K.p), (c.2 : ZMod K.p))).val

/-- Formula characterization of `decryptDgNat`. -/
theorem decryptDgNat_eq (c : ℕ × ℕ) :
    K.decryptDgNat c = (K.decryptDg ((c.1 : ZMod K.p), (c.2 : ZMod K.p))).val := rfl

/-- Explicit modular-exponentiation formula for Step 6 decryption via Fermat's Little Theorem:
when `¬ p ∣ a`, `decryptDgNat (a, b) = (b * (a ^ x) ^ (p - 2)) % p`. -/
theorem decryptDgNat_eq_pow {a b : ℕ} (ha : ¬ K.p ∣ a) :
    K.decryptDgNat (a, b) = (b * (a ^ K.x) ^ (K.p - 2)) % K.p := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  have ha0 : (a : ZMod K.p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hax0 : ((a : ZMod K.p) ^ K.x) ≠ 0 := pow_ne_zero K.x ha0
  have hinv : ((a : ZMod K.p) ^ K.x)⁻¹ = ((a : ZMod K.p) ^ K.x) ^ (K.p - 2) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', show K.p - 2 + 1 = K.p - 1 by have := K.hp.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hax0
  rw [decryptDgNat, decryptDg, hinv]
  have hcast :
      ((b : ZMod K.p) * ((a : ZMod K.p) ^ K.x) ^ (K.p - 2)) =
        (((b * (a ^ K.x) ^ (K.p - 2)) : ℕ) : ZMod K.p) := by
    push_cast
    rfl
  rw [hcast, ZMod.val_natCast]

end AHEEKey

/-- Every pair of primes `(p, q)` admits a valid `AHEEGroup`, because `(ZMod p)ˣ` is cyclic of
order `p - 1` and therefore contains a primitive root `g < p`. -/
theorem exists_aheeGroup (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∃ G : AHEEGroup, G.p = p ∧ G.q = q := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hprim_u : IsPrimitiveRoot u (p - 1) := by
    rw [← hord]
    exact IsPrimitiveRoot.orderOf u
  have hprim_val : IsPrimitiveRoot (((u : (ZMod p)ˣ) : ZMod p)) (p - 1) :=
    hprim_u.map_of_injective (f := Units.coeHom (ZMod p)) Units.val_injective
  refine ⟨⟨p, q, hp, hq, ((u : (ZMod p)ˣ) : ZMod p).val, ZMod.val_lt _, ?_⟩, rfl, rfl⟩
  simpa only [ZMod.natCast_zmod_val] using hprim_val

/-- Every pair of primes `(p, q)` and secret exponent `x < p` admits a valid `AHEEKey`. -/
theorem exists_aheeKey (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (x : ℕ) (hx : x < p) :
    ∃ K : AHEEKey, K.p = p ∧ K.q = q ∧ K.x = x := by
  obtain ⟨G, rfl, rfl⟩ := exists_aheeGroup p q hp hq
  exact ⟨G.withSecret x hx, rfl, rfl, rfl⟩

/-- Concrete non-degenerate `AHEEGroup` witness with distinct odd primes `p = 7`, `q = 11`
(`N = 77`) and primitive root `g = 3` of `GF(7)`. -/
def sampleGroup : AHEEGroup where
  p := 7
  q := 11
  hp := by norm_num
  hq := by norm_num
  g := 3
  hg_lt := by decide
  hg_prim := by
    change IsPrimitiveRoot (3 : ZMod 7) 6
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl => ?_⟩
    have hmod : (3 : ZMod 7) ^ (l % 6) = 1 := by
      have hdiv : l = 6 * (l / 6) + l % 6 := (Nat.div_add_mod l 6).symm
      rw [hdiv, pow_add, pow_mul, show (3 : ZMod 7) ^ 6 = 1 by decide, one_pow, one_mul] at hl
      exact hl
    have hlt : l % 6 < 6 := Nat.mod_lt l (by decide)
    have h0 : l % 6 = 0 := by
      interval_cases h : l % 6
      · rfl
      · exact absurd (by simpa [h] using hmod : (3 : ZMod 7) ^ 1 = 1) (by decide)
      · exact absurd (by simpa [h] using hmod : (3 : ZMod 7) ^ 2 = 1) (by decide)
      · exact absurd (by simpa [h] using hmod : (3 : ZMod 7) ^ 3 = 1) (by decide)
      · exact absurd (by simpa [h] using hmod : (3 : ZMod 7) ^ 4 = 1) (by decide)
      · exact absurd (by simpa [h] using hmod : (3 : ZMod 7) ^ 5 = 1) (by decide)
    exact Nat.dvd_of_mod_eq_zero h0

/-- Concrete non-degenerate `AHEEKey` witness with `p = 7`, `q = 11`, `N = 77`, `g = 3`, `x = 5`
(giving public key `y = 3 ^ 5 mod 7 = 5`). -/
def sampleKey : AHEEKey :=
  sampleGroup.withSecret 5 (by decide)

/-- Non-vacuity witness confirming `sampleKey` has distinct odd primes, `N = 77`, and
public key `y = 5`. -/
theorem sampleKey_spec :
    sampleKey.p = 7 ∧ sampleKey.q = 11 ∧ sampleKey.modulus = 77 ∧
      sampleKey.g = 3 ∧ sampleKey.x = 5 ∧ sampleKey.publicKeyNat = 5 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- Concrete prime `p = 7` of `sampleKey`. -/
theorem sampleKey_p : sampleKey.p = 7 := by rfl

/-- Concrete primitive root `g = 3` of `sampleKey`. -/
theorem sampleKey_g : sampleKey.g = 3 := by rfl

/-- Concrete secret exponent `x = 5` of `sampleKey`. -/
theorem sampleKey_x : sampleKey.x = 5 := by rfl

/-- Concrete encryption `(1, 1)` of `M = 1` at `k = 0` under `sampleKey`. -/
theorem sampleKey_encryptEg_one_zero :
    sampleKey.encryptEg 1 0 0 = ((1 : ZMod sampleKey.p), (1 : ZMod sampleKey.p)) := by
  rw [sampleKey.encryptEg_eq]
  have h1 : sampleKey.projModP (sampleKey.encryptE1 1 0) = 1 := by
    rw [AHEEGroup.encryptE1_eq]
    simp only [zero_mul, add_zero, Int.cast_one]
    exact map_one _
  simp only [zpow_zero, Units.val_one, h1, mul_one]

/-- Concrete encryption `(3, 5)` of `M = 1` at `k = 1` under `sampleKey`. -/
theorem sampleKey_encryptEg_one_one :
    sampleKey.encryptEg 1 0 1 = ((3 : ZMod sampleKey.p), (5 : ZMod sampleKey.p)) := by
  rw [sampleKey.encryptEg_eq]
  have hy : ((sampleKey.yUnit : (ZMod sampleKey.p)ˣ) : ZMod sampleKey.p) =
      (5 : ZMod sampleKey.p) := by
    rw [AHEEKey.coe_yUnit, AHEEKey.publicKey_eq]
    change (3 : ZMod 7) ^ 5 = (5 : ZMod 7)
    decide
  have hg : ((sampleKey.gUnit : (ZMod sampleKey.p)ˣ) : ZMod sampleKey.p) =
      (3 : ZMod sampleKey.p) := by
    rw [AHEEGroup.coe_gUnit]
    rfl
  have h1 : sampleKey.projModP (sampleKey.encryptE1 1 0) = 1 := by
    rw [AHEEGroup.encryptE1_eq]
    simp only [zero_mul, add_zero, Int.cast_one]
    exact map_one _
  simp only [zpow_one, hg, hy, h1, mul_one]

/-- Concrete decryption of `(1 + 3, 1 + 5)` under `sampleKey` is not `2` in `ZMod sampleKey.p`. -/
theorem sampleKey_decryptDg_componentwise_ne_two :
    sampleKey.decryptDg
      ((1 : ZMod sampleKey.p) + (3 : ZMod sampleKey.p),
        (1 : ZMod sampleKey.p) + (5 : ZMod sampleKey.p)) ≠
      ((1 + 1 : ℤ) : ZMod sampleKey.p) := by
  let _ : Fact sampleKey.p.Prime := ⟨sampleKey.hp⟩
  rw [sampleKey.decryptDg_eq]
  intro heq
  have hne : ((1 : ZMod sampleKey.p) + (3 : ZMod sampleKey.p)) ^ sampleKey.x ≠ 0 := by
    change ((1 : ZMod 7) + 3) ^ 5 ≠ 0
    decide
  have hmul :
      (1 : ZMod sampleKey.p) + (5 : ZMod sampleKey.p) =
        ((1 + 1 : ℤ) : ZMod sampleKey.p) *
          ((1 : ZMod sampleKey.p) + (3 : ZMod sampleKey.p)) ^ sampleKey.x := by
    calc
      (1 : ZMod sampleKey.p) + (5 : ZMod sampleKey.p)
          = ((1 : ZMod sampleKey.p) + (5 : ZMod sampleKey.p)) *
              (((1 : ZMod sampleKey.p) + (3 : ZMod sampleKey.p)) ^ sampleKey.x)⁻¹ *
              ((1 : ZMod sampleKey.p) + (3 : ZMod sampleKey.p)) ^ sampleKey.x := by
            rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = ((1 + 1 : ℤ) : ZMod sampleKey.p) *
            ((1 : ZMod sampleKey.p) + (3 : ZMod sampleKey.p)) ^ sampleKey.x := by
            rw [heq]
  have h2 : ((1 + 1 : ℤ) : ZMod sampleKey.p) = (2 : ZMod sampleKey.p) := by norm_num
  rw [h2] at hmul
  exact absurd (show (1 : ZMod 7) + 5 = 2 * ((1 : ZMod 7) + 3) ^ 5 from hmul) (by decide)

end Papers.arxiv_2202_00250

end
