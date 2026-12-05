module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehong Wang, Dennis Sylvester, Hun-Seok
   Kim, David Blaauw, "Hardware Acceleration for Third-Generation FHE and PSI Based on It",
   arXiv:2204.11334, https://arxiv.org/abs/2204.11334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11334.CryptoPrimitives
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homomorphic LUT, Vertical Packing, RLWE Substitution, and RLWE Expansion

Formalization of Section 2.4.3 (Homomorphic LUT and Vertical Plaintext Packing), Section 3.2
(RLWE Substitution and RLWE Expansion), and Appendix B (`eq:RLWEsubseven`, recursive expansion) of
*Hardware Acceleration for Third-Generation FHE and PSI Based on It* (`arXiv:2204.11334`).

## Main definitions

* `cmuxTree`, `cmuxTreeCount`: binary CMUX tree evaluating an unpacked LUT of size `2^k`
  (`sec:backgroundsub4sub3`, `main.tex:219-221`).
* `packLUTPoly`, `verticalPackedLUT`, `verticalPackedLUTCmuxCount`: vertical plaintext packing
  combining a depth-`m` CMUX tree, `r`-bit `blindRotateBits`, and `rlweToLWE` extraction
  (`main.tex:221-222`, `286`).
* `galoisSub`, `rlweSubstitute`: odd-index Galois substitution `X ↦ X^k` on `Negacyclic R N` and
  RLWE ciphertext substitution with key switching (`sec:PSIsub2`, `main.tex:271`).
* `rlweExpandAux`, `rlweExpand`: recursive RLWE expansion extracting all `N = 2^ℓ` coefficients
  into separate RLWE ciphertexts (`sec:appRLWEexpan`, `main.tex:587-599`).

## Main results

* `cmuxTree_enc`, `cmuxTreeCount_eq`: correctness, noise bound, and exact `2^k - 1` CMUX count.
* `verticalPackedLUT_enc`, `verticalPackedLUT_decrypt`, `verticalPackedLUTCmuxCount_eq`:
  correctness, exact `2^m - 1 + r` CMUX count, and `138`-CMUX instantiation for `b - k = 18`,
  `N = 2048` (`main.tex:286`).
* `galoisSub_mul`, `galoisSub_polyNoiseBound`, `rlweSubstitute_encRaw`: ring-homomorphism,
  noise-norm preservation, and ciphertext substitution correctness.
* `galoisSub_N_add_one_extract_even`, `galoisSub_N_add_one_extract_odd`: even/odd coefficient
  extraction for `k = N + 1` (`eq:RLWEsubseven`, `main.tex:590-596`).
* `rlweExpand_encRaw`, `rlweExpand_prescaled_encRaw`: full recursive RLWE expansion recovering
  `N · m[i]` (or `m[i]` when pre-scaled by `N⁻¹ ∈ ℤ_Q`) for all `i : Fin (2^ℓ)` (`main.tex:598`).
-/

public section

namespace Papers.arxiv_2204_11334

open Cslib

/-! ### Unpacked Homomorphic LUT via CMUX Tree (Section 2.4.3) -/

/-- Recursive CMUX tree evaluating a `2^k`-entry RLWE lookup table indexed by `k` RGSW-encrypted
selector bits (`sec:backgroundsub4sub3`, `main.tex:219-221`). -/
def cmuxTree {Q N dc : ℕ} (B : ℕ) :
    ∀ {k : ℕ}, (Fin k → RGSWCiphertext Q N dc) → (Fin (2 ^ k) → RLWECiphertext Q N) →
      RLWECiphertext Q N
  | 0, _, table => table ⟨0, by simp⟩
  | k + 1, cs, table =>
    let lo := cmuxTree B (fun i => cs i.castSucc)
      (fun j => table ⟨j.val,
        lt_trans j.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩)
    let hi := cmuxTree B (fun i => cs i.castSucc)
      (fun j => table ⟨j.val + 2 ^ k,
        by rw [pow_succ, mul_two]; exact Nat.add_lt_add_right j.isLt _⟩)
    cmux B (cs (Fin.last k)) lo hi

/-- Number of `CMUX` gates executed by `cmuxTree` of depth `k`. -/
def cmuxTreeCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * cmuxTreeCount k + 1

/-- A depth-`k` CMUX tree uses exactly `2^k - 1` CMUX gates (`main.tex:221`). -/
theorem cmuxTreeCount_eq (k : ℕ) : cmuxTreeCount k = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cmuxTreeCount, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Correctness and noise bound of `cmuxTree`: evaluating on encrypted bits `bits : Fin k → Bool`
selects `table (bitsToNat bits)` with additive noise at most `k * (2 * dc * N * (B - 1) * E_C)`. -/
theorem cmuxTree_enc {Q T N B dc k E E_C : ℕ} (hB : 0 < B) (hQ : 0 < Q) (hQle : Q ≤ B ^ dc)
    (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) N}
    {p : Fin (2 ^ k) → Negacyclic (ZMod T) N} {e : Fin (2 ^ k) → Negacyclic ℤ N}
    {table : Fin (2 ^ k) → RLWECiphertext Q N}
    {bits : Fin k → Bool} {cs : Fin k → RGSWCiphertext Q N dc}
    {eC₀ eC₁ : Fin k → Fin dc → Negacyclic ℤ N}
    (htable : ∀ idx : Fin (2 ^ k), IsRLWEEnc Q T N z (p idx) (e idx) (table idx))
    (he : ∀ idx : Fin (2 ^ k), PolyNoiseBound (e idx) E)
    (hcs : ∀ i : Fin k,
      IsRGSWEnc Q N B dc z (constPoly N ((bits i).toNat : ZMod Q)) (eC₀ i) (eC₁ i) (cs i))
    (heC₀ : ∀ i j, PolyNoiseBound (eC₀ i j) E_C)
    (heC₁ : ∀ i j, PolyNoiseBound (eC₁ i j) E_C) :
    ∃ eOut : Negacyclic ℤ N,
      IsRLWEEnc Q T N z (p ⟨bitsToNat bits, bitsToNat_lt bits⟩) eOut (cmuxTree B cs table) ∧
      PolyNoiseBound eOut (E + k * (2 * dc * N * (B - 1) * E_C)) := by
  induction k with
  | zero =>
    refine ⟨e ⟨0, by simp⟩, ?_, ?_⟩
    · have h0 : (⟨bitsToNat bits, bitsToNat_lt bits⟩ : Fin (2 ^ 0)) = ⟨0, by simp⟩ := by
        ext; exact bitsToNat_zero bits
      rw [h0]
      exact htable ⟨0, by simp⟩
    · simpa using he ⟨0, by simp⟩
  | succ k ih =>
    let loIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun j =>
      ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩
    let hiIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun j =>
      ⟨j.val + 2 ^ k, by rw [pow_succ, mul_two]; exact Nat.add_lt_add_right j.isLt _⟩
    obtain ⟨eLo, hLo, heLo⟩ := ih (p := fun j => p (loIdx j)) (e := fun j => e (loIdx j))
      (table := fun j => table (loIdx j)) (bits := fun i => bits i.castSucc)
      (fun j => htable (loIdx j)) (fun j => he (loIdx j))
      (fun i => hcs i.castSucc) (fun i => heC₀ i.castSucc) (fun i => heC₁ i.castSucc)
    obtain ⟨eHi, hHi, heHi⟩ := ih (p := fun j => p (hiIdx j)) (e := fun j => e (hiIdx j))
      (table := fun j => table (hiIdx j)) (bits := fun i => bits i.castSucc)
      (fun j => htable (hiIdx j)) (fun j => he (hiIdx j))
      (fun i => hcs i.castSucc) (fun i => heC₀ i.castSucc) (fun i => heC₁ i.castSucc)
    obtain ⟨eOut, hOut, heOut⟩ := cmux_enc_bounded hB hQ hQle hdiv (bits (Fin.last k))
      hLo hHi heLo heHi (hcs (Fin.last k)) (heC₀ (Fin.last k)) (heC₁ (Fin.last k))
    refine ⟨eOut, ?_, ?_⟩
    · have hbits := bitsToNat_succ bits
      have hsel : (if bits (Fin.last k) then
          p (hiIdx ⟨bitsToNat (fun i => bits i.castSucc), bitsToNat_lt _⟩)
        else
          p (loIdx ⟨bitsToNat (fun i => bits i.castSucc), bitsToNat_lt _⟩)) =
          p ⟨bitsToNat bits, bitsToNat_lt bits⟩ := by
        cases h : bits (Fin.last k) <;> simp [loIdx, hiIdx, hbits, h]
      rw [hsel] at hOut
      exact hOut
    · have hEq : E + k * (2 * dc * N * (B - 1) * E_C) + 2 * dc * N * (B - 1) * E_C =
          E + (k + 1) * (2 * dc * N * (B - 1) * E_C) := by ring
      rwa [hEq] at heOut

/-! ### Vertically Packed Homomorphic LUT (Section 2.4.3, `main.tex:221-222`, `286`) -/

/-- Pack a contiguous block of `2^r` evaluations of `f : Fin (2^(r + m)) → ZMod T` into a single
plaintext polynomial of length `N = 2^r` (`main.tex:221`). -/
def packLUTPoly {T : ℕ} (r m : ℕ) (f : Fin (2 ^ (r + m)) → ZMod T) (q : Fin (2 ^ m)) :
    Negacyclic (ZMod T) (2 ^ r) :=
  Negacyclic.ofCoeffs fun t =>
    f ⟨t.val + 2 ^ r * q.val, by
      rw [pow_add]
      have hq : q.val + 1 ≤ 2 ^ m := q.isLt
      calc t.val + 2 ^ r * q.val
          < 2 ^ r + 2 ^ r * q.val := Nat.add_lt_add_right t.isLt _
        _ = 2 ^ r * (q.val + 1) := by ring
        _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_left _ hq⟩

@[simp]
theorem packLUTPoly_coeffs {T : ℕ} (r m : ℕ) (f : Fin (2 ^ (r + m)) → ZMod T) (q : Fin (2 ^ m))
    (t : Fin (2 ^ r)) :
    (packLUTPoly r m f q).coeffs t =
      f ⟨t.val + 2 ^ r * q.val, by
        rw [pow_add]
        have hq : q.val + 1 ≤ 2 ^ m := q.isLt
        calc t.val + 2 ^ r * q.val
            < 2 ^ r + 2 ^ r * q.val := Nat.add_lt_add_right t.isLt _
          _ = 2 ^ r * (q.val + 1) := by ring
          _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_left _ hq⟩ := by
  rfl

/-- Vertically packed homomorphic LUT evaluation (`sec:backgroundsub4sub3`, `main.tex:221-222`):
1. traverse the depth-`m` CMUX tree using the `m` MSBs (`csHigh`) to pick the packed polynomial;
2. apply `r`-bit `blindRotateBits` using the `r` LSBs (`csLow`) to rotate the target slot to `0`;
3. extract slot `0` into an LWE ciphertext via `rlweToLWE`. -/
def verticalPackedLUT {Q dc : ℕ} (B : ℕ) {r m : ℕ}
    (csLow : Fin r → RGSWCiphertext Q (2 ^ r) dc)
    (csHigh : Fin m → RGSWCiphertext Q (2 ^ r) dc)
    (packedTable : Fin (2 ^ m) → RLWECiphertext Q (2 ^ r)) :
    LWECiphertext Q (2 ^ r) :=
  rlweToLWE (Nat.two_pow_pos r) (blindRotateBits B csLow (cmuxTree B csHigh packedTable))

/-- Total CMUX count of `verticalPackedLUT`: `2^m - 1` tree CMUXes plus `r` BlindRotate CMUXes. -/
def verticalPackedLUTCmuxCount (r m : ℕ) : ℕ :=
  cmuxTreeCount m + r

/-- Closed-form CMUX count for vertically packed LUT (`main.tex:221`, `286`): `2^m - 1 + r`. -/
theorem verticalPackedLUTCmuxCount_eq (r m : ℕ) :
    verticalPackedLUTCmuxCount r m = 2 ^ m - 1 + r := by
  rw [verticalPackedLUTCmuxCount, cmuxTreeCount_eq]

/-- Concrete benchmark check (`main.tex:286`): with `18` effective bits (`k_hash = 14` on `32`-bit
elements) and `N = 2048 = 2^11` (`m = 7`, `r = 11`), vertical packing uses `2^7 - 1 + 11 = 138`
CMUX gates and reduces the CMUX-tree table size from `2^32` to `2^7` (factor `2^25`). -/
theorem verticalPackedLUT_benchmark_18_2048 :
    verticalPackedLUTCmuxCount 11 7 = 138 ∧ 2 ^ 7 * 2 ^ 11 = 2 ^ 18 ∧ 2 ^ 7 * 2 ^ 25 = 2 ^ 32 := by
  rw [verticalPackedLUTCmuxCount_eq]
  decide

/-- Encryption correctness and noise bound of `verticalPackedLUT`: produces an LWE encryption of
`f (bitsToNat bitsLow + 2^r * bitsToNat bitsHigh)` under `z.coeffs` with error bounded by
`E + (m + r) * (2 * dc * 2^r * (B - 1) * E_C)`. -/
theorem verticalPackedLUT_enc {Q T B dc r m E E_C : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) (2 ^ r)}
    (f : Fin (2 ^ (r + m)) → ZMod T)
    {e : Fin (2 ^ m) → Negacyclic ℤ (2 ^ r)}
    {packedTable : Fin (2 ^ m) → RLWECiphertext Q (2 ^ r)}
    {bitsLow : Fin r → Bool} {bitsHigh : Fin m → Bool}
    {csLow : Fin r → RGSWCiphertext Q (2 ^ r) dc}
    {csHigh : Fin m → RGSWCiphertext Q (2 ^ r) dc}
    {eLow₀ eLow₁ : Fin r → Fin dc → Negacyclic ℤ (2 ^ r)}
    {eHigh₀ eHigh₁ : Fin m → Fin dc → Negacyclic ℤ (2 ^ r)}
    (htable : ∀ q : Fin (2 ^ m),
      IsRLWEEnc Q T (2 ^ r) z (packLUTPoly r m f q) (e q) (packedTable q))
    (he : ∀ q : Fin (2 ^ m), PolyNoiseBound (e q) E)
    (hLow : ∀ i : Fin r,
      IsRGSWEnc Q (2 ^ r) B dc z (constPoly (2 ^ r) ((bitsLow i).toNat : ZMod Q))
        (eLow₀ i) (eLow₁ i) (csLow i))
    (hHigh : ∀ i : Fin m,
      IsRGSWEnc Q (2 ^ r) B dc z (constPoly (2 ^ r) ((bitsHigh i).toNat : ZMod Q))
        (eHigh₀ i) (eHigh₁ i) (csHigh i))
    (heLow₀ : ∀ i j, PolyNoiseBound (eLow₀ i j) E_C)
    (heLow₁ : ∀ i j, PolyNoiseBound (eLow₁ i j) E_C)
    (heHigh₀ : ∀ i j, PolyNoiseBound (eHigh₀ i j) E_C)
    (heHigh₁ : ∀ i j, PolyNoiseBound (eHigh₁ i j) E_C) :
    ∃ eOut : ℤ,
      IsLWEEnc Q T (2 ^ r) z.coeffs
        (f ⟨bitsToNat bitsLow + 2 ^ r * bitsToNat bitsHigh, by
          rw [pow_add]
          have hhi : bitsToNat bitsHigh + 1 ≤ 2 ^ m := bitsToNat_lt bitsHigh
          calc bitsToNat bitsLow + 2 ^ r * bitsToNat bitsHigh
              < 2 ^ r + 2 ^ r * bitsToNat bitsHigh := Nat.add_lt_add_right (bitsToNat_lt bitsLow) _
            _ = 2 ^ r * (bitsToNat bitsHigh + 1) := by ring
            _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_left _ hhi⟩)
        eOut (verticalPackedLUT B csLow csHigh packedTable) ∧
      |eOut| ≤ ((E + (m + r) * (2 * dc * 2 ^ r * (B - 1) * E_C) : ℕ) : ℤ) := by
  have hN : 0 < 2 ^ r := Nat.two_pow_pos r
  obtain ⟨eTree, hTree, heTree⟩ := cmuxTree_enc hB hQ hQle hdiv htable he hHigh heHigh₀ heHigh₁
  obtain ⟨eRot, hRot, heRot⟩ := blindRotateBits_enc hN hB hQ hQle hdiv hTree heTree hLow
    heLow₀ heLow₁
  have hLWE := isLWEEnc_rlweToLWEAt ⟨0, hN⟩ hRot
  rw [monomialXInv_mul_coeff_zero (bitsToNat_lt bitsLow), packLUTPoly_coeffs] at hLWE
  refine ⟨eRot.coeffs ⟨0, hN⟩, ?_, ?_⟩
  · simpa only [verticalPackedLUT, rlweToLWE_eq] using hLWE
  · have hbound := (polyNoiseBound_iff.mp heRot) ⟨0, hN⟩
    have hEq : E + m * (2 * dc * 2 ^ r * (B - 1) * E_C) + r * (2 * dc * 2 ^ r * (B - 1) * E_C) =
        E + (m + r) * (2 * dc * 2 ^ r * (B - 1) * E_C) := by ring
    rwa [hEq] at hbound

/-- End-to-end decryption correctness for `verticalPackedLUT`: decrypts to
`f (bitsToNat bitsLow + 2^r * bitsToNat bitsHigh)` whenever the noise bound is below `Q / (2T)`. -/
theorem verticalPackedLUT_decrypt {Q T B dc r m E E_C : ℕ} (hT : 0 < T) (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) (hdiv : T ∣ Q) {z : Negacyclic (ZMod Q) (2 ^ r)}
    (f : Fin (2 ^ (r + m)) → ZMod T)
    {e : Fin (2 ^ m) → Negacyclic ℤ (2 ^ r)}
    {packedTable : Fin (2 ^ m) → RLWECiphertext Q (2 ^ r)}
    {bitsLow : Fin r → Bool} {bitsHigh : Fin m → Bool}
    {csLow : Fin r → RGSWCiphertext Q (2 ^ r) dc}
    {csHigh : Fin m → RGSWCiphertext Q (2 ^ r) dc}
    {eLow₀ eLow₁ : Fin r → Fin dc → Negacyclic ℤ (2 ^ r)}
    {eHigh₀ eHigh₁ : Fin m → Fin dc → Negacyclic ℤ (2 ^ r)}
    (htable : ∀ q : Fin (2 ^ m),
      IsRLWEEnc Q T (2 ^ r) z (packLUTPoly r m f q) (e q) (packedTable q))
    (he : ∀ q : Fin (2 ^ m), PolyNoiseBound (e q) E)
    (hLow : ∀ i : Fin r,
      IsRGSWEnc Q (2 ^ r) B dc z (constPoly (2 ^ r) ((bitsLow i).toNat : ZMod Q))
        (eLow₀ i) (eLow₁ i) (csLow i))
    (hHigh : ∀ i : Fin m,
      IsRGSWEnc Q (2 ^ r) B dc z (constPoly (2 ^ r) ((bitsHigh i).toNat : ZMod Q))
        (eHigh₀ i) (eHigh₁ i) (csHigh i))
    (heLow₀ : ∀ i j, PolyNoiseBound (eLow₀ i j) E_C)
    (heLow₁ : ∀ i j, PolyNoiseBound (eLow₁ i j) E_C)
    (heHigh₀ : ∀ i j, PolyNoiseBound (eHigh₀ i j) E_C)
    (heHigh₁ : ∀ i j, PolyNoiseBound (eHigh₁ i j) E_C)
    (hnoise : 2 * T * (E + (m + r) * (2 * dc * 2 ^ r * (B - 1) * E_C)) < Q) :
    lweDecrypt T z.coeffs (verticalPackedLUT B csLow csHigh packedTable) =
      f ⟨bitsToNat bitsLow + 2 ^ r * bitsToNat bitsHigh, by
        rw [pow_add]
        have hhi : bitsToNat bitsHigh + 1 ≤ 2 ^ m := bitsToNat_lt bitsHigh
        calc bitsToNat bitsLow + 2 ^ r * bitsToNat bitsHigh
            < 2 ^ r + 2 ^ r * bitsToNat bitsHigh := Nat.add_lt_add_right (bitsToNat_lt bitsLow) _
          _ = 2 ^ r * (bitsToNat bitsHigh + 1) := by ring
          _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_left _ hhi⟩ := by
  obtain ⟨eOut, hEnc, hBnd⟩ := verticalPackedLUT_enc hB hQ hQle hdiv f htable he hLow hHigh
    heLow₀ heLow₁ heHigh₀ heHigh₁
  apply lweDecrypt_eq_of_isLWEEnc hT hQ hdiv hEnc
  have hQlt : (2 * (T : ℤ)) * ((E + (m + r) * (2 * dc * 2 ^ r * (B - 1) * E_C) : ℕ) : ℤ) < Q := by
    exact_mod_cast hnoise
  have hTnonneg : (0 : ℤ) ≤ 2 * (T : ℤ) := by positivity
  calc 2 * (T : ℤ) * |eOut|
      ≤ 2 * (T : ℤ) * ((E + (m + r) * (2 * dc * 2 ^ r * (B - 1) * E_C) : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left hBnd hTnonneg
    _ < Q := hQlt

/-! ### Galois substitution `X ↦ X^k` and RLWE Substitution (Section 3.2) -/

/-- Expansion of any element of `Negacyclic R N` as a sum of monomials `∑ i, p[i] · X^i`. -/
theorem negacyclic_eq_sum_monomialX {R : Type*} [CommRing R] {N : ℕ} (p : Negacyclic R N) :
    p = ∑ i : Fin N, constPoly N (p.coeffs i) * monomialX R N i.val := by
  ext j
  rw [Negacyclic.coeffs_sum, Finset.sum_apply, Fintype.sum_eq_single j]
  · rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      monomialX_coeffs, Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt j.isLt, pow_zero]
    simp
  · intro i hi
    rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      monomialX_coeffs, Nat.mod_eq_of_lt i.isLt]
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
    simp [hne]

/-- Polynomial Galois substitution `p(X) ↦ p(X^k) = ∑ i, p[i] · (X^i)^k` in `Negacyclic R N`
(`sec:PSIsub2`, `main.tex:271`). -/
def galoisSub {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (p : Negacyclic R N) : Negacyclic R N :=
  ∑ i : Fin N, constPoly N (p.coeffs i) * monomialX R N (i.val * k)

/-- Explicit sum formula for `galoisSub`. -/
theorem galoisSub_eq {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (p : Negacyclic R N) :
    galoisSub k p = ∑ i : Fin N, constPoly N (p.coeffs i) * monomialX R N (i.val * k) := by
  rfl

@[simp]
theorem galoisSub_zero {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) :
    galoisSub k (0 : Negacyclic R N) = 0 := by
  simp [galoisSub]

@[simp]
theorem galoisSub_add {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (a b : Negacyclic R N) :
    galoisSub k (a + b) = galoisSub k a + galoisSub k b := by
  simp only [galoisSub, Negacyclic.coeffs_add, Pi.add_apply, constPoly_add, add_mul,
    Finset.sum_add_distrib]

@[simp]
theorem galoisSub_neg {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (a : Negacyclic R N) :
    galoisSub k (-a) = -galoisSub k a := by
  simp only [galoisSub, Negacyclic.coeffs_neg, Pi.neg_apply, constPoly_neg, neg_mul,
    Finset.sum_neg_distrib]

@[simp]
theorem galoisSub_sub {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (a b : Negacyclic R N) :
    galoisSub k (a - b) = galoisSub k a - galoisSub k b := by
  rw [sub_eq_add_neg, galoisSub_add, galoisSub_neg, ← sub_eq_add_neg]

/-- `galoisSub k` distributes over finite sums. -/
theorem galoisSub_sum {R : Type*} [CommRing R] {N : ℕ} {ι : Type*} (k : ℕ) (s : Finset ι)
    (f : ι → Negacyclic R N) :
    galoisSub k (∑ i ∈ s, f i) = ∑ i ∈ s, galoisSub k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- `galoisSub k` commutes with `constPoly N c` multiplication. -/
theorem galoisSub_constPoly_mul {R : Type*} [CommRing R] {N : ℕ} (k : ℕ) (c : R)
    (p : Negacyclic R N) :
    galoisSub k (constPoly N c * p) = constPoly N c * galoisSub k p := by
  simp only [galoisSub, constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← constPoly_mul_eq_smul, ← constPoly_mul_eq_smul, ← constPoly_mul_eq_smul, constPoly_mul,
    mul_assoc]

/-- `galoisSub k` fixes constant polynomials for `0 < N`. -/
theorem galoisSub_constPoly {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) (k : ℕ) (c : R) :
    galoisSub k (constPoly N c) = constPoly N c := by
  rw [galoisSub, Fintype.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp [monomialX_zero]
  · intro i hi
    have hne : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]

/-- `galoisSub k` maps `X^j` to `X^(j * k)` whenever `k` is odd (`0 < N`). -/
theorem galoisSub_monomialX {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : Odd k)
    (j : ℕ) :
    galoisSub k (monomialX R N j) = monomialX R N (j * k) := by
  have hlt : j % N < N := Nat.mod_lt j hN
  rw [galoisSub, Fintype.sum_eq_single (⟨j % N, hlt⟩ : Fin N)]
  · simp only [monomialX_coeffs, ↓reduceIte]
    have hj := (Nat.mod_add_div j N).symm
    have hmul : j * k = (j % N) * k + N * ((j / N) * k) := by
      conv_lhs => rw [hj]
      ring
    rw [hmul]
    have hpow : ∀ q : ℕ, monomialX R N ((j % N) * k + N * q) =
        constPoly N ((-1 : R) ^ q) * monomialX R N ((j % N) * k) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (j % N) * k + N * (q + 1) = ((j % N) * k + N * q) + N by ring,
          monomialX_add_N hN, ih, pow_succ, mul_neg, mul_one, constPoly_neg, neg_mul]
    rw [hpow ((j / N) * k), mul_comm (j / N) k, pow_mul, hk.neg_one_pow]
  · intro i hi
    have hne : (i : ℕ) ≠ j % N := fun h => hi (Fin.ext h)
    simp [hne]

/-- For odd `k` and `0 < N`, `galoisSub k` is multiplicative on `Negacyclic R N`. -/
theorem galoisSub_mul {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : Odd k)
    (a b : Negacyclic R N) :
    galoisSub k (a * b) = galoisSub k a * galoisSub k b := by
  conv_lhs => rw [negacyclic_eq_sum_monomialX a, negacyclic_eq_sum_monomialX b]
  rw [Finset.sum_mul, galoisSub_sum]
  simp_rw [Finset.mul_sum, galoisSub_sum]
  rw [galoisSub_eq, galoisSub_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : constPoly N (a.coeffs i) * monomialX R N i.val *
      (constPoly N (b.coeffs j) * monomialX R N j.val) =
      constPoly N (a.coeffs i * b.coeffs j) * monomialX R N (i.val + j.val) := by
    rw [constPoly_mul, monomialX_add hN]
    ring
  rw [h1, galoisSub_constPoly_mul, galoisSub_monomialX hN hk, add_mul, monomialX_add hN,
    constPoly_mul]
  ring

/-- `galoisSub k` commutes with integer-to-`ZMod Q` reduction `negacyclicIntCast`. -/
theorem galoisSub_negacyclicIntCast (Q N k : ℕ) (p : Negacyclic ℤ N) :
    galoisSub k (negacyclicIntCast Q N p) = negacyclicIntCast Q N (galoisSub k p) := by
  simp only [galoisSub, map_sum, map_mul, negacyclicIntCast_coeffs, negacyclicIntCast_constPoly,
    negacyclicIntCast_monomialX]

/-- When `gcd(k, N) = 1`, `galoisSub k` permutes coefficients up to sign, preserving the
infinity-norm noise bound `|e|_∞ ≤ E`. -/
theorem galoisSub_polyNoiseBound {N k E : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N)
    {e : Negacyclic ℤ N} (he : PolyNoiseBound e E) :
    PolyNoiseBound (galoisSub k e) E := by
  have : NeZero N := ⟨hN.ne'⟩
  have hunit : IsUnit (k : ZMod N) := (ZMod.isUnit_iff_coprime k N).mpr hcop
  have hinj : ∀ i₁ i₂ : Fin N, (i₁.val * k) % N = (i₂.val * k) % N → i₁ = i₂ := by
    intro i₁ i₂ hmod
    have hcast : ((i₁.val * k : ℕ) : ZMod N) = ((i₂.val * k : ℕ) : ZMod N) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hmod
    simp only [Nat.cast_mul] at hcast
    have hi : (i₁.val : ZMod N) = (i₂.val : ZMod N) := hunit.mul_right_cancel hcast
    rw [ZMod.natCast_eq_natCast_iff] at hi
    change i₁.val % N = i₂.val % N at hi
    rw [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hi
    exact Fin.ext hi
  rw [polyNoiseBound_iff]
  intro j
  rw [galoisSub, Negacyclic.coeffs_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin N,
      (constPoly N (e.coeffs i) * monomialX ℤ N (i.val * k)).coeffs j =
        if j.val = (i.val * k) % N then e.coeffs i * (-1 : ℤ) ^ (i.val * k / N) else 0 := by
    intro i
    rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      monomialX_coeffs]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hex : ∃ i₀ : Fin N, j.val = (i₀.val * k) % N
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Fintype.sum_eq_single i₀]
    · rw [ite_eq_left hi₀, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact (polyNoiseBound_iff.mp he) i₀
    · intro i hi
      have hne : j.val ≠ (i.val * k) % N := fun h => hi (hinj i i₀ (h.symm.trans hi₀))
      rw [ite_eq_right hne]
  · push Not at hex
    rw [Fintype.sum_eq_zero]
    · simp
    · intro i
      exact ite_eq_right (hex i)

/-- RLWE Substitution (`sec:PSIsub2`, `main.tex:271`): applies `galoisSub k` to both ciphertext
polynomials to obtain an encryption under `z(X^k)`, then key-switches back to secret `z`. -/
def rlweSubstitute {Q N dc : ℕ} (B_KS k : ℕ) (ksk : RLWEKeySwitchKey Q N dc)
    (ct : RLWECiphertext Q N) : RLWECiphertext Q N :=
  rlweKeySwitch B_KS ksk ⟨galoisSub k ct.a, galoisSub k ct.b⟩

/-- Correctness and noise bound for `rlweSubstitute` (`sec:PSIsub2`, `main.tex:271`):
maps `RLWE_z(m)` to `RLWE_z(m(X^k))` with additive key-switch noise `dc * N * (B_KS - 1) * E_KS`. -/
theorem rlweSubstitute_encRaw {Q N B_KS dc k E E_KS : ℕ} (hN : 0 < N) (hk : Odd k)
    (hcop : Nat.Coprime k N) (hB : 0 < B_KS) (hQ : 0 < Q) (hQle : Q ≤ B_KS ^ dc)
    {z m : Negacyclic (ZMod Q) N} {e : Negacyclic ℤ N} {eKS : Fin dc → Negacyclic ℤ N}
    {ksk : RLWEKeySwitchKey Q N dc} {ct : RLWECiphertext Q N}
    (hct : IsRLWEEncRaw Q N z m e ct) (he : PolyNoiseBound e E)
    (hksk : IsRLWEKeySwitchKey Q N B_KS dc (galoisSub k z) z eKS ksk)
    (heKS : ∀ j, PolyNoiseBound (eKS j) E_KS) :
    ∃ e' : Negacyclic ℤ N,
      IsRLWEEncRaw Q N z (galoisSub k m) e' (rlweSubstitute B_KS k ksk ct) ∧
      PolyNoiseBound e' (E + dc * N * (B_KS - 1) * E_KS) := by
  have hsub : IsRLWEEncRaw Q N (galoisSub k z) (galoisSub k m) (galoisSub k e)
      ⟨galoisSub k ct.a, galoisSub k ct.b⟩ := by
    rw [isRLWEEncRaw_iff, rlwePhase_eq, ← galoisSub_mul hN hk, ← galoisSub_sub, ← rlwePhase_eq,
      (isRLWEEncRaw_iff ..).mp hct, galoisSub_add, galoisSub_negacyclicIntCast]
  have heSub : PolyNoiseBound (galoisSub k e) E := galoisSub_polyNoiseBound hN hcop he
  exact rlweKeySwitch_encRaw hB hQ hQle hsub heSub hksk heKS

/-! ### Even/Odd Extraction and Recursive RLWE Expansion (Appendix B, `eq:RLWEsubseven`) -/

/-- For `N` even (in particular `N = 2^ℓ`, `ℓ ≥ 1`), `galoisSub (N + 1)` flips the sign of odd
coefficients: `(galoisSub (N + 1) p)[i] = (-1)^i · p[i]` (`main.tex:589`). -/
theorem galoisSub_N_add_one_coeffs {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : Negacyclic R N) (i : Fin N) :
    (galoisSub (N + 1) p).coeffs i = (-1 : R) ^ i.val * p.coeffs i := by
  rw [galoisSub, Negacyclic.coeffs_sum, Finset.sum_apply, Fintype.sum_eq_single i]
  · rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      monomialX_coeffs]
    have hmul : i.val * (N + 1) = i.val + i.val * N := by ring
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt,
      Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt i.isLt, zero_add]
    simp [mul_comm]
  · intro j hj
    rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      monomialX_coeffs]
    have hmul : j.val * (N + 1) = j.val + j.val * N := by ring
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [hne]

/-- Even-index extraction (`eq:RLWEsubseven`, `main.tex:592`): `p(X) + p(X^(N+1))` has coefficient
`2 · p[i]` at even `i` and `0` at odd `i`. -/
theorem galoisSub_N_add_one_extract_even {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : Negacyclic R N) (i : Fin N) :
    (p + galoisSub (N + 1) p).coeffs i = if Even i.val then 2 * p.coeffs i else 0 := by
  rw [Negacyclic.coeffs_add, Pi.add_apply, galoisSub_N_add_one_coeffs hN]
  split_ifs with heven
  · rw [heven.neg_one_pow, one_mul, two_mul]
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp heven
    rw [hodd.neg_one_pow, neg_one_mul, add_neg_cancel]

/-- Odd-index extraction (`eq:RLWEsubseven`, `main.tex:593`): `p(X) - p(X^(N+1))` has coefficient
`2 · p[i]` at odd `i` and `0` at even `i`. -/
theorem galoisSub_N_add_one_extract_odd {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : Negacyclic R N) (i : Fin N) :
    (p - galoisSub (N + 1) p).coeffs i = if Odd i.val then 2 * p.coeffs i else 0 := by
  rw [Negacyclic.coeffs_sub, Pi.sub_apply, galoisSub_N_add_one_coeffs hN]
  split_ifs with hodd
  · rw [hodd.neg_one_pow, neg_one_mul, sub_neg_eq_add, two_mul]
  · have heven : Even i.val := Nat.not_odd_iff_even.mp hodd
    rw [heven.neg_one_pow, one_mul, sub_self]

/-- Recursive stage-`s` helper for RLWE expansion (`sec:appRLWEexpan`, `main.tex:598`): for
`N = 2^ℓ` and `s ≤ ℓ`, expands one RLWE ciphertext into `2^s` ciphertexts using substitution
exponents `k_s = N / 2^s + 1 = 2^(ℓ - s) + 1`. -/
def rlweExpandAux {Q dc ℓ : ℕ} (B_KS : ℕ) (ksks : Fin ℓ → RLWEKeySwitchKey Q (2 ^ ℓ) dc)
    (ct : RLWECiphertext Q (2 ^ ℓ)) :
    ∀ (s : ℕ), s ≤ ℓ → Fin (2 ^ s) → RLWECiphertext Q (2 ^ ℓ)
  | 0, _, _ => ct
  | s + 1, hs, idx =>
    let prev := rlweExpandAux B_KS ksks ct s (Nat.le_of_succ_le hs)
    let ks := 2 ^ (ℓ - s) + 1
    let ksk := ksks ⟨s, hs⟩
    if h : idx.val < 2 ^ s then
      let c := prev ⟨idx.val, h⟩
      c + rlweSubstitute B_KS ks ksk c
    else
      let c := prev ⟨idx.val - 2 ^ s, by
        have hlt : idx.val < 2 * 2 ^ s := lt_of_lt_of_eq idx.isLt (pow_succ' 2 s)
        omega⟩
      monomialXInv (ZMod Q) (2 ^ ℓ) (2 ^ s) • (c - rlweSubstitute B_KS ks ksk c)

/-- Full RLWE Expansion (`sec:PSIsub2`, `sec:appRLWEexpan`, `main.tex:273`, `598`): expands an RLWE
encryption of `∑ m[i] X^i` into `N = 2^ℓ` separate RLWE ciphertexts encrypting `N · m[i]`. -/
def rlweExpand {Q dc ℓ : ℕ} (B_KS : ℕ) (ksks : Fin ℓ → RLWEKeySwitchKey Q (2 ^ ℓ) dc)
    (ct : RLWECiphertext Q (2 ^ ℓ)) : Fin (2 ^ ℓ) → RLWECiphertext Q (2 ^ ℓ) :=
  rlweExpandAux B_KS ksks ct ℓ le_rfl

private theorem expand_idx_lt {ℓ s : ℕ} (hs : s ≤ ℓ) {r j : ℕ} (hr : r < 2 ^ s)
    (hj : j < 2 ^ (ℓ - s)) :
    r + 2 ^ s * j < 2 ^ ℓ := by
  have hpow : 2 ^ s * 2 ^ (ℓ - s) = 2 ^ ℓ := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have hj1 : j + 1 ≤ 2 ^ (ℓ - s) := hj
  calc r + 2 ^ s * j
      < 2 ^ s + 2 ^ s * j := Nat.add_lt_add_right hr _
    _ = 2 ^ s * (j + 1) := by ring
    _ ≤ 2 ^ s * 2 ^ (ℓ - s) := Nat.mul_le_mul_left _ hj1
    _ = 2 ^ ℓ := hpow

/-- Target intermediate polynomial at stage `s ≤ ℓ` and branch `r : Fin (2^s)` of RLWE expansion:
`2^s · ∑_{j < 2^(ℓ - s)} m[r + 2^s · j] · X^(2^s · j)`. -/
def expandStagePoly {R : Type*} [CommRing R] {ℓ : ℕ} (m : Negacyclic R (2 ^ ℓ))
    (s : ℕ) (hs : s ≤ ℓ) (r : Fin (2 ^ s)) : Negacyclic R (2 ^ ℓ) :=
  ∑ j : Fin (2 ^ (ℓ - s)),
    constPoly (2 ^ ℓ) ((2 ^ s : ℕ) * m.coeffs ⟨r.val + 2 ^ s * j.val,
      expand_idx_lt hs r.isLt j.isLt⟩) *
    monomialX R (2 ^ ℓ) (2 ^ s * j.val)

private theorem galoisSub_expandStagePoly {R : Type*} [CommRing R] {ℓ s : ℕ} (hs : s < ℓ)
    (m : Negacyclic R (2 ^ ℓ)) (r : Fin (2 ^ s)) :
    galoisSub (2 ^ (ℓ - s) + 1) (expandStagePoly m s (Nat.le_of_lt hs) r) =
      ∑ j : Fin (2 ^ (ℓ - s)),
        constPoly (2 ^ ℓ) (((-1 : R) ^ j.val) *
          ((2 ^ s : ℕ) * m.coeffs ⟨r.val + 2 ^ s * j.val,
            expand_idx_lt (Nat.le_of_lt hs) r.isLt j.isLt⟩)) *
        monomialX R (2 ^ ℓ) (2 ^ s * j.val) := by
  have hN : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  have hodd : Odd (2 ^ (ℓ - s) + 1) := by
    obtain ⟨d, hd⟩ : ∃ d, ℓ - s = d + 1 := ⟨ℓ - s - 1, by omega⟩
    rw [hd, pow_succ']
    exact ⟨2 ^ d, rfl⟩
  rw [expandStagePoly, galoisSub_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [galoisSub_constPoly_mul, galoisSub_monomialX hN hodd]
  have hpow : 2 ^ s * 2 ^ (ℓ - s) = 2 ^ ℓ := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs)]
  have hexp : 2 ^ s * j.val * (2 ^ (ℓ - s) + 1) = 2 ^ s * j.val + 2 ^ ℓ * j.val := by
    calc 2 ^ s * j.val * (2 ^ (ℓ - s) + 1)
        = 2 ^ s * j.val + (2 ^ s * 2 ^ (ℓ - s)) * j.val := by ring
      _ = 2 ^ s * j.val + 2 ^ ℓ * j.val := by rw [hpow]
  rw [hexp]
  have hneg : ∀ q : ℕ, monomialX R (2 ^ ℓ) (2 ^ s * j.val + 2 ^ ℓ * q) =
      constPoly (2 ^ ℓ) ((-1 : R) ^ q) * monomialX R (2 ^ ℓ) (2 ^ s * j.val) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 ^ s * j.val + 2 ^ ℓ * (q + 1) = (2 ^ s * j.val + 2 ^ ℓ * q) + 2 ^ ℓ by ring,
        monomialX_add_N hN, ih, pow_succ, mul_neg, mul_one, constPoly_neg, neg_mul]
  rw [hneg j.val, ← mul_assoc, ← constPoly_mul]
  congr 2
  ring

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ j : Fin (2 * n), f j =
      (∑ j : Fin n, f ⟨2 * j.val, by omega⟩) + (∑ j : Fin n, f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := fun x => match x with
        | Sum.inl j => ⟨2 * j.val, by omega⟩
        | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
      invFun := fun j =>
        if h : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
        else Sum.inr ⟨j.val / 2, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j => simp
        | inr j => simp [show (2 * j.val + 1) / 2 = j.val by omega]
      right_inv := fun j => by
        by_cases h : j.val % 2 = 0
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem expandStagePoly_add_step {R : Type*} [CommRing R] {ℓ s : ℕ} (hs : s < ℓ)
    (m : Negacyclic R (2 ^ ℓ)) (r : Fin (2 ^ s)) :
    expandStagePoly m s (Nat.le_of_lt hs) r +
        galoisSub (2 ^ (ℓ - s) + 1) (expandStagePoly m s (Nat.le_of_lt hs) r) =
      expandStagePoly m (s + 1) hs ⟨r.val, lt_trans r.isLt
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self s))⟩ := by
  rw [galoisSub_expandStagePoly hs, expandStagePoly, ← Finset.sum_add_distrib]
  have hpow : ℓ - s = (ℓ - (s + 1)) + 1 := by omega
  have h2 : 2 ^ (ℓ - s) = 2 * 2 ^ (ℓ - (s + 1)) := by rw [hpow, pow_succ']
  let e : Fin (2 ^ (ℓ - s)) ≃ Fin (2 * 2 ^ (ℓ - (s + 1))) := finCongr h2
  rw [← e.symm.sum_comp, sum_fin_two_mul]
  simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
  have hodd_zero :
      ∑ j : Fin (2 ^ (ℓ - (s + 1))),
        (constPoly (2 ^ ℓ) ((2 ^ s : ℕ) * m.coeffs ⟨r.val + 2 ^ s * (2 * j.val + 1),
          expand_idx_lt (Nat.le_of_lt hs) r.isLt (by rw [h2]; omega)⟩) *
          monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val + 1)) +
        constPoly (2 ^ ℓ) (((-1 : R) ^ (2 * j.val + 1)) *
          ((2 ^ s : ℕ) * m.coeffs ⟨r.val + 2 ^ s * (2 * j.val + 1),
            expand_idx_lt (Nat.le_of_lt hs) r.isLt (by rw [h2]; omega)⟩)) *
          monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hodd : Odd (2 * j.val + 1) := ⟨j.val, rfl⟩
    rw [hodd.neg_one_pow, neg_one_mul, constPoly_neg, neg_mul, add_neg_cancel]
  rw [hodd_zero, add_zero, expandStagePoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  have heven : (-1 : R) ^ (2 * j.val) = 1 := (even_two_mul j.val).neg_one_pow
  rw [heven, one_mul, ← add_mul, ← constPoly_add, ← two_mul]
  congr 1
  · congr 1
    have h2s : (2 : R) * (2 ^ s : ℕ) = (2 ^ (s + 1) : ℕ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_assoc, h2s]
    congr 2
    ext
    dsimp
    rw [pow_succ']
    ring
  · congr 1
    rw [pow_succ']
    ring

private theorem expandStagePoly_sub_step {R : Type*} [CommRing R] {ℓ s : ℕ} (hs : s < ℓ)
    (m : Negacyclic R (2 ^ ℓ)) (r : Fin (2 ^ s)) :
    monomialXInv R (2 ^ ℓ) (2 ^ s) *
      (expandStagePoly m s (Nat.le_of_lt hs) r -
        galoisSub (2 ^ (ℓ - s) + 1) (expandStagePoly m s (Nat.le_of_lt hs) r)) =
      expandStagePoly m (s + 1) hs ⟨r.val + 2 ^ s, by
        rw [pow_succ, mul_two]; exact Nat.add_lt_add_right r.isLt _⟩ := by
  have hN : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  rw [galoisSub_expandStagePoly hs, expandStagePoly, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hpow : ℓ - s = (ℓ - (s + 1)) + 1 := by omega
  have h2 : 2 ^ (ℓ - s) = 2 * 2 ^ (ℓ - (s + 1)) := by rw [hpow, pow_succ']
  let e : Fin (2 ^ (ℓ - s)) ≃ Fin (2 * 2 ^ (ℓ - (s + 1))) := finCongr h2
  rw [← e.symm.sum_comp, sum_fin_two_mul]
  simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
  have heven_zero :
      ∑ j : Fin (2 ^ (ℓ - (s + 1))),
        monomialXInv R (2 ^ ℓ) (2 ^ s) *
          (constPoly (2 ^ ℓ) ((2 ^ s : ℕ) * m.coeffs ⟨r.val + 2 ^ s * (2 * j.val),
            expand_idx_lt (Nat.le_of_lt hs) r.isLt (by rw [h2]; omega)⟩) *
            monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val)) -
          constPoly (2 ^ ℓ) (((-1 : R) ^ (2 * j.val)) *
            ((2 ^ s : ℕ) * m.coeffs ⟨r.val + 2 ^ s * (2 * j.val),
              expand_idx_lt (Nat.le_of_lt hs) r.isLt (by rw [h2]; omega)⟩)) *
            monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [(even_two_mul j.val).neg_one_pow, one_mul, sub_self, mul_zero]
  rw [heven_zero, zero_add, expandStagePoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hodd : Odd (2 * j.val + 1) := ⟨j.val, rfl⟩
  rw [hodd.neg_one_pow, neg_one_mul, constPoly_neg, neg_mul, sub_neg_eq_add, ← add_mul,
    ← constPoly_add, ← two_mul]
  have hshift : monomialXInv R (2 ^ ℓ) (2 ^ s) * monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val + 1)) =
      monomialX R (2 ^ ℓ) (2 ^ (s + 1) * j.val) := by
    rw [show 2 ^ s * (2 * j.val + 1) = 2 ^ s + 2 ^ (s + 1) * j.val by rw [pow_succ']; ring,
      monomialX_add hN, ← mul_assoc, monomialXInv_mul_monomialX hN, one_mul]
  calc monomialXInv R (2 ^ ℓ) (2 ^ s) *
        (constPoly (2 ^ ℓ) (2 * ((2 ^ s : ℕ) * m.coeffs _)) *
          monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val + 1)))
      = constPoly (2 ^ ℓ) (2 * ((2 ^ s : ℕ) * m.coeffs _)) *
          (monomialXInv R (2 ^ ℓ) (2 ^ s) * monomialX R (2 ^ ℓ) (2 ^ s * (2 * j.val + 1))) := by
          ring
    _ = constPoly (2 ^ ℓ) ((2 ^ (s + 1) : ℕ) * m.coeffs _) *
          monomialX R (2 ^ ℓ) (2 ^ (s + 1) * j.val) := by
          rw [hshift]
          congr 2
          have h2s : (2 : R) * (2 ^ s : ℕ) = (2 ^ (s + 1) : ℕ) := by
            rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
          rw [← mul_assoc, h2s]
          congr 2
          ext
          dsimp
          rw [pow_succ']
          ring

/-- Stage-`s` inductive invariant for `rlweExpandAux`: for every `s ≤ ℓ` and `r : Fin (2^s)`,
`rlweExpandAux B_KS ksks ct s hs r` is an `IsRLWEEncRaw` encryption of `expandStagePoly m s hs r`
with noise bound `2^s * E + (2^s - 1) * (dc * 2^ℓ * (B_KS - 1) * E_KS)`. -/
theorem rlweExpandAux_encRaw {Q B_KS dc ℓ E E_KS : ℕ} (hB : 0 < B_KS) (hQ : 0 < Q)
    (hQle : Q ≤ B_KS ^ dc) {z m : Negacyclic (ZMod Q) (2 ^ ℓ)}
    {e : Negacyclic ℤ (2 ^ ℓ)} {ct : RLWECiphertext Q (2 ^ ℓ)}
    {ksks : Fin ℓ → RLWEKeySwitchKey Q (2 ^ ℓ) dc}
    {eKS : Fin ℓ → Fin dc → Negacyclic ℤ (2 ^ ℓ)}
    (hct : IsRLWEEncRaw Q (2 ^ ℓ) z m e ct) (he : PolyNoiseBound e E)
    (hksks : ∀ s : Fin ℓ,
      IsRLWEKeySwitchKey Q (2 ^ ℓ) B_KS dc (galoisSub (2 ^ (ℓ - s.val) + 1) z) z (eKS s) (ksks s))
    (heKS : ∀ s j, PolyNoiseBound (eKS s j) E_KS)
    (s : ℕ) (hs : s ≤ ℓ) (r : Fin (2 ^ s)) :
    ∃ eOut : Negacyclic ℤ (2 ^ ℓ),
      IsRLWEEncRaw Q (2 ^ ℓ) z (expandStagePoly m s hs r) eOut
        (rlweExpandAux B_KS ksks ct s hs r) ∧
      PolyNoiseBound eOut
        (2 ^ s * E + (2 ^ s - 1) * (dc * 2 ^ ℓ * (B_KS - 1) * E_KS)) := by
  have hN : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  induction s with
  | zero =>
    refine ⟨e, ?_, ?_⟩
    · have h0 : expandStagePoly m 0 hs r = m := by
        have hr0 : r.val = 0 := by omega
        conv_rhs => rw [negacyclic_eq_sum_monomialX m]
        simp only [expandStagePoly, pow_zero, Nat.cast_one, one_mul, hr0, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
      rw [h0]
      exact hct
    · simpa using he
  | succ s ih =>
    have hsLt : s < ℓ := hs
    have hodd : Odd (2 ^ (ℓ - s) + 1) := by
      obtain ⟨d, hd⟩ : ∃ d, ℓ - s = d + 1 := ⟨ℓ - s - 1, by omega⟩
      rw [hd, pow_succ']
      exact ⟨2 ^ d, rfl⟩
    have hcop : Nat.Coprime (2 ^ (ℓ - s) + 1) (2 ^ ℓ) :=
      (Nat.coprime_two_right.mpr hodd).pow_right ℓ
    let K := dc * 2 ^ ℓ * (B_KS - 1) * E_KS
    have hNoiseEq :
        2 ^ s * E + (2 ^ s - 1) * K + (2 ^ s * E + (2 ^ s - 1) * K + K) =
          2 ^ (s + 1) * E + (2 ^ (s + 1) - 1) * K := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ, mul_two]
      zify [h1, show 1 ≤ 2 ^ s + 2 ^ s by omega]
      ring
    by_cases hr : r.val < 2 ^ s
    · let r' : Fin (2 ^ s) := ⟨r.val, hr⟩
      obtain ⟨ePrev, hPrev, hePrev⟩ := ih (Nat.le_of_lt hsLt) r'
      obtain ⟨eSub, hSub, heSub⟩ := rlweSubstitute_encRaw hN hodd hcop hB hQ hQle hPrev hePrev
        (hksks ⟨s, hsLt⟩) (heKS ⟨s, hsLt⟩)
      refine ⟨ePrev + eSub, ?_, ?_⟩
      · have hrEq : (⟨r'.val, lt_trans r'.isLt
            (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self s))⟩ : Fin (2 ^ (s + 1))) = r :=
          Fin.ext rfl
        rw [rlweExpandAux, dite_eq_left hr, isRLWEEncRaw_iff, rlwePhase_add,
          (isRLWEEncRaw_iff ..).mp hPrev, (isRLWEEncRaw_iff ..).mp hSub, map_add, ← hrEq,
          ← expandStagePoly_add_step hsLt m r']
        ring
      · have hcomb := polyNoiseBound_add hePrev heSub
        rwa [hNoiseEq] at hcomb
    · have hr_lt : r.val < 2 * 2 ^ s := lt_of_lt_of_eq r.isLt (pow_succ' 2 s)
      let r' : Fin (2 ^ s) := ⟨r.val - 2 ^ s, by omega⟩
      obtain ⟨ePrev, hPrev, hePrev⟩ := ih (Nat.le_of_lt hsLt) r'
      obtain ⟨eSub, hSub, heSub⟩ := rlweSubstitute_encRaw hN hodd hcop hB hQ hQle hPrev hePrev
        (hksks ⟨s, hsLt⟩) (heKS ⟨s, hsLt⟩)
      refine ⟨monomialXInv ℤ (2 ^ ℓ) (2 ^ s) * (ePrev - eSub), ?_, ?_⟩
      · have hrEq : (⟨r'.val + 2 ^ s, by
            rw [pow_succ, mul_two]
            exact Nat.add_lt_add_right r'.isLt _⟩ : Fin (2 ^ (s + 1))) = r := by
          ext; dsimp [r']; omega
        rw [rlweExpandAux, dite_eq_right hr, isRLWEEncRaw_iff, rlwePhase_smul, rlwePhase_sub,
          (isRLWEEncRaw_iff ..).mp hPrev, (isRLWEEncRaw_iff ..).mp hSub, map_mul, map_sub,
          negacyclicIntCast_monomialXInv, ← hrEq, ← expandStagePoly_sub_step hsLt m r']
        ring
      · have hcomb := polyNoiseBound_monomialXInv_mul hN (2 ^ s) (polyNoiseBound_sub hePrev heSub)
        rwa [hNoiseEq] at hcomb

/-- Full **RLWE Expansion Theorem** (`sec:PSIsub2`, `sec:appRLWEexpan`, `main.tex:598`):
expanding an RLWE ciphertext encrypting `m(X) = ∑ m[i] X^i` produces `N = 2^ℓ` RLWE ciphertexts
where the `i`-th ciphertext encrypts the constant polynomial `N · m[i]` with noise bounded by
`N · E + (N - 1) · dc · N · (B_KS - 1) · E_KS`. -/
theorem rlweExpand_encRaw {Q B_KS dc ℓ E E_KS : ℕ} (hB : 0 < B_KS) (hQ : 0 < Q)
    (hQle : Q ≤ B_KS ^ dc) {z m : Negacyclic (ZMod Q) (2 ^ ℓ)}
    {e : Negacyclic ℤ (2 ^ ℓ)} {ct : RLWECiphertext Q (2 ^ ℓ)}
    {ksks : Fin ℓ → RLWEKeySwitchKey Q (2 ^ ℓ) dc}
    {eKS : Fin ℓ → Fin dc → Negacyclic ℤ (2 ^ ℓ)}
    (hct : IsRLWEEncRaw Q (2 ^ ℓ) z m e ct) (he : PolyNoiseBound e E)
    (hksks : ∀ s : Fin ℓ,
      IsRLWEKeySwitchKey Q (2 ^ ℓ) B_KS dc (galoisSub (2 ^ (ℓ - s.val) + 1) z) z (eKS s) (ksks s))
    (heKS : ∀ s j, PolyNoiseBound (eKS s j) E_KS)
    (i : Fin (2 ^ ℓ)) :
    ∃ eOut : Negacyclic ℤ (2 ^ ℓ),
      IsRLWEEncRaw Q (2 ^ ℓ) z (constPoly (2 ^ ℓ) ((2 ^ ℓ : ZMod Q) * m.coeffs i)) eOut
        (rlweExpand B_KS ksks ct i) ∧
      PolyNoiseBound eOut
        (2 ^ ℓ * E + (2 ^ ℓ - 1) * (dc * 2 ^ ℓ * (B_KS - 1) * E_KS)) := by
  obtain ⟨eOut, hEnc, hBnd⟩ := rlweExpandAux_encRaw hB hQ hQle hct he hksks heKS ℓ le_rfl i
  refine ⟨eOut, ?_, hBnd⟩
  have hlast : expandStagePoly m ℓ le_rfl i =
      constPoly (2 ^ ℓ) ((2 ^ ℓ : ZMod Q) * m.coeffs i) := by
    rw [expandStagePoly, Fintype.sum_eq_single (⟨0, by simp⟩ : Fin (2 ^ (ℓ - ℓ)))]
    · simp [monomialX_zero]
    · intro j hj
      have hlt : j.val < 1 := lt_of_lt_of_eq j.isLt (by rw [Nat.sub_self, pow_zero])
      exact absurd (Fin.ext (by dsimp; omega)) hj
  rwa [hlast] at hEnc

/-- Pre-scaled **RLWE Expansion Corollary** (`main.tex:598`): when `N = 2^ℓ` has multiplicative
inverse `invN` in `ℤ_Q`, pre-scaling `m` by `invN` cancels the factor `N` and recovers an exact
encryption of `constPoly N (m.coeffs i)` for every `i : Fin N`. -/
theorem rlweExpand_prescaled_encRaw {Q B_KS dc ℓ E E_KS : ℕ} (hB : 0 < B_KS) (hQ : 0 < Q)
    (hQle : Q ≤ B_KS ^ dc) {z m : Negacyclic (ZMod Q) (2 ^ ℓ)} {invN : ZMod Q}
    (hinv : (2 ^ ℓ : ZMod Q) * invN = 1)
    {e : Negacyclic ℤ (2 ^ ℓ)} {ct : RLWECiphertext Q (2 ^ ℓ)}
    {ksks : Fin ℓ → RLWEKeySwitchKey Q (2 ^ ℓ) dc}
    {eKS : Fin ℓ → Fin dc → Negacyclic ℤ (2 ^ ℓ)}
    (hct : IsRLWEEncRaw Q (2 ^ ℓ) z (constPoly (2 ^ ℓ) invN * m) e ct)
    (he : PolyNoiseBound e E)
    (hksks : ∀ s : Fin ℓ,
      IsRLWEKeySwitchKey Q (2 ^ ℓ) B_KS dc (galoisSub (2 ^ (ℓ - s.val) + 1) z) z (eKS s) (ksks s))
    (heKS : ∀ s j, PolyNoiseBound (eKS s j) E_KS)
    (i : Fin (2 ^ ℓ)) :
    ∃ eOut : Negacyclic ℤ (2 ^ ℓ),
      IsRLWEEncRaw Q (2 ^ ℓ) z (constPoly (2 ^ ℓ) (m.coeffs i)) eOut
        (rlweExpand B_KS ksks ct i) ∧
      PolyNoiseBound eOut
        (2 ^ ℓ * E + (2 ^ ℓ - 1) * (dc * 2 ^ ℓ * (B_KS - 1) * E_KS)) := by
  obtain ⟨eOut, hEnc, hBnd⟩ := rlweExpand_encRaw hB hQ hQle hct he hksks heKS i
  refine ⟨eOut, ?_, hBnd⟩
  have hcoeff : (2 ^ ℓ : ZMod Q) * (constPoly (2 ^ ℓ) invN * m).coeffs i = m.coeffs i := by
    rw [constPoly_mul_eq_smul, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      hinv, one_mul]
  rwa [hcoeff] at hEnc

end Papers.arxiv_2204_11334
