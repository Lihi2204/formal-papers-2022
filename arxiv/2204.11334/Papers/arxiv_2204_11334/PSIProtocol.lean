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

public import Papers.arxiv_2204_11334.HomomorphicLUT
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbalanced Private Set Intersection Based on Third-Generation FHE

Formalization of Section 3 (`sec:PSIsub1`, `sec:PSIsub3`) and Appendix C (`sec:appPermhash`) of
*Hardware Acceleration for Third-Generation FHE and PSI Based on It* (`arXiv:2204.11334`).

## Main definitions

* `psiDiffProd`, `psiIndicator`: naive polynomial-difference PSI comparison (`eq:PSIprod`,
  `main.tex:252`) versus binary lookup-table membership indicator (`main.tex:257`).
* `permHashHigh`, `permHashLow`, `permHashPos`, `permHashBinLUT`: permutation-based hashing
  `pos(x) = H(x_H) ⊕ x_L` and per-bin lookup table (`eq:permhash`, `main.tex:280-284`,
  `main.tex:600-613`).
* `reconstructRGSW`: RGSW first-column reconstruction from the second column and shared
  `RGSW(-z)` (`eq:RGSWseccol`, `main.tex:288-292`).
* `packQueryBitsPoly`, `unpackQueryRGSW`, `evalOptimizedPSI`: end-to-end optimized unbalanced
  PSI pipeline (receiver bit-packing → RLWE expansion → RGSW reconstruction → vertically packed
  homomorphic bin LUT → LWE extraction).
* `unpackedCommRLWEs`, `packedCommRLWEs`, `optimizedTotalCMUX`: communication and computation
  complexity formulas (`main.tex:260`, `286`, `296`, `307`).

## Main results

* `psiDiffProd_eq_zero_iff`, `psiDiffProd_leaks_nonmember`, `psiIndicator_eq_of_not_mem`:
  correctness of product-of-differences PSI over an integral domain and non-member leakage
  contrast explaining why LUT-based PSI needs no noise flooding (`main.tex:101`, `257`).
* `permHash_eq_iff`, `permHashBinLUT_correct`: exact Appendix C correctness of permutation-based
  hashing (`eq:permhashdeduce`, `main.tex:603-612`).
* `reconstructRGSW_enc`: exact correctness and noise bound for RGSW second-column
  reconstruction (`eq:RGSWseccol`, `main.tex:290`).
* `optimized_psi_correct`: **End-to-end correctness of the optimized unbalanced PSI protocol**:
  for every query element `x_i`, Receiver's LWE decryption returns `1` iff `x_i ∈ Y` and `0`
  otherwise, with noise, communication, and Sender computation independent of `|Y|`.
* `comm_reduction_factor`, `comm_benchmark_18_6_2048`, `optimizedTotalCMUX_eq`: exact `2N`
  (`4096×` at `N = 2048`) communication reduction and Sender-set-size-independent complexity.
-/

public section

namespace Papers.arxiv_2204_11334

open Cslib

/-! ### Polynomial-difference PSI (`eq:PSIprod`) vs. Binary LUT Indicator (Section 3.1) -/

/-- Naive polynomial-difference PSI comparison `∏_{y ∈ Y} (y - x)` (`eq:PSIprod`,
`main.tex:252`). -/
def psiDiffProd {R : Type*} [CommRing R] (Y : Finset R) (x : R) : R :=
  ∏ y ∈ Y, (y - x)

/-- Over an integral domain, `∏_{y ∈ Y} (y - x) = 0` iff `x ∈ Y` (`eq:PSIprod`, `main.tex:250`). -/
theorem psiDiffProd_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] (Y : Finset R) (x : R) :
    psiDiffProd Y x = 0 ↔ x ∈ Y := by
  rw [psiDiffProd, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, hsub⟩
    have hEq : y = x := sub_eq_zero.mp hsub
    rwa [← hEq]
  · intro hx
    exact ⟨x, hx, sub_self x⟩

/-- Binary LUT membership indicator (`main.tex:257`): returns `1` if `x ∈ Y` and `0` otherwise. -/
def psiIndicator {α : Type*} [DecidableEq α] (Y : Finset α) (x : α) : Bool :=
  decide (x ∈ Y)

/-- When `x ∉ Y`, the LUT indicator returns `false` identically for all sender sets `Y` not
containing `x`, leaking zero excess information about `Y` (`main.tex:101`, `257`). -/
theorem psiIndicator_eq_of_not_mem {α : Type*} [DecidableEq α] {Y₁ Y₂ : Finset α} {x : α}
    (h₁ : x ∉ Y₁) (h₂ : x ∉ Y₂) :
    psiIndicator Y₁ x = psiIndicator Y₂ x := by
  simp [psiIndicator, h₁, h₂]

/-- By contrast, `psiDiffProd` returns distinct nonzero values for distinct sender sets not
containing `x`, explaining why noise flooding is required in `[PSI6]` (`main.tex:101`, `257`). -/
theorem psiDiffProd_leaks_nonmember :
    ∃ (Y₁ Y₂ : Finset ℤ) (x : ℤ),
      x ∉ Y₁ ∧ x ∉ Y₂ ∧ psiDiffProd Y₁ x ≠ psiDiffProd Y₂ x := by
  refine ⟨{1}, {2}, 0, by decide, by decide, ?_⟩
  simp [psiDiffProd]

/-! ### Permutation-Based Hashing (Section 3.3 & Appendix C, `eq:permhash`, `eq:permhashdeduce`) -/

/-- High `w` bits `x_H` of a `(w + k)`-bit element `x = x_H || x_L` (`main.tex:280`). -/
def permHashHigh {w k : ℕ} (x : BitVec (w + k)) : BitVec w :=
  x.extractLsb' k w

/-- Low `k` bits `x_L` of a `(w + k)`-bit element `x = x_H || x_L` (`main.tex:280`). -/
def permHashLow {w k : ℕ} (x : BitVec (w + k)) : BitVec k :=
  x.extractLsb' 0 k

/-- Bin position `pos(x) = H(x_H) XOR x_L` in permutation-based hashing (`eq:permhash`,
`main.tex:282`). -/
def permHashPos {w k : ℕ} (H : BitVec w → BitVec k) (x : BitVec (w + k)) : BitVec k :=
  H (permHashHigh x) ^^^ permHashLow x

/-- **Appendix C Equivalence (`eq:permhashdeduce`, `main.tex:603-612`)**: for any hash function
`H : BitVec w → BitVec k`, two elements `x, y : BitVec (w + k)` land in the same bin with equal
high parts if and only if `x = y`. -/
theorem permHash_eq_iff {w k : ℕ} (H : BitVec w → BitVec k) (x y : BitVec (w + k)) :
    (permHashPos H x = permHashPos H y ∧ permHashHigh x = permHashHigh y) ↔ x = y := by
  constructor
  · rintro ⟨hPos, hHigh⟩
    have hLow : permHashLow x = permHashLow y := by
      have h1 : H (permHashHigh y) ^^^ permHashLow x = H (permHashHigh y) ^^^ permHashLow y := by
        simpa only [permHashPos, hHigh] using hPos
      have h2 := congrArg (H (permHashHigh y) ^^^ ·) h1
      simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h2
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    by_cases hi : i < k
    · have hLx := congrArg (fun v : BitVec k => v.getLsbD i) hLow
      simpa only [permHashLow, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        Nat.zero_add] using hLx
    · have hj : i - k < w := by omega
      have hHx := congrArg (fun v : BitVec w => v.getLsbD (i - k)) hHigh
      have hadd : k + (i - k) = i := by omega
      simpa only [permHashHigh, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
        hadd] using hHx
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Sender's per-bin lookup table for permutation-based hashing (`sec:PSIsub3`, `sec:appPermhash`):
entry `idx` in bin `p` is `1` iff some `y ∈ Y` hashes to bin `p` with `y_H = idx`. -/
def permHashBinLUT {w k : ℕ} (T : ℕ) (Y : Finset (BitVec (w + k)))
    (H : BitVec w → BitVec k) (p : BitVec k) (idx : Fin (2 ^ w)) : ZMod T :=
  if ∃ y ∈ Y, permHashPos H y = p ∧ (permHashHigh y).toNat = idx.val then 1 else 0

/-- **Correctness of LUT Comparison with Permutation-Based Hashing (`sec:appPermhash`,
`main.tex:600-613`)**: looking up `x_H` in bin `pos(x)` yields `1` iff `x ∈ Y` and `0`
otherwise. -/
theorem permHashBinLUT_correct {w k : ℕ} (T : ℕ) (Y : Finset (BitVec (w + k)))
    (H : BitVec w → BitVec k) (x : BitVec (w + k)) :
    permHashBinLUT T Y H (permHashPos H x) ⟨(permHashHigh x).toNat, (permHashHigh x).isLt⟩ =
      if x ∈ Y then 1 else 0 := by
  simp only [permHashBinLUT]
  have hiff : (∃ y ∈ Y, permHashPos H y = permHashPos H x ∧
      (permHashHigh y).toNat = (permHashHigh x).toNat) ↔ x ∈ Y := by
    constructor
    · rintro ⟨y, hy, hPos, hHighNat⟩
      have hHigh : permHashHigh y = permHashHigh x := BitVec.eq_of_toNat_eq hHighNat
      have hyx : y = x := (permHash_eq_iff H y x).mp ⟨hPos, hHigh⟩
      rwa [← hyx]
    · intro hx
      exact ⟨x, hx, rfl, rfl⟩
  by_cases hx : x ∈ Y
  · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (hiff.mp h)), ite_eq_right hx]

/-! ### RGSW Second-Column Reconstruction (`eq:RGSWseccol`, `main.tex:288-292`) -/

/-- Reconstruct a full RGSW ciphertext from its second column `col1 = RLWE'_z(m)` and a shared
encryption `rgswNegZ = RGSW_z(-z)` via `col0[j] = col1[j] ⊗ RGSW_z(-z)` (`eq:RGSWseccol`). -/
def reconstructRGSW {Q N dc : ℕ} (B : ℕ) (rgswNegZ : RGSWCiphertext Q N dc)
    (col1 : RLWEPrime Q N dc) : RGSWCiphertext Q N dc :=
  ⟨fun j => rlweMulRGSW B (col1 j) rgswNegZ, col1⟩

/-- **Correctness and noise bound for RGSW second-column reconstruction (`eq:RGSWseccol`,
`main.tex:290`)**: multiplying each entry `RLWE_z(B_G^j · m)` of the second column by
`RGSW_z(-z)` produces a valid `RGSW_z(m)` ciphertext with explicit first-column noise bound
`N · E₁ · E_z + 2 · dc · N · (B - 1) · E_Z`. -/
theorem reconstructRGSW_enc {Q N B dc E₁ E_z E_Z : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (hQle : Q ≤ B ^ dc) {zInt : Negacyclic ℤ N} {m : Negacyclic (ZMod Q) N}
    {e₁ : Fin dc → Negacyclic ℤ N} {col1 : RLWEPrime Q N dc}
    {rgswNegZ : RGSWCiphertext Q N dc} {eZ₀ eZ₁ : Fin dc → Negacyclic ℤ N}
    (hcol1 : IsRLWEPrimeEnc Q N B dc (negacyclicIntCast Q N zInt) m e₁ col1)
    (he₁ : ∀ j, PolyNoiseBound (e₁ j) E₁)
    (hz : PolyNoiseBound zInt E_z)
    (hNegZ : IsRGSWEnc Q N B dc (negacyclicIntCast Q N zInt)
      (negacyclicIntCast Q N (-zInt)) eZ₀ eZ₁ rgswNegZ)
    (heZ₀ : ∀ i, PolyNoiseBound (eZ₀ i) E_Z)
    (heZ₁ : ∀ i, PolyNoiseBound (eZ₁ i) E_Z) :
    ∃ e₀ : Fin dc → Negacyclic ℤ N,
      IsRGSWEnc Q N B dc (negacyclicIntCast Q N zInt) m e₀ e₁
        (reconstructRGSW B rgswNegZ col1) ∧
      ∀ j, PolyNoiseBound (e₀ j) (N * E₁ * E_z + 2 * dc * N * (B - 1) * E_Z) := by
  let e₀ : Fin dc → Negacyclic ℤ N := fun j =>
    e₁ j * (-zInt) + ∑ i : Fin dc,
      (gadgetDecomp Q N B dc (col1 j).a i * eZ₀ i +
       gadgetDecomp Q N B dc (col1 j).b i * eZ₁ i)
  refine ⟨e₀, ?_, ?_⟩
  · rw [isRGSWEnc_iff]
    refine ⟨?_, hcol1⟩
    rw [isRLWEPrimeEnc_iff]
    intro j
    have hj := (isRLWEPrimeEnc_iff ..).mp hcol1 j
    have hmul := rlweMulRGSWWithDecomp_encRaw hj
      (gadgetDecomp_isGadgetDecomp hB hQ hQle (col1 j).a)
      (gadgetDecomp_isGadgetDecomp hB hQ hQle (col1 j).b) hNegZ
    rw [reconstructRGSW]
    dsimp only
    rw [rlweMulRGSW_eq]
    have hmEq : constPoly N ((B ^ j.val : ℕ) : ZMod Q) * m * negacyclicIntCast Q N (-zInt) =
        constPoly N ((B ^ j.val : ℕ) : ZMod Q) * -(negacyclicIntCast Q N zInt * m) := by
      rw [map_neg]
      ring
    rwa [hmEq] at hmul
  · intro j
    have hmulB : PolyNoiseBound (e₁ j * (-zInt)) (N * E₁ * E_z) :=
      polyNoiseBound_mul (he₁ j) (polyNoiseBound_neg hz)
    have hgadB := polyNoiseBound_rgsw_gadget_sum hB (col1 j) heZ₀ heZ₁
    exact polyNoiseBound_add hmulB hgadB

/-! ### End-to-End Optimized Unbalanced PSI Protocol (Section 3.3, `main.tex:294-308`) -/

private theorem sum_testBit_eq_mod (w n : ℕ) :
    ∑ i : Fin w, (n.testBit i.val).toNat * 2 ^ i.val = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Nat.testBit_zero]
    have htail :
        ∑ i : Fin w, (n.testBit i.succ.val).toNat * 2 ^ i.succ.val =
          2 * ∑ i : Fin w, ((n / 2).testBit i.val).toNat * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
      ring
    rw [htail, ih (n / 2)]
    have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hbit]
    have h1 := Nat.div_add_mod n 2
    have h2 := Nat.div_add_mod (n / 2) (2 ^ w)
    have hlt1 : n % 2 < 2 := Nat.mod_lt n (by omega)
    have hlt2 : (n / 2) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hdecomp : n = (n % 2 + 2 * ((n / 2) % 2 ^ w)) + 2 ^ (w + 1) * (n / 2 / 2 ^ w) := by
      rw [pow_succ']
      calc n = 2 * (n / 2) + n % 2 := h1.symm
        _ = 2 * (2 ^ w * (n / 2 / 2 ^ w) + (n / 2) % 2 ^ w) + n % 2 := by rw [h2]
        _ = (n % 2 + 2 * ((n / 2) % 2 ^ w)) + 2 * 2 ^ w * (n / 2 / 2 ^ w) := by ring
    have hlt3 : n % 2 + 2 * ((n / 2) % 2 ^ w) < 2 ^ (w + 1) := by
      rw [pow_succ']
      omega
    conv_rhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3]

/-- Splitting a `(r + m)`-bit `BitVec` into `r` LSBs and `m` MSBs reconstructs `x.toNat`. -/
theorem bitsToNat_split_bitVec {r m : ℕ} (x : BitVec (r + m)) :
    bitsToNat (fun i : Fin r => x.getLsbD i.val) +
      2 ^ r * bitsToNat (fun j : Fin m => x.getLsbD (r + j.val)) = x.toNat := by
  have hlow : bitsToNat (fun i : Fin r => x.getLsbD i.val) = x.toNat % 2 ^ r := by
    rw [bitsToNat_eq]
    have hget : ∀ i : Fin r, x.getLsbD i.val = x.toNat.testBit i.val := fun i => rfl
    simpa only [hget] using sum_testBit_eq_mod r x.toNat
  have hhigh : bitsToNat (fun j : Fin m => x.getLsbD (r + j.val)) = x.toNat / 2 ^ r := by
    rw [bitsToNat_eq]
    have hget : ∀ j : Fin m, x.getLsbD (r + j.val) = (x.toNat / 2 ^ r).testBit j.val := fun j => by
      change x.toNat.testBit (r + j.val) = (x.toNat / 2 ^ r).testBit j.val
      rw [Nat.testBit_div_two_pow, Nat.add_comm r j.val]
    simp only [hget]
    rw [sum_testBit_eq_mod m (x.toNat / 2 ^ r)]
    have hlt : x.toNat / 2 ^ r < 2 ^ m := by
      have hx : x.toNat < 2 ^ (r + m) := x.isLt
      rw [pow_add] at hx
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by rw [mul_comm]; exact hx)
    exact Nat.mod_eq_of_lt hlt
  rw [hlow, hhigh, Nat.mod_add_div]

/-- Receiver's packed query polynomial `∑_{i < N} x_i[u] · B_G^j · X^i` for bit position `u`
and gadget level `j` (`main.tex:294`). -/
def packQueryBitsPoly (Q B dc r m : ℕ) (xs : Fin (2 ^ r) → BitVec (r + m))
    (u : Fin (r + m)) (j : Fin dc) : Negacyclic (ZMod Q) (2 ^ r) :=
  Negacyclic.ofCoeffs fun i =>
    ((B ^ j.val : ℕ) : ZMod Q) * (((xs i).getLsbD u.val).toNat : ZMod Q)

@[simp]
theorem packQueryBitsPoly_coeffs (Q B dc r m : ℕ) (xs : Fin (2 ^ r) → BitVec (r + m))
    (u : Fin (r + m)) (j : Fin dc) (i : Fin (2 ^ r)) :
    (packQueryBitsPoly Q B dc r m xs u j).coeffs i =
      ((B ^ j.val : ℕ) : ZMod Q) * (((xs i).getLsbD u.val).toNat : ZMod Q) := by
  rfl

/-- Sender's unpacking stage (`main.tex:294`, `fig:fig12`): expands the `(r + m) × dc` packed RLWE
array into `N = 2^r` individual RGSW bit arrays via `rlweExpand` + `reconstructRGSW`. -/
def unpackQueryRGSW {Q dc r m : ℕ} (B : ℕ)
    (ksks : Fin r → RLWEKeySwitchKey Q (2 ^ r) dc)
    (rgswNegZ : RGSWCiphertext Q (2 ^ r) dc)
    (packed : Fin (r + m) → Fin dc → RLWECiphertext Q (2 ^ r))
    (i : Fin (2 ^ r)) (u : Fin (r + m)) : RGSWCiphertext Q (2 ^ r) dc :=
  reconstructRGSW B rgswNegZ (fun j => rlweExpand B ksks (packed u j) i)

/-- Sender's end-to-end optimized PSI evaluation for query slot `i : Fin (2^r)` in bin `bin`:
unpacks the `(r + m)` RGSW bits of query `i` and evaluates the vertically packed bin LUT
(`sec:PSIsub3`, `fig:fig12`, `main.tex:294-306`). -/
def evalOptimizedPSI {Q dc r m : ℕ} (B : ℕ)
    (ksks : Fin r → RLWEKeySwitchKey Q (2 ^ r) dc)
    (rgswNegZ : RGSWCiphertext Q (2 ^ r) dc)
    (packed : Fin (r + m) → Fin dc → RLWECiphertext Q (2 ^ r))
    (binPackedTable : Fin (2 ^ m) → RLWECiphertext Q (2 ^ r))
    (i : Fin (2 ^ r)) : LWECiphertext Q (2 ^ r) :=
  let csLow : Fin r → RGSWCiphertext Q (2 ^ r) dc := fun t =>
    unpackQueryRGSW B ksks rgswNegZ packed i ⟨t.val, by omega⟩
  let csHigh : Fin m → RGSWCiphertext Q (2 ^ r) dc := fun t =>
    unpackQueryRGSW B ksks rgswNegZ packed i ⟨r + t.val, by omega⟩
  verticalPackedLUT B csLow csHigh binPackedTable

/-- **End-to-End Correctness of the Optimized Unbalanced PSI Protocol** (`sec:PSIsub3`,
`sec:appPermhash`, `main.tex:280-307`):
Given:
* `N = 2^r` receiver elements `fullX : Fin N → BitVec ((r + m) + k)` hashed via `H` to bins
  `pos(fullX i)` with high parts `xH i = permHashHigh (fullX i)`;
* packed RLWE ciphertexts encrypting `N⁻¹ · packQueryBitsPoly xH u j` with noise bound `E_pack`;
* expansion key-switch keys (`E_KS`), shared `RGSW(-z)` (`E_Z`, secret bound `E_z`), and
  vertically packed bin LUTs for Sender's set `Y` (`E_lut`);
* total noise budget `< Q / (2T)`;

for EVERY query `i : Fin N`, Receiver's LWE decryption of Sender's reply equals `1` if
`fullX i ∈ Y` and `0` otherwise — with noise bound, communication size, and computation count
completely independent of `|Y|`. -/
theorem optimized_psi_correct {Q T B dc r m k E_pack E_KS E_z E_Z E_lut : ℕ}
    (hT : 0 < T) (hB : 0 < B) (hQ : 0 < Q) (hQle : Q ≤ B ^ dc) (hdiv : T ∣ Q)
    {zInt : Negacyclic ℤ (2 ^ r)} {invN : ZMod Q}
    (hinv : ((2 ^ r : ℕ) : ZMod Q) * invN = 1)
    (H : BitVec (r + m) → BitVec k)
    (Y : Finset (BitVec ((r + m) + k)))
    (fullX : Fin (2 ^ r) → BitVec ((r + m) + k))
    {packed : Fin (r + m) → Fin dc → RLWECiphertext Q (2 ^ r)}
    {ePack : Fin (r + m) → Fin dc → Negacyclic ℤ (2 ^ r)}
    {ksks : Fin r → RLWEKeySwitchKey Q (2 ^ r) dc}
    {eKS : Fin r → Fin dc → Negacyclic ℤ (2 ^ r)}
    {rgswNegZ : RGSWCiphertext Q (2 ^ r) dc}
    {eZ₀ eZ₁ : Fin dc → Negacyclic ℤ (2 ^ r)}
    {binTables : BitVec k → Fin (2 ^ m) → RLWECiphertext Q (2 ^ r)}
    {eLut : BitVec k → Fin (2 ^ m) → Negacyclic ℤ (2 ^ r)}
    (hpacked : ∀ u j,
      IsRLWEEncRaw Q (2 ^ r) (negacyclicIntCast Q (2 ^ r) zInt)
        (constPoly (2 ^ r) invN *
          packQueryBitsPoly Q B dc r m (fun i => permHashHigh (fullX i)) u j)
        (ePack u j) (packed u j))
    (hePack : ∀ u j, PolyNoiseBound (ePack u j) E_pack)
    (hksks : ∀ s : Fin r,
      IsRLWEKeySwitchKey Q (2 ^ r) B dc
        (galoisSub (2 ^ (r - s.val) + 1) (negacyclicIntCast Q (2 ^ r) zInt))
        (negacyclicIntCast Q (2 ^ r) zInt) (eKS s) (ksks s))
    (heKS : ∀ s j, PolyNoiseBound (eKS s j) E_KS)
    (hz : PolyNoiseBound zInt E_z)
    (hNegZ : IsRGSWEnc Q (2 ^ r) B dc (negacyclicIntCast Q (2 ^ r) zInt)
      (negacyclicIntCast Q (2 ^ r) (-zInt)) eZ₀ eZ₁ rgswNegZ)
    (heZ₀ : ∀ j, PolyNoiseBound (eZ₀ j) E_Z)
    (heZ₁ : ∀ j, PolyNoiseBound (eZ₁ j) E_Z)
    (hbins : ∀ p q,
      IsRLWEEnc Q T (2 ^ r) (negacyclicIntCast Q (2 ^ r) zInt)
        (packLUTPoly r m (permHashBinLUT T Y H p) q) (eLut p q) (binTables p q))
    (heLut : ∀ p q, PolyNoiseBound (eLut p q) E_lut)
    (hnoise :
      let E_exp := 2 ^ r * E_pack + (2 ^ r - 1) * (dc * 2 ^ r * (B - 1) * E_KS)
      let E_rgsw := 2 ^ r * E_exp * E_z + 2 * dc * 2 ^ r * (B - 1) * E_Z + E_exp
      2 * T * (E_lut + (m + r) * (2 * dc * 2 ^ r * (B - 1) * E_rgsw)) < Q)
    (i : Fin (2 ^ r)) :
    lweDecrypt T (negacyclicIntCast Q (2 ^ r) zInt).coeffs
        (evalOptimizedPSI B ksks rgswNegZ packed (binTables (permHashPos H (fullX i))) i) =
      if fullX i ∈ Y then 1 else 0 := by
  let z := negacyclicIntCast Q (2 ^ r) zInt
  let E_exp := 2 ^ r * E_pack + (2 ^ r - 1) * (dc * 2 ^ r * (B - 1) * E_KS)
  let E_rgsw := 2 ^ r * E_exp * E_z + 2 * dc * 2 ^ r * (B - 1) * E_Z + E_exp
  have hunpack : ∀ u : Fin (r + m),
      ∃ e₀ e₁ : Fin dc → Negacyclic ℤ (2 ^ r),
        IsRGSWEnc Q (2 ^ r) B dc z
          (constPoly (2 ^ r) (((permHashHigh (fullX i)).getLsbD u.val).toNat : ZMod Q))
          e₀ e₁ (unpackQueryRGSW B ksks rgswNegZ packed i u) ∧
        (∀ j, PolyNoiseBound (e₀ j) E_rgsw) ∧
        (∀ j, PolyNoiseBound (e₁ j) E_rgsw) := by
    intro u
    have hexp : ∀ j : Fin dc,
        ∃ eJ : Negacyclic ℤ (2 ^ r),
          IsRLWEEncRaw Q (2 ^ r) z
            (constPoly (2 ^ r) ((B ^ j.val : ℕ) : ZMod Q) *
              constPoly (2 ^ r) (((permHashHigh (fullX i)).getLsbD u.val).toNat : ZMod Q))
            eJ (rlweExpand B ksks (packed u j) i) ∧
          PolyNoiseBound eJ E_exp := by
      intro j
      obtain ⟨eJ, hEnc, hBnd⟩ := rlweExpand_prescaled_encRaw hB hQ hQle
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hinv) (hpacked u j)
        (hePack u j) hksks heKS i
      refine ⟨eJ, ?_, hBnd⟩
      rw [packQueryBitsPoly_coeffs, constPoly_mul] at hEnc
      exact hEnc
    choose e₁ he₁Enc he₁Bnd using hexp
    have hcol1 : IsRLWEPrimeEnc Q (2 ^ r) B dc z
        (constPoly (2 ^ r) (((permHashHigh (fullX i)).getLsbD u.val).toNat : ZMod Q))
        e₁ (fun j => rlweExpand B ksks (packed u j) i) := by
      rw [isRLWEPrimeEnc_iff]
      exact he₁Enc
    obtain ⟨e₀, hRGSW, he₀Bnd⟩ := reconstructRGSW_enc hB hQ hQle hcol1 he₁Bnd hz hNegZ heZ₀ heZ₁
    refine ⟨e₀, e₁, hRGSW, ?_, ?_⟩
    · intro j
      exact polyNoiseBound_mono (he₀Bnd j) (Nat.le_add_right _ _)
    · intro j
      exact polyNoiseBound_mono (he₁Bnd j) (Nat.le_add_left _ _)
  choose eLow₀ eLow₁ hLowEnc hLowBnd₀ hLowBnd₁ using
    fun t : Fin r => hunpack ⟨t.val, by omega⟩
  choose eHigh₀ eHigh₁ hHighEnc hHighBnd₀ hHighBnd₁ using
    fun t : Fin m => hunpack ⟨r + t.val, by omega⟩
  have hdec := verticalPackedLUT_decrypt hT hB hQ hQle hdiv
    (permHashBinLUT T Y H (permHashPos H (fullX i)))
    (hbins (permHashPos H (fullX i))) (heLut (permHashPos H (fullX i)))
    hLowEnc hHighEnc hLowBnd₀ hLowBnd₁ hHighBnd₀ hHighBnd₁ hnoise
  have hidx : (⟨bitsToNat (fun t : Fin r => (permHashHigh (fullX i)).getLsbD t.val) +
      2 ^ r * bitsToNat (fun t : Fin m => (permHashHigh (fullX i)).getLsbD (r + t.val)), by
        rw [pow_add]
        have hhi := bitsToNat_lt (fun t : Fin m => (permHashHigh (fullX i)).getLsbD (r + t.val))
        have hlo := bitsToNat_lt (fun t : Fin r => (permHashHigh (fullX i)).getLsbD t.val)
        calc bitsToNat (fun t : Fin r => (permHashHigh (fullX i)).getLsbD t.val) +
              2 ^ r * bitsToNat (fun t : Fin m => (permHashHigh (fullX i)).getLsbD (r + t.val))
            < 2 ^ r + 2 ^ r *
              bitsToNat (fun t : Fin m => (permHashHigh (fullX i)).getLsbD (r + t.val)) :=
                Nat.add_lt_add_right hlo _
          _ = 2 ^ r * (bitsToNat (fun t : Fin m => (permHashHigh (fullX i)).getLsbD (r + t.val)) +
              1) := by ring
          _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_left _ hhi⟩ : Fin (2 ^ (r + m))) =
      ⟨(permHashHigh (fullX i)).toNat, (permHashHigh (fullX i)).isLt⟩ := by
    ext
    exact bitsToNat_split_bitVec (permHashHigh (fullX i))
  rw [evalOptimizedPSI, hdec, hidx, permHashBinLUT_correct]

/-! ### Communication and Computation Complexity Bounds (Section 3.1 & 3.3) -/

/-- Number of RLWE ciphertexts sent for `N` elements when transferring full RGSW ciphertexts
(`2 · dc` RLWEs per bit, `w` bits per element, `main.tex:296`). -/
def unpackedCommRLWEs (w dc N : ℕ) : ℕ :=
  w * (2 * dc) * N

/-- Number of RLWE ciphertexts sent for `N` elements after RGSW second-column compression and
RLWE packing (`w · dc` RLWEs per `N` elements, `main.tex:296`). -/
def packedCommRLWEs (w dc : ℕ) : ℕ :=
  w * dc

/-- **Exact `2N×` communication reduction (`main.tex:296`)**: second-column RGSW compression
(factor `2`) plus `N`-slot RLWE packing (factor `N`) reduces per-element communication by
exactly `2N`. -/
theorem comm_reduction_factor (w dc N : ℕ) :
    2 * N * packedCommRLWEs w dc = unpackedCommRLWEs w dc N := by
  simp only [packedCommRLWEs, unpackedCommRLWEs]
  ring

/-- Concrete benchmark check (`main.tex:296`): for `w = 18` bits, `dc = 6`, `N = 2048`,
unpacked transfer uses `216` RLWEs per element, packed transfer uses `108` RLWEs per `2048`
elements, giving a `4096×` reduction. -/
theorem comm_benchmark_18_6_2048 :
    unpackedCommRLWEs 18 6 1 = 216 ∧
    packedCommRLWEs 18 6 = 108 ∧
    4096 * packedCommRLWEs 18 6 = unpackedCommRLWEs 18 6 2048 := by
  simp only [unpackedCommRLWEs, packedCommRLWEs]
  decide

/-- Total Sender CMUX operations across `2^k` bins with bit width `b = r + m + k` and
polynomial degree `N = 2^r`, completely independent of the Sender's set size `|Y|`
(`main.tex:307`). -/
def optimizedTotalCMUX (r m k : ℕ) : ℕ :=
  2 ^ k * verticalPackedLUTCmuxCount r m

/-- Exact closed form of total Sender CMUX count (`main.tex:307`):
`2^k · (2^m - 1 + r) = 2^(r + m + k) / 2^r + 2^k · (r - 1)` for `1 ≤ r`, matching the paper's
`O(2^b / N + 2^k (b - k))` asymptotic complexity independent of `|Y|`. -/
theorem optimizedTotalCMUX_eq {r m k : ℕ} (hr : 1 ≤ r) :
    optimizedTotalCMUX r m k = 2 ^ (r + m + k) / 2 ^ r + 2 ^ k * (r - 1) := by
  rw [optimizedTotalCMUX, verticalPackedLUTCmuxCount_eq]
  have hdiv : 2 ^ (r + m + k) / 2 ^ r = 2 ^ k * 2 ^ m := by
    rw [show r + m + k = (k + m) + r by omega, pow_add,
      Nat.mul_div_cancel _ (Nat.two_pow_pos r), pow_add]
  rw [hdiv]
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  zify [hm1, hr]
  ring

end Papers.arxiv_2204_11334
