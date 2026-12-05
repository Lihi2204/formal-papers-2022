module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ke, Minqing Zhang, Xinpeng Zhang,
   Yiliang Han, Jia Liu, "Reversible Data hiding in Encrypted Domain with Public Key Embedding
   Mechanism", arXiv:2208.14510, https://arxiv.org/abs/2208.14510. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2208_14510.LWE

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Difference Expansion in Single Bit Encrypted Domain (DE-SBED) and PVO

This module formalizes Tian's Difference Expansion (DE), Pixel Value Ordering (PVO), overflow and
fidelity constraints, and the DE-SBED encrypted-domain embedding, extraction, and recovery
algorithms from `arXiv:2208.14510` (Section I, Section III.B, Equations (1)–(12), and
Sections IV.A.1 & IV.B.1).

## Main definitions

* `Papers.arxiv_2208_14510.deDiff`, `deMean`, `deInvX`, `deInvY`, `deEquiv`: Tian's invertible
  integer Haar / difference-expansion transform (Eqs. (1)–(4)).
* `Papers.arxiv_2208_14510.deEmbedDiff`, `deEmbedPair`, `deExtractBit`, `deRecoverDiff`:
  spatial-domain DE embedding, extraction, and recovery (Eqs. (5)–(7)).
* `Papers.arxiv_2208_14510.deOverflowBound`: overflow/underflow limit
  `min (2 * (255 - l)) (2 * l + 1)` (Eqs. (10)–(11)).
* `Papers.arxiv_2208_14510.IsDescendingPVO`: descending Pixel Value Ordering permutation
  predicate (Section III.B.2.a).
* `Papers.arxiv_2208_14510.toBits8`, `ofBits8`: 8-bit binary representation of integers in
  `[0, 255]`.
* `Papers.arxiv_2208_14510.desbedEmbedBits`, `desbedServerRecover`, `desbedServerExtract`:
  public encrypted-domain DE-SBED operations via ciphertext bit shifting and LSB replacement
  (Sections III.B.5 and III.B.7).

## Main results

* `Papers.arxiv_2208_14510.de_range_iff_eq10` and `de_embed_range_iff_eq11`: exact equivalence
  of grayscale bounds `[0, 255]` (Eqs. (8)–(9)) with Eqs. (10)–(11).
* `Papers.arxiv_2208_14510.de_expandable_bits_bound`: expandability Eq. (11) with `h ≥ 0` forces
  `0 ≤ h ≤ 127` and `0 ≤ h' ≤ 255`, so 8-bit left shift loses no MSB.
* `Papers.arxiv_2208_14510.de_embed_distortion_bounds`: direct pixel distortion bounds under
  the fidelity constraint `h ≤ h_fid` (Eq. (12)).
* `Papers.arxiv_2208_14510.exists_pvo_perm` and `pvo_sum_adjacent_diff_le_range`: existence,
  reversibility, and total-difference bound of descending PVO sorting.
* `Papers.arxiv_2208_14510.desbed_private_extract_correct`, `desbed_private_recover_correct`,
  `desbed_server_recover_correct`, and `desbed_server_extract_correct`: 100% extraction accuracy
  and lossless plaintext restoration in both private-user and public-server paths
  (Section IV.A.1, `PSNR₂ = ∞` and `PSNR₃ = ∞`).
* `Papers.arxiv_2208_14510.desbed_max_embedding_rate`: theoretical maximum DE embedding rate
  of `0.5` bits per pixel.
-/

public section

namespace Papers.arxiv_2208_14510

open scoped BigOperators

/-! ### Tian's Difference Expansion Transform (Eqs. (1)–(7)) -/

/-- Difference `h = X - Y` of an adjacent pixel pair (Eq. (1)). -/
def deDiff (X Y : ℤ) : ℤ := X - Y

/-- Integer average `l = ⌊(X + Y) / 2⌋` of an adjacent pixel pair (Eq. (2)). -/
def deMean (X Y : ℤ) : ℤ := (X + Y) / 2

/-- Inverse reconstruction of `X = l + ⌊(h + 1) / 2⌋` (Eq. (3)). -/
def deInvX (l h : ℤ) : ℤ := l + (h + 1) / 2

/-- Inverse reconstruction of `Y = l - ⌊h / 2⌋` (Eq. (4)). -/
def deInvY (l h : ℤ) : ℤ := l - h / 2

/-- Difference expansion embedding `h' = 2 h + b_s` (Eq. (5)). -/
def deEmbedDiff (h : ℤ) (b : Bool) : ℤ := 2 * h + (b.toNat : ℤ)

/-- Embedded pixel pair `(X', Y')` obtained by substituting `h'` into Eqs. (3)–(4). -/
def deEmbedPair (X Y : ℤ) (b : Bool) : ℤ × ℤ :=
  let l := deMean X Y
  let h' := deEmbedDiff (deDiff X Y) b
  (deInvX l h', deInvY l h')

/-- Difference expansion bit extraction `b_s = LSB(h')` (Eq. (6)). -/
def deExtractBit (h' : ℤ) : Bool := decide (h' % 2 = 1)

/-- Difference expansion recovery `h = ⌊h' / 2⌋` (Eq. (7)). -/
def deRecoverDiff (h' : ℤ) : ℤ := h' / 2

/-- Overflow/underflow bound `min (2 (255 - l), 2 l + 1)` for 8-bit pixels (Eqs. (10)–(11)). -/
def deOverflowBound (l : ℤ) : ℤ := min (2 * (255 - l)) (2 * l + 1)

/-- Left inverse of Tian's DE transform (Eqs. (1)–(4)). -/
theorem de_inv_left (X Y : ℤ) :
    deInvX (deMean X Y) (deDiff X Y) = X ∧ deInvY (deMean X Y) (deDiff X Y) = Y := by
  simp only [deInvX, deInvY, deMean, deDiff]
  omega

/-- Right inverse of Tian's DE transform (Eqs. (1)–(4)). -/
theorem de_inv_right (l h : ℤ) :
    deDiff (deInvX l h) (deInvY l h) = h ∧ deMean (deInvX l h) (deInvY l h) = l := by
  simp only [deInvX, deInvY, deMean, deDiff]
  omega

/-- Tian's difference-expansion map `(X, Y) ↦ (h, l)` is a bijection `ℤ × ℤ ≃ ℤ × ℤ`. -/
def deEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (deDiff p.1 p.2, deMean p.1 p.2)
  invFun p := (deInvX p.2 p.1, deInvY p.2 p.1)
  left_inv p := Prod.ext (de_inv_left p.1 p.2).1 (de_inv_left p.1 p.2).2
  right_inv p := Prod.ext (de_inv_right p.2 p.1).1 (de_inv_right p.2 p.1).2

@[simp]
theorem deEquiv_apply (p : ℤ × ℤ) : deEquiv p = (deDiff p.1 p.2, deMean p.1 p.2) := by rfl

@[simp]
theorem deEquiv_symm_apply (p : ℤ × ℤ) :
    deEquiv.symm p = (deInvX p.2 p.1, deInvY p.2 p.1) := by rfl

/-- Extracting the LSB of `h' = 2 h + b_s` recovers `b_s` exactly (Eqs. (5)–(6)). -/
@[simp]
theorem deExtractBit_deEmbedDiff (h : ℤ) (b : Bool) :
    deExtractBit (deEmbedDiff h b) = b := by
  cases b with
  | false =>
    simp only [deExtractBit, deEmbedDiff, Bool.toNat_false, Nat.cast_zero, add_zero,
      decide_eq_false_iff_not]
    omega
  | true =>
    simp only [deExtractBit, deEmbedDiff, Bool.toNat_true, Nat.cast_one, decide_eq_true_eq]
    omega

/-- Recovering `⌊h' / 2⌋` from `h' = 2 h + b_s` restores `h` exactly (Eqs. (5), (7)). -/
@[simp]
theorem deRecoverDiff_deEmbedDiff (h : ℤ) (b : Bool) :
    deRecoverDiff (deEmbedDiff h b) = h := by
  cases b <;> simp only [deRecoverDiff, deEmbedDiff, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Full reversibility of spatial-domain DE embedding on any pixel pair `(X, Y)` (Eqs. (1)–(7)). -/
theorem deEmbedPair_reversible (X Y : ℤ) (b : Bool) :
    let p' := deEmbedPair X Y b
    let h' := deDiff p'.1 p'.2
    let l' := deMean p'.1 p'.2
    deExtractBit h' = b ∧
    deInvX l' (deRecoverDiff h') = X ∧
    deInvY l' (deRecoverDiff h') = Y := by
  simp only [deEmbedPair]
  have hr := de_inv_right (deMean X Y) (deEmbedDiff (deDiff X Y) b)
  rw [hr.1, hr.2, deExtractBit_deEmbedDiff, deRecoverDiff_deEmbedDiff]
  exact ⟨rfl, (de_inv_left X Y).1, (de_inv_left X Y).2⟩

/-! ### Overflow/Underflow and Fidelity Constraints (Eqs. (8)–(12)) -/

/-- Exact equivalence between the 8-bit grayscale range constraints (Eqs. (8)–(9)) and the
difference bound `|h| ≤ min(2(255 - l), 2l + 1)` (Eq. (10)). -/
theorem de_range_iff_eq10 (l h : ℤ) :
    (0 ≤ deInvX l h ∧ deInvX l h ≤ 255 ∧ 0 ≤ deInvY l h ∧ deInvY l h ≤ 255) ↔
      |h| ≤ deOverflowBound l := by
  simp only [deInvX, deInvY, deOverflowBound, le_min_iff, abs_le]
  omega

/-- Exact equivalence between no overflow/underflow of the embedded pixels `(X', Y')` and
Eq. (11): `|2 h + b_s| ≤ min(2(255 - l), 2l + 1)`. -/
theorem de_embed_range_iff_eq11 (X Y : ℤ) (b : Bool) :
    (0 ≤ (deEmbedPair X Y b).1 ∧ (deEmbedPair X Y b).1 ≤ 255 ∧
      0 ≤ (deEmbedPair X Y b).2 ∧ (deEmbedPair X Y b).2 ≤ 255) ↔
      |deEmbedDiff (deDiff X Y) b| ≤ deOverflowBound (deMean X Y) :=
  de_range_iff_eq10 (deMean X Y) (deEmbedDiff (deDiff X Y) b)

/-- The overflow bound `min(2(255 - l), 2l + 1)` never exceeds `255`. -/
theorem deOverflowBound_le_255 (l : ℤ) : deOverflowBound l ≤ 255 := by
  simp only [deOverflowBound]
  omega

/-- Expandability (Eq. (11)) for a non-negative difference `h ≥ 0` forces `0 ≤ h ≤ 127` and
`0 ≤ 2 h + b_s ≤ 255`, guaranteeing that the 8-bit left shift loses no MSB (`b_h^8 = 0`). -/
theorem de_expandable_bits_bound {l h : ℤ} {b : Bool} (hh : 0 ≤ h)
    (hexp : |deEmbedDiff h b| ≤ deOverflowBound l) :
    h ≤ 127 ∧ 0 ≤ deEmbedDiff h b ∧ deEmbedDiff h b ≤ 255 := by
  have hle := deOverflowBound_le_255 l
  have h1 : |deEmbedDiff h b| ≤ 255 := le_trans hexp hle
  rw [abs_le] at h1
  cases b <;> simp only [deEmbedDiff, Bool.toNat_false, Bool.toNat_true] at h1 ⊢ <;> omega

/-- Exact distortion formulas and fidelity bounds under `0 ≤ h ≤ h_fid` (Eq. (12)). -/
theorem de_embed_distortion_bounds {X Y h_fid : ℤ} (b : Bool)
    (hnonneg : 0 ≤ deDiff X Y) (hfid : deDiff X Y ≤ h_fid) :
    let p' := deEmbedPair X Y b
    p'.1 - X = deDiff X Y / 2 + (b.toNat : ℤ) ∧
    Y - p'.2 = (deDiff X Y + 1) / 2 ∧
    0 ≤ p'.1 - X ∧ p'.1 - X ≤ h_fid / 2 + 1 ∧
    0 ≤ Y - p'.2 ∧ Y - p'.2 ≤ (h_fid + 1) / 2 := by
  simp only [deEmbedPair, deInvX, deInvY, deMean, deDiff, deEmbedDiff] at hnonneg hfid ⊢
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-! ### Pixel Value Ordering (PVO) (Section III.B.2.a) -/

/-- A permutation `σ` of row indices is a descending Pixel Value Ordering (PVO) for row `p` iff
`p ∘ σ` is antitone (`i > j → p (σ i) ≤ p (σ j)`, Section III.B.2.a). -/
def IsDescendingPVO {L : ℕ} (p : Fin L → ℤ) (σ : Equiv.Perm (Fin L)) : Prop :=
  Antitone (p ∘ σ)

/-- Every image row admits a descending PVO permutation `σ` (Section III.B.2.a). -/
theorem exists_pvo_perm {L : ℕ} (p : Fin L → ℤ) :
    ∃ σ : Equiv.Perm (Fin L), IsDescendingPVO p σ := by
  refine ⟨Tuple.sort (fun i : Fin L ↦ -p i), ?_⟩
  intro i j hij
  have hmono : -p (Tuple.sort (fun k ↦ -p k) i) ≤ -p (Tuple.sort (fun k ↦ -p k) j) :=
    Tuple.monotone_sort (fun k ↦ -p k) hij
  exact neg_le_neg_iff.mp hmono

/-- Reversibility of PVO: applying `σ.symm` to the sorted row restores `p` losslessly. -/
theorem pvo_restore {L : ℕ} (p : Fin L → ℤ) (σ : Equiv.Perm (Fin L)) :
    (p ∘ σ) ∘ σ.symm = p := by
  ext i
  simp

/-- In any non-overlapping adjacent pair of a PVO-sorted row, the difference `h = X - Y` is
non-negative (`X ≥ Y`). -/
theorem pvo_adjacent_diff_nonneg {m : ℕ} (p : Fin (2 * m) → ℤ)
    {σ : Equiv.Perm (Fin (2 * m))} (hσ : IsDescendingPVO p σ) (k : Fin m) :
    0 ≤ deDiff (p (σ ⟨2 * k.val, by omega⟩)) (p (σ ⟨2 * k.val + 1, by omega⟩)) := by
  have hle : p (σ ⟨2 * k.val + 1, by omega⟩) ≤ p (σ ⟨2 * k.val, by omega⟩) :=
    hσ (show (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≤ ⟨2 * k.val + 1, by omega⟩ by
      exact Nat.le_succ _)
  simp only [deDiff]
  omega

/-- On a descending PVO-sorted row of `2 m` grayscale pixels in `[0, 255]`, the sum of all `m`
non-overlapping adjacent pair differences is at most `255` (explaining why PVO concentrates
adjacent differences near `0` and boosts embedding capacity, Section IV.A.1.a). -/
theorem pvo_sum_adjacent_diff_le_range {m : ℕ} (hm : 0 < m) (p : Fin (2 * m) → ℤ)
    (hrange : ∀ i, 0 ≤ p i ∧ p i ≤ 255)
    {σ : Equiv.Perm (Fin (2 * m))} (hσ : IsDescendingPVO p σ) :
    ∑ k : Fin m, deDiff (p (σ ⟨2 * k.val, by omega⟩)) (p (σ ⟨2 * k.val + 1, by omega⟩)) ≤ 255 := by
  let term : ℕ → ℤ := fun k ↦
    if hk : k < m then deDiff (p (σ ⟨2 * k, by omega⟩)) (p (σ ⟨2 * k + 1, by omega⟩)) else 0
  have hstep : ∀ n : ℕ, (hn : n ≤ m) → (hpos : 0 < n) →
      ∑ k ∈ Finset.range n, term k ≤ p (σ ⟨0, by omega⟩) - p (σ ⟨2 * n - 1, by omega⟩) := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ r ih =>
      intro hr _
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
      · simp [term, deDiff, hm]
      · rw [Finset.sum_range_succ]
        have hprev := ih (by omega) hrpos
        have hr_lt : r < m := by omega
        have hterm : term r = p (σ ⟨2 * r, by omega⟩) - p (σ ⟨2 * r + 1, by omega⟩) := by
          simp [term, hr_lt, deDiff]
        have hgap : p (σ ⟨2 * r, by omega⟩) ≤ p (σ ⟨2 * r - 1, by omega⟩) := by
          refine hσ ?_
          change 2 * r - 1 ≤ 2 * r
          omega
        have hidx : (⟨2 * (r + 1) - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r + 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [hterm, hidx]
        linarith
  have hsum_eq :
      ∑ k : Fin m, deDiff (p (σ ⟨2 * k.val, by omega⟩)) (p (σ ⟨2 * k.val + 1, by omega⟩)) =
      ∑ k ∈ Finset.range m, term k := by
    rw [← Fin.sum_univ_eq_sum_range term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [term, k.isLt]
  rw [hsum_eq]
  have hle := hstep m le_rfl hm
  have hlo := (hrange (σ ⟨2 * m - 1, by omega⟩)).1
  have hhi := (hrange (σ ⟨0, by omega⟩)).2
  linarith

/-! ### 8-Bit Binary Encoding (Table I) -/

/-- Extract the 8 binary bits `(b^1, ..., b^8)` of a natural number (index `0` = 1-LSB). -/
def toBits8 (x : ℕ) : Fin 8 → Bool := fun i ↦ x.testBit i.val

/-- Reconstruct a natural number from 8 binary bits `(b^1, ..., b^8)` (index `0` = 1-LSB). -/
def ofBits8 (b : Fin 8 → Bool) : ℕ := ∑ i : Fin 8, (b i).toNat * 2 ^ i.val

/-- Round-trip identity `ofBits8 (toBits8 x) = x` for every 8-bit integer `x < 256`. -/
theorem ofBits8_toBits8 {x : ℕ} (hx : x < 256) : ofBits8 (toBits8 x) = x := by
  have hbit : ∀ k : ℕ, (x.testBit k).toNat = (x / 2 ^ k) % 2 := fun k ↦ by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]
  rw [ofBits8, Fin.sum_univ_eight]
  change (x.testBit 0).toNat * 1 + (x.testBit 1).toNat * 2 + (x.testBit 2).toNat * 4 +
    (x.testBit 3).toNat * 8 + (x.testBit 4).toNat * 16 + (x.testBit 5).toNat * 32 +
    (x.testBit 6).toNat * 64 + (x.testBit 7).toNat * 128 = x
  simp only [hbit]
  omega

/-- Left-shifting an 8-bit integer `x ≤ 127` and inserting LSB `b` equals `2 * x + b.toNat`. -/
theorem ofBits8_leftShift {x : ℕ} (hx : x ≤ 127) (b : Bool) :
    ofBits8 (fun i : Fin 8 ↦ if i.val = 0 then b else toBits8 x ⟨i.val - 1, by omega⟩) =
      2 * x + b.toNat := by
  have h7 : x.testBit 7 = false := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : x / 2 ^ 7 = 0 := by omega
    rw [hdiv]
    rfl
  have hrec := ofBits8_toBits8 (x := x) (by omega)
  rw [ofBits8, Fin.sum_univ_eight] at hrec ⊢
  change (x.testBit 0).toNat * 1 + (x.testBit 1).toNat * 2 + (x.testBit 2).toNat * 4 +
    (x.testBit 3).toNat * 8 + (x.testBit 4).toNat * 16 + (x.testBit 5).toNat * 32 +
    (x.testBit 6).toNat * 64 + (x.testBit 7).toNat * 128 = x at hrec
  rw [h7] at hrec
  change b.toNat * 1 + (x.testBit 0).toNat * 2 + (x.testBit 1).toNat * 4 +
    (x.testBit 2).toNat * 8 + (x.testBit 3).toNat * 16 + (x.testBit 4).toNat * 32 +
    (x.testBit 5).toNat * 64 + (x.testBit 6).toNat * 128 = 2 * x + b.toNat
  simp only [Bool.toNat_false, zero_mul, add_zero] at hrec
  omega

/-- Right-shifting the left-shifted 8-bit word with MSB `false` recovers `toBits8 x` for
`x ≤ 127`. -/
theorem rightShift_leftShift_bits8 {x : ℕ} (hx : x ≤ 127) (b : Bool) :
    (fun i : Fin 8 ↦
      if h : i.val < 7 then
        (fun j : Fin 8 ↦ if j.val = 0 then b else toBits8 x ⟨j.val - 1, by omega⟩)
          ⟨i.val + 1, by omega⟩
      else false) = toBits8 x := by
  ext i
  by_cases hi : i.val < 7
  · simp [hi]
  · have hi7 : i.val = 7 := by omega
    rw [dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    simp only [toBits8, hi7, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : x / 2 ^ 7 = 0 := by omega
    rw [hdiv]
    rfl

/-! ### DE-SBED Encrypted-Domain Operations & Correctness (Sections III.B.4–7 & IV.A.1) -/

/-- Bit-by-bit LWE encryption of an 8-bit integer `x` (Section III.B.4). -/
def lweEncryptBits8 {n d q : ℕ} (pk : LWEPublicKey n d q) (x : ℕ)
    (ars : Fin 8 → Fin d → Bool) : Fin 8 → LWECiphertext n q :=
  fun i ↦ lweEncrypt pk (toBits8 x i) (ars i)

/-- Bit-by-bit LWE decryption of an 8-bit ciphertext word (Section III.B.6). -/
def lweDecryptBits8 {n q : ℕ} (s : Fin n → ZMod q)
    (cs : Fin 8 → LWECiphertext n q) : Fin 8 → Bool :=
  fun i ↦ lweDecrypt s (cs i)

/-- DE-SBED Step 1 (Section III.B.5): 1-position left shift of the encrypted difference word,
inserting `c_temp0 = Enc(0)` at the LSB position. -/
def desbedLeftShift {n q : ℕ} (ch : Fin 8 → LWECiphertext n q)
    (cTemp0 : LWECiphertext n q) : Fin 8 → LWECiphertext n q :=
  fun i ↦ if h : i.val = 0 then cTemp0 else ch ⟨i.val - 1, by omega⟩

/-- DE-SBED Step 2 (Section III.B.5): replace the LSB ciphertext with `c_bs = Enc(b_s)` to obtain
the marked encrypted difference `(c_{h'}^8, ..., c_{h'}^1) = (c_h^7, ..., c_h^1, c_bs)`. -/
def desbedEmbedBits {n q : ℕ} (ch : Fin 8 → LWECiphertext n q)
    (cbs : LWECiphertext n q) : Fin 8 → LWECiphertext n q :=
  fun i ↦ if h : i.val = 0 then cbs else ch ⟨i.val - 1, by omega⟩

/-- DE-SBED public-server encrypted-domain recovery (Section III.B.7, Steps 1–2): 1-position right
shift inserting `c_temp0 = Enc(0)` at the MSB position `(c_temp0, c_{h'}^8, ..., c_{h'}^2)`. -/
def desbedServerRecover {n q : ℕ} (ch' : Fin 8 → LWECiphertext n q)
    (cTemp0 : LWECiphertext n q) : Fin 8 → LWECiphertext n q :=
  fun i ↦ if h : i.val < 7 then ch' ⟨i.val + 1, by omega⟩ else cTemp0

/-- DE-SBED public-server encrypted-domain extraction (Section III.B.7): extract the LSB
ciphertext `c_{h'}^1` encrypting `b_s`. -/
def desbedServerExtract {n q : ℕ} (ch' : Fin 8 → LWECiphertext n q) : LWECiphertext n q :=
  ch' 0

/-- Step 2 replaces the LSB of Step 1's left-shifted ciphertext word. -/
theorem desbedEmbedBits_eq_replace_lsb {n q : ℕ} (ch : Fin 8 → LWECiphertext n q)
    (cTemp0 cbs : LWECiphertext n q) :
    desbedEmbedBits ch cbs =
      fun i ↦ if i.val = 0 then cbs else desbedLeftShift ch cTemp0 i := by
  funext i
  by_cases hi : i.val = 0 <;> simp [desbedEmbedBits, desbedLeftShift, hi]

/-- Direct decryption of a DE-SBED marked ciphertext produces the exact spatial-domain DE expanded
difference `h' = 2 h + b_s` and unmodified mean `l` (Sections III.B.5–6). -/
theorem desbed_direct_decrypt_eq_deEmbed {n d q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    {X Y : ℤ} (hX : 0 ≤ X ∧ X ≤ 255) (hY : 0 ≤ Y ∧ Y ≤ 255) (hXY : Y ≤ X)
    (b : Bool) (hexp : |deEmbedDiff (deDiff X Y) b| ≤ deOverflowBound (deMean X Y))
    (arH arL : Fin 8 → Fin d → Bool) (arB : Fin d → Bool)
    (heH : ∀ i, |intNoiseInner e (arH i)| < (q / 4 : ℕ))
    (heL : ∀ i, |intNoiseInner e (arL i)| < (q / 4 : ℕ))
    (heB : |intNoiseInner e arB| < (q / 4 : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ch := lweEncryptBits8 pk (deDiff X Y).toNat arH
    let cl := lweEncryptBits8 pk (deMean X Y).toNat arL
    let cbs := lweEncrypt pk b arB
    let ch' := desbedEmbedBits ch cbs
    (ofBits8 (lweDecryptBits8 s ch') : ℤ) = deEmbedDiff (deDiff X Y) b ∧
    (ofBits8 (lweDecryptBits8 s cl) : ℤ) = deMean X Y := by
  have hh0 : 0 ≤ deDiff X Y := by simp only [deDiff]; omega
  have hbounds := de_expandable_bits_bound hh0 hexp
  have hl0 : 0 ≤ deMean X Y := by simp only [deMean]; omega
  have hl255 : deMean X Y ≤ 255 := by simp only [deMean]; omega
  set pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
  have hdecH : ∀ i, lweDecrypt s (lweEncryptBits8 pk (deDiff X Y).toNat arH i) =
      toBits8 (deDiff X Y).toNat i := fun i ↦
    lweDecrypt_lweEncrypt_eq hq A s e (toBits8 (deDiff X Y).toNat i) (arH i) (heH i)
  have hdecL : ∀ i, lweDecrypt s (lweEncryptBits8 pk (deMean X Y).toNat arL i) =
      toBits8 (deMean X Y).toNat i := fun i ↦
    lweDecrypt_lweEncrypt_eq hq A s e (toBits8 (deMean X Y).toNat i) (arL i) (heL i)
  have hdecB : lweDecrypt s (lweEncrypt pk b arB) = b :=
    lweDecrypt_lweEncrypt_eq hq A s e b arB heB
  have hbitsH' : lweDecryptBits8 s
      (desbedEmbedBits (lweEncryptBits8 pk (deDiff X Y).toNat arH) (lweEncrypt pk b arB)) =
      fun i : Fin 8 ↦ if i.val = 0 then b
        else toBits8 (deDiff X Y).toNat ⟨i.val - 1, by omega⟩ := by
    ext i
    by_cases hi : i.val = 0
    · simp only [lweDecryptBits8, desbedEmbedBits, hi, ↓reduceDIte, ↓reduceIte, hdecB]
    · simp only [lweDecryptBits8, desbedEmbedBits, hi, ↓reduceDIte, ↓reduceIte, hdecH]
  have hbitsL : lweDecryptBits8 s (lweEncryptBits8 pk (deMean X Y).toNat arL) =
      toBits8 (deMean X Y).toNat := by
    ext i; exact hdecL i
  constructor
  · simp only [hbitsH']
    rw [ofBits8_leftShift (by omega) b]
    simp only [deEmbedDiff]
    omega
  · simp only [hbitsL]
    rw [ofBits8_toBits8 (by omega)]
    omega

/-- DE-SBED Case (a) private data extraction accuracy is 100% (Section III.B.6 & IV.A.1.a):
decrypting the marked ciphertext and applying `deExtractBit` recovers `b` exactly. -/
theorem desbed_private_extract_correct {n d q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    {X Y : ℤ} (hX : 0 ≤ X ∧ X ≤ 255) (hY : 0 ≤ Y ∧ Y ≤ 255) (hXY : Y ≤ X)
    (b : Bool) (hexp : |deEmbedDiff (deDiff X Y) b| ≤ deOverflowBound (deMean X Y))
    (arH : Fin 8 → Fin d → Bool) (arB : Fin d → Bool)
    (heH : ∀ i, |intNoiseInner e (arH i)| < (q / 4 : ℕ))
    (heB : |intNoiseInner e arB| < (q / 4 : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ch' := desbedEmbedBits (lweEncryptBits8 pk (deDiff X Y).toNat arH) (lweEncrypt pk b arB)
    deExtractBit (ofBits8 (lweDecryptBits8 s ch') : ℤ) = b := by
  have hdir := desbed_direct_decrypt_eq_deEmbed hq A s e hX hY hXY b hexp arH arH arB heH heH heB
  dsimp only at hdir ⊢
  rw [hdir.1, deExtractBit_deEmbedDiff]

/-- DE-SBED Case (a) private plaintext recovery is lossless (`PSNR₂ = ∞`, Sections III.B.6 &
IV.A.1.a): decrypting the marked ciphertext and applying DE recovery restores `(X, Y)` exactly. -/
theorem desbed_private_recover_correct {n d q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    {X Y : ℤ} (hX : 0 ≤ X ∧ X ≤ 255) (hY : 0 ≤ Y ∧ Y ≤ 255) (hXY : Y ≤ X)
    (b : Bool) (hexp : |deEmbedDiff (deDiff X Y) b| ≤ deOverflowBound (deMean X Y))
    (arH arL : Fin 8 → Fin d → Bool) (arB : Fin d → Bool)
    (heH : ∀ i, |intNoiseInner e (arH i)| < (q / 4 : ℕ))
    (heL : ∀ i, |intNoiseInner e (arL i)| < (q / 4 : ℕ))
    (heB : |intNoiseInner e arB| < (q / 4 : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ch' := desbedEmbedBits (lweEncryptBits8 pk (deDiff X Y).toNat arH) (lweEncrypt pk b arB)
    let cl := lweEncryptBits8 pk (deMean X Y).toNat arL
    let hRec := deRecoverDiff (ofBits8 (lweDecryptBits8 s ch') : ℤ)
    let lRec : ℤ := ofBits8 (lweDecryptBits8 s cl)
    deInvX lRec hRec = X ∧ deInvY lRec hRec = Y := by
  have hdir := desbed_direct_decrypt_eq_deEmbed hq A s e hX hY hXY b hexp arH arL arB heH heL heB
  dsimp only at hdir ⊢
  rw [hdir.1, hdir.2, deRecoverDiff_deEmbedDiff]
  exact de_inv_left X Y

/-- DE-SBED Case (b) public-server encrypted-domain recovery is lossless (`PSNR₃ = ∞`, Sections
III.B.7 & IV.A.1.a): decrypting the server-restored ciphertext restores `(X, Y)` directly without
spatial-domain DE recovery. -/
theorem desbed_server_recover_correct {n d q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    {X Y : ℤ} (hX : 0 ≤ X ∧ X ≤ 255) (hY : 0 ≤ Y ∧ Y ≤ 255) (hXY : Y ≤ X)
    (b : Bool) (hexp : |deEmbedDiff (deDiff X Y) b| ≤ deOverflowBound (deMean X Y))
    (arH arL : Fin 8 → Fin d → Bool) (arB ar0 : Fin d → Bool)
    (heH : ∀ i, |intNoiseInner e (arH i)| < (q / 4 : ℕ))
    (heL : ∀ i, |intNoiseInner e (arL i)| < (q / 4 : ℕ))
    (heB : |intNoiseInner e arB| < (q / 4 : ℕ))
    (he0 : |intNoiseInner e ar0| < (q / 4 : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ch' := desbedEmbedBits (lweEncryptBits8 pk (deDiff X Y).toNat arH) (lweEncrypt pk b arB)
    let cl := lweEncryptBits8 pk (deMean X Y).toNat arL
    let chRestored := desbedServerRecover ch' (lweEncrypt pk false ar0)
    let hRec : ℤ := ofBits8 (lweDecryptBits8 s chRestored)
    let lRec : ℤ := ofBits8 (lweDecryptBits8 s cl)
    deInvX lRec hRec = X ∧ deInvY lRec hRec = Y := by
  have hh0 : 0 ≤ deDiff X Y := by simp only [deDiff]; omega
  have hbounds := de_expandable_bits_bound hh0 hexp
  have hl0 : 0 ≤ deMean X Y := by simp only [deMean]; omega
  have hl255 : deMean X Y ≤ 255 := by simp only [deMean]; omega
  set pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
  have hdecH : ∀ i, lweDecrypt s (lweEncryptBits8 pk (deDiff X Y).toNat arH i) =
      toBits8 (deDiff X Y).toNat i := fun i ↦
    lweDecrypt_lweEncrypt_eq hq A s e (toBits8 (deDiff X Y).toNat i) (arH i) (heH i)
  have hdecL : ∀ i, lweDecrypt s (lweEncryptBits8 pk (deMean X Y).toNat arL i) =
      toBits8 (deMean X Y).toNat i := fun i ↦
    lweDecrypt_lweEncrypt_eq hq A s e (toBits8 (deMean X Y).toNat i) (arL i) (heL i)
  have hdecB : lweDecrypt s (lweEncrypt pk b arB) = b :=
    lweDecrypt_lweEncrypt_eq hq A s e b arB heB
  have hdec0 : lweDecrypt s (lweEncrypt pk false ar0) = false :=
    lweDecrypt_lweEncrypt_eq hq A s e false ar0 he0
  have hbitsRestored : lweDecryptBits8 s
      (desbedServerRecover
        (desbedEmbedBits (lweEncryptBits8 pk (deDiff X Y).toNat arH) (lweEncrypt pk b arB))
        (lweEncrypt pk false ar0)) = toBits8 (deDiff X Y).toNat := by
    have hr := rightShift_leftShift_bits8 (x := (deDiff X Y).toNat) (by omega) b
    rw [← hr]
    ext i
    by_cases hi : i.val < 7
    · simp only [lweDecryptBits8, desbedServerRecover, desbedEmbedBits, hi, ↓reduceDIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hdecH]
    · simp only [lweDecryptBits8, desbedServerRecover, hi, ↓reduceDIte, hdec0]
  have hbitsL : lweDecryptBits8 s (lweEncryptBits8 pk (deMean X Y).toNat arL) =
      toBits8 (deMean X Y).toNat := by
    ext i; exact hdecL i
  dsimp only
  rw [hbitsRestored, hbitsL, ofBits8_toBits8 (by omega), ofBits8_toBits8 (by omega)]
  have hH_eq : ((deDiff X Y).toNat : ℤ) = deDiff X Y := by omega
  have hL_eq : ((deMean X Y).toNat : ℤ) = deMean X Y := by omega
  rw [hH_eq, hL_eq]
  exact de_inv_left X Y

/-- DE-SBED Case (b) public-server encrypted-domain extraction accuracy is 100% (Sections III.B.7 &
IV.A.1.a): decrypting the extracted LSB ciphertext `c_{h'}^1` yields `b` directly. -/
theorem desbed_server_extract_correct {n d q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    (ch : Fin 8 → LWECiphertext n q) (b : Bool) (arB : Fin d → Bool)
    (heB : |intNoiseInner e arB| < (q / 4 : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    lweDecrypt s (desbedServerExtract (desbedEmbedBits ch (lweEncrypt pk b arB))) = b := by
  dsimp only [desbedServerExtract, desbedEmbedBits]
  exact lweDecrypt_lweEncrypt_eq hq A s e b arB heB

/-- Theoretical maximum embedding rate of DE-SBED (Sections IV.A.1.a & IV.C.2): with at most
`⌊numPixels / 2⌋` non-overlapping pairs and 1 embedded bit per available pair, the embedding rate
`EC / numPixels` is at most `1 / 2` (`0.5` bpp). -/
theorem desbed_max_embedding_rate {numPixels availablePairs : ℕ} (hpos : 0 < numPixels)
    (havail : availablePairs ≤ numPixels / 2) :
    (availablePairs : ℝ) / (numPixels : ℝ) ≤ 1 / 2 := by
  have hnum_pos : (0 : ℝ) < (numPixels : ℝ) := Nat.cast_pos.mpr hpos
  rw [div_le_div_iff₀ hnum_pos (by norm_num : (0 : ℝ) < 2)]
  have hle : 2 * availablePairs ≤ numPixels := by omega
  have hle' : ((2 * availablePairs : ℕ) : ℝ) ≤ (numPixels : ℝ) := Nat.cast_le.mpr hle
  push_cast at hle'
  linarith

/-- Key-distribution advantage of public-key RDH-ED over pairwise symmetric RDH-ED (Section I,
advantage (c)): among `n` parties, pairwise symmetric keys require `n (n - 1) / 2` keys (`O(n²)`)
versus `n` key pairs (`O(n)`), with strictly fewer keys for all `n ≥ 4`. -/
theorem symmetric_key_count_vs_public (n : ℕ) :
    n.choose 2 = n * (n - 1) / 2 ∧ (4 ≤ n → n < n.choose 2) := by
  refine ⟨Nat.choose_two_right n, fun hn ↦ ?_⟩
  rw [Nat.choose_two_right]
  have h1 : 2 * (n + 1) ≤ n * (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      have : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [this]
      nlinarith
  have h2 := Nat.div_add_mod (n * (n - 1)) 2
  omega

/-- Joint non-vacuity witness for DE-SBED on nontrivial grayscale pixels `(135, 130)`,
fidelity parameter `h_fid = 10`, and the paper's prime modulus `q = 57601`. -/
theorem desbed_nonvacuous :
    ∃ (A : Matrix (Fin 2) (Fin 3) (ZMod 57601)) (s : Fin 2 → ZMod 57601) (e : Fin 3 → ℤ)
      (arH arL : Fin 8 → Fin 3 → Bool) (arB ar0 : Fin 3 → Bool),
      let X : ℤ := 135
      let Y : ℤ := 130
      let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod 57601))
      let ch' := desbedEmbedBits (lweEncryptBits8 pk (deDiff X Y).toNat arH)
        (lweEncrypt pk true arB)
      let cl := lweEncryptBits8 pk (deMean X Y).toNat arL
      |deEmbedDiff (deDiff X Y) true| ≤ deOverflowBound (deMean X Y) ∧
      deDiff X Y ≤ 10 ∧
      deExtractBit (ofBits8 (lweDecryptBits8 s ch') : ℤ) = true ∧
      lweDecrypt s (desbedServerExtract ch') = true ∧
      deInvX (ofBits8 (lweDecryptBits8 s cl) : ℤ)
        (ofBits8 (lweDecryptBits8 s (desbedServerRecover ch' (lweEncrypt pk false ar0))) : ℤ) =
        X := by
  let A : Matrix (Fin 2) (Fin 3) (ZMod 57601) :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  let s : Fin 2 → ZMod 57601 := fun i ↦ if i.val = 0 then 17 else 42
  let e : Fin 3 → ℤ := fun j ↦ if j.val = 0 then 3 else -2
  let ar : Fin 3 → Bool := fun j ↦ j.val = 0 || j.val = 1
  have hnoise : |intNoiseInner e ar| < (57601 / 4 : ℕ) := by
    rw [intNoiseInner_eq_sum]
    simp [e, ar, Fin.sum_univ_three]
  have hexp : |deEmbedDiff (deDiff 135 130) true| ≤ deOverflowBound (deMean 135 130) := by
    simp [deEmbedDiff, deDiff, deOverflowBound, deMean]
  have hpriv := desbed_private_extract_correct (by omega) A s e
    (X := 135) (Y := 130) (by omega) (by omega) (by omega) true hexp
    (fun _ ↦ ar) ar (fun _ ↦ hnoise) hnoise
  have hsrvExt := desbed_server_extract_correct (by omega) A s e
    (lweEncryptBits8 (lweKeyGenPublic A s (fun j ↦ (e j : ZMod 57601)))
      (deDiff 135 130).toNat (fun _ ↦ ar)) true ar hnoise
  have hsrvRec := desbed_server_recover_correct (by omega) A s e
    (X := 135) (Y := 130) (by omega) (by omega) (by omega) true hexp
    (fun _ ↦ ar) (fun _ ↦ ar) ar ar (fun _ ↦ hnoise) (fun _ ↦ hnoise) hnoise hnoise
  exact ⟨A, s, e, fun _ ↦ ar, fun _ ↦ ar, ar, ar, hexp, by simp [deDiff],
    hpriv, hsrvExt, hsrvRec.1⟩

end Papers.arxiv_2208_14510
