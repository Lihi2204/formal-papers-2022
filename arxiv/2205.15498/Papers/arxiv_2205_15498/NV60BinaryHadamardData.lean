module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Araya, Masaaki Harada, Koji
   Momihara, "Hadamard matrices related to a certain series of ternary self-dual codes",
   arXiv:2205.15498v1, https://arxiv.org/abs/2205.15498, DOI:
   https://doi.org/10.1007/s10623-022-01127-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.HadamardMatrix.QuadrupleProfile
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Binary Hadamard Matrix $B_{NV,2}$ and Order-60 Bitmask Verification

Formalizes `B_{NV,2}` and `H_{NV,2}` from Figure 2 of Section 4 of `arXiv:2205.15498v1`
(lines 853–909), verified `UInt64` row masks, `popCount60`, `isHadamard_hNV2`, and
`hNV2_quadrupleDot_witness` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_15498

/-! ### 1. Octal Row Masks and Matrix Definitions for $B_{NV,2}$ and $H_{NV,2}$ -/

/-- The 60 octal row masks of `B_{NV,2}` (Figure 2), MSB-first with col `j` at bit `59 - j`. -/
@[expose] def bNV2OctalMasks (i : Fin 60) : UInt64 := #[
  0o77777777773777777777, 0o00000000003777777777, 0o77101523240306056672, 0o76203246510614135564,
  0o02213634751312602371, 0o02747172112540476254, 0o74406515231430273350, 0o04274717212254047625,
  0o04427471722625404762, 0o72476203242720614135, 0o72465174401355641430, 0o05716364221301174531,
  0o71015232473060566720, 0o07172110570476254530, 0o07504427473712625404, 0o10442747171262540476,
  0o10571636420530117453, 0o11057163641453011745, 0o65174406511641430273, 0o65152371012733503060,
  0o64762032463206141355, 0o64651744063556414302, 0o13634750442602371262, 0o63710152321030605667,
  0o63247620322672061413, 0o62032465172141355641, 0o16364221361174531260, 0o17163642213011745312,
  0o17211057163625453011, 0o60324651741413556414, 0o57440651520143027335, 0o21105716362545301174,
  0o21363475041260237126, 0o22136347503126023712, 0o55237101523350306056, 0o55232476200566720614,
  0o23475044270237126254, 0o23642213631745312602, 0o24221363470531260237, 0o52371015233503060566,
  0o52324762031667206141, 0o51744065152414302733, 0o51523710153335030605, 0o27471721101404762545,
  0o50152324760605667206, 0o47620324652061413556, 0o46517440651564143027, 0o46515237100273350306,
  0o31636422130117453126, 0o31721105710762545301, 0o32110571632254530117, 0o44065152370302733503,
  0o43246517440135564143, 0o34717211050047625453, 0o34750442742371262540, 0o35044274713126254047,
  0o41523247622056672061, 0o36347504422023712625, 0o36422136343453126023, 0o40651523713027335030
].getD i.1 0

/-- Decode a 60-bit `UInt64` row mask (MSB-first at bit `59 - j.1`) to a `±1`-valued row. -/
@[expose] def pmOneRowOfMask (u : UInt64) (j : Fin 60) : ℤ :=
  if u.toNat.testBit (59 - j.1) then 1 else -1
theorem pmOneRowOfMask_def :
    pmOneRowOfMask = fun u j ↦ if u.toNat.testBit (59 - j.1) then (1 : ℤ) else -1 := rfl
@[simp, grind =] theorem pmOneRowOfMask_apply (u : UInt64) (j : Fin 60) :
    pmOneRowOfMask u j = if u.toNat.testBit (59 - j.1) then 1 else -1 := rfl

/-- The `60 × 60` binary Hadamard matrix `B_{NV,2}` over `ZMod 2`. -/
@[expose] def binaryHadamardBNV2 : Matrix (Fin 60) (Fin 60) (ZMod 2) :=
  Matrix.of fun i j ↦ if (bNV2OctalMasks i).toNat.testBit (59 - j.1) then 1 else 0
theorem binaryHadamardBNV2_def : binaryHadamardBNV2 =
    Matrix.of fun i j ↦ if (bNV2OctalMasks i).toNat.testBit (59 - j.1) then 1 else 0 := rfl
@[simp, grind =] theorem binaryHadamardBNV2_apply (i j : Fin 60) : binaryHadamardBNV2 i j =
    if (bNV2OctalMasks i).toNat.testBit (59 - j.1) then 1 else 0 := rfl

/-- The `60 × 60` `±1` Hadamard matrix `H_{NV,2}` over `ℤ`. -/
@[expose] def hNV2 : Matrix (Fin 60) (Fin 60) ℤ :=
  Matrix.of fun i j ↦ pmOneRowOfMask (bNV2OctalMasks i) j
theorem hNV2_def : hNV2 = Matrix.of fun i j ↦ pmOneRowOfMask (bNV2OctalMasks i) j := rfl
@[simp, grind =] theorem hNV2_apply (i j : Fin 60) :
    hNV2 i j = pmOneRowOfMask (bNV2OctalMasks i) j := rfl

/-- Relationship `B_{NV,2} = (H_{NV,2} + J) / 2` as `2 * val(B_{NV,2}) - 1 = H_{NV,2}`. -/
theorem two_mul_val_binaryHadamardBNV2_sub_one (i j : Fin 60) :
    2 * ((binaryHadamardBNV2 i j).val : ℤ) - 1 = hNV2 i j := by
  simp only [binaryHadamardBNV2_apply, hNV2_apply, pmOneRowOfMask_apply]
  cases (bNV2OctalMasks i).toNat.testBit (59 - j.1) <;> simp [ZMod.val_one]

/-! ### 2. Verified 15-Nibble Population Count and Bitmask Dot/Quadruple-Dot Formulas -/

/-- Population count of the lower 60 bits of `u : UInt64` via 15 four-bit nibble lookups. -/
@[expose] def popCount60 (u : UInt64) : ℕ :=
  let nib : ℕ → ℕ
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3 | 8 => 1
    | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4 | _ => 0
  let n := u.toNat
  nib (n % 16) + nib (n / 0x10 % 16) + nib (n / 0x100 % 16) + nib (n / 0x1000 % 16) +
    nib (n / 0x10000 % 16) + nib (n / 0x100000 % 16) + nib (n / 0x1000000 % 16) +
    nib (n / 0x10000000 % 16) + nib (n / 0x100000000 % 16) + nib (n / 0x1000000000 % 16) +
    nib (n / 0x10000000000 % 16) + nib (n / 0x100000000000 % 16) +
    nib (n / 0x1000000000000 % 16) + nib (n / 0x10000000000000 % 16) +
    nib (n / 0x100000000000000 % 16)

private def nib4 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3 | 8 => 1
  | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4 | _ => 0

private lemma nib4_eq_sum_testBit (x : ℕ) (hx : x < 16) :
    nib4 x = ∑ r : Fin 4, if x.testBit r.1 then 1 else 0 :=
  (by decide : ∀ y : Fin 16, nib4 y.1 = ∑ r : Fin 4, if y.1.testBit r.1 then 1 else 0) ⟨x, hx⟩

private lemma sum_fin60_testBit_eq_popCount60 (u : UInt64) :
    (∑ k : Fin 60, if u.toNat.testBit k.1 then (1 : ℕ) else 0) = popCount60 u := by
  have hsplit : (∑ k : Fin 60, if u.toNat.testBit k.1 then (1 : ℕ) else 0) =
      ∑ q : Fin 15, ∑ r : Fin 4, if u.toNat.testBit (4 * q.1 + r.1) then 1 else 0 :=
    (Fintype.sum_equiv (finProdFinEquiv (m := 15) (n := 4)) _ _ fun p ↦ by
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]).symm.trans (Fintype.sum_prod_type' _)
  have hq (q : Fin 15) : (∑ r : Fin 4, if u.toNat.testBit (4 * q.1 + r.1) then 1 else 0) =
      nib4 ((u.toNat / 16 ^ q.1) % 16) := by
    rw [nib4_eq_sum_testBit _ (Nat.mod_lt _ (by decide))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true r.2,
      Bool.true_and, ← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.add_comm (4 * q.1)]
  rw [hsplit]; simp_rw [hq, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  simp only [Nat.reducePow, Nat.div_one, ← add_assoc]; rfl

private lemma sum_neg_one_ite_testBit (w : UInt64) :
    (∑ j : Fin 60, if w.toNat.testBit (59 - j.1) then (-1 : ℤ) else 1) =
      60 - 2 * (popCount60 w : ℤ) := by
  have hpop : (∑ j : Fin 60, if w.toNat.testBit (59 - j.1) then (1 : ℤ) else 0) =
      popCount60 w := by
    rw [← sum_fin60_testBit_eq_popCount60 w, Nat.cast_sum]
    exact Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ by
      cases h : w.toNat.testBit (59 - j.1) <;> simp [Fin.rev, h]
  rw [show (∑ j : Fin 60, if w.toNat.testBit (59 - j.1) then (-1 : ℤ) else 1) =
      ∑ j : Fin 60, (1 - 2 * if w.toNat.testBit (59 - j.1) then (1 : ℤ) else 0) from
    Finset.sum_congr rfl fun j _ ↦ by cases w.toNat.testBit (59 - j.1) <;> norm_num,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hpop]; simp

/-- Quadruple dot product of four `±1` rows decoded from `UInt64` masks. -/
theorem pmOneRowOfMask_quadrupleDot (u₁ u₂ u₃ u₄ : UInt64) :
    ∑ j : Fin 60,
        pmOneRowOfMask u₁ j * pmOneRowOfMask u₂ j * pmOneRowOfMask u₃ j * pmOneRowOfMask u₄ j =
      60 - 2 * (popCount60 (u₁ ^^^ u₂ ^^^ u₃ ^^^ u₄) : ℤ) := by
  rw [← sum_neg_one_ite_testBit (u₁ ^^^ u₂ ^^^ u₃ ^^^ u₄)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pmOneRowOfMask_apply, UInt64.toNat_xor, Nat.testBit_xor]
  cases u₁.toNat.testBit (59 - j.1) <;> cases u₂.toNat.testBit (59 - j.1) <;>
    cases u₃.toNat.testBit (59 - j.1) <;> cases u₄.toNat.testBit (59 - j.1) <;> decide

/-- Dot product of two `±1` rows decoded from `UInt64` masks via `popCount60 (u ^^^ v)`. -/
theorem pmOneRowOfMask_dotProduct (u v : UInt64) :
    ∑ j : Fin 60, pmOneRowOfMask u j * pmOneRowOfMask v j =
      60 - 2 * (popCount60 (u ^^^ v) : ℤ) := by
  simpa [pmOneRowOfMask_apply] using pmOneRowOfMask_quadrupleDot u v 0 0

/-! ### 3. Encoding a `±1` Row of Length 60 into a `UInt64` Bitmask -/

/-- Encode `r : Fin 60 → ℤ` as a 60-bit `UInt64` mask (`1` becomes bit `1` at `59 - j.1`). -/
@[expose] def maskOfRow60 (r : Fin 60 → ℤ) : UInt64 :=
  UInt64.ofNat (Fin.foldl 60 (fun acc j ↦ 2 * acc + if r j = 1 then 1 else 0) 0)

private lemma foldl_two_mul_add_lt (n : ℕ) (r : Fin n → ℤ) :
    Fin.foldl n (fun acc j ↦ 2 * acc + if r j = 1 then 1 else 0) 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, pow_succ']; have := ih (fun j ↦ r j.castSucc); split_ifs <;> omega

private lemma testBit_foldl_two_mul_add (n : ℕ) (r : Fin n → ℤ) (j : Fin n) :
    (Fin.foldl n (fun acc k ↦ 2 * acc + if r k = 1 then 1 else 0) 0).testBit (n - 1 - j.1) =
      decide (r j = 1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    set acc := Fin.foldl m (fun acc k ↦ 2 * acc + if r k.castSucc = 1 then 1 else 0) 0
    by_cases hlast : j.1 = m
    · obtain rfl : j = Fin.last m := Fin.ext hlast
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self]; split_ifs with hr <;> simp [hr]
    · let k : Fin m := ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hlast⟩
      rw [show m + 1 - 1 - j.1 = (m - 1 - k.1) + 1 by dsimp [k]; omega, Nat.testBit_add_one,
        show (2 * acc + if r (Fin.last m) = 1 then 1 else 0) / 2 = acc by split_ifs <;> omega]
      exact ih (fun i ↦ r i.castSucc) k

/-- Decoding `maskOfRow60 r` recovers every entry of a `±1` row `r : Fin 60 → ℤ`. -/
theorem pmOneRowOfMask_maskOfRow60 {r : Fin 60 → ℤ} (hr : ∀ j, r j = 1 ∨ r j = -1) (j : Fin 60) :
    pmOneRowOfMask (maskOfRow60 r) j = r j := by
  have hlt : Fin.foldl 60 (fun acc k ↦ 2 * acc + if r k = 1 then 1 else 0) 0 < 2 ^ 64 :=
    (foldl_two_mul_add_lt 60 r).trans (by norm_num)
  rw [pmOneRowOfMask_apply, maskOfRow60, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt,
    testBit_foldl_two_mul_add 60 r j]
  rcases hr j with h | h <;> simp [h]

/-! ### 4. Verification of Row 0, `±1` Entries, Hadamard Orthogonality, and Quadruple Dot -/

/-- Row `0` of `H_{NV,2}` has `-1` at column `30` and `1` elsewhere (`main.tex:863-867`). -/
theorem hNV2_row_zero_eq : hNV2 0 30 = -1 ∧ ∀ j : Fin 60, j ≠ 30 → hNV2 0 j = 1 :=
  ⟨by decide, by decide⟩

/-- Every entry of `H_{NV,2}` lies in `{-1, 1}`. -/
theorem isPmOne_hNV2 : hNV2.IsPmOne := fun i j ↦ by
  rw [hNV2_apply, pmOneRowOfMask_apply]; split_ifs <;> simp

private def packFwd (n : ℕ) : ℕ → ℕ
  | 0 => 0 | s + 1 => 64 * packFwd (n / 2) s + n % 2
private def packRevAux (n acc : ℕ) : ℕ → ℕ
  | 0 => acc | s + 1 => packRevAux (n / 2) (64 * acc + n % 2) s

private lemma packFwd_succ (n m : ℕ) :
    packFwd n (m + 1) = packFwd n m + (if n.testBit m then 1 else 0) * 64 ^ m := by
  induction m generalizing n with
  | zero => rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [packFwd, h, Nat.testBit_zero]
  | succ k ih => rw [packFwd, ih (n / 2), Nat.testBit_succ]; rw [packFwd]; ring

private lemma packRevAux_succ (n acc m : ℕ) :
    packRevAux n acc (m + 1) = 64 * packRevAux n acc m + (if n.testBit m then 1 else 0) := by
  induction m generalizing n acc with
  | zero => rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [packRevAux, h]
  | succ k ih => rw [packRevAux, ih (n / 2), Nat.testBit_succ]; rfl

private lemma packFwd_bound (n m : ℕ) : 63 * packFwd n m ≤ 64 ^ m - 1 := by
  induction m with
  | zero => simp [packFwd]
  | succ k ih =>
    rw [packFwd_succ, mul_add, pow_succ']
    have h1 : 1 ≤ 64 ^ k := Nat.one_le_pow k 64 (by decide)
    have h2 : (if n.testBit k then 1 else 0) * 64 ^ k ≤ 64 ^ k := by split_ifs <;> simp
    omega

private lemma pack_step_bound (k L F X : ℕ)
    (hL : 63 * L ≤ (k + 1) * (X - 1)) (hF : 63 * F ≤ 64 * X - 1) :
    63 * (64 * L + F) ≤ (k + 2) * (64 * X - 1) := by
  have h1 : 64 * (63 * L) ≤ (k + 1) * (64 * X - 1) := (Nat.mul_le_mul_left 64 hL).trans <| by
    rw [← mul_assoc, mul_comm 64, mul_assoc, Nat.mul_sub_left_distrib, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by decide) _)
  calc 63 * (64 * L + F) = 64 * (63 * L) + 63 * F := by ring
    _ ≤ (k + 1) * (64 * X - 1) + (64 * X - 1) := Nat.add_le_add h1 hF
    _ = (k + 2) * (64 * X - 1) := by ring

private lemma pack_prod_decomp (u v m : ℕ) : ∃ lo hi : ℕ,
    packRevAux u 0 (m + 1) * packFwd v (m + 1) =
      lo + ((∑ k ∈ Finset.range (m + 1),
        (if u.testBit k then 1 else 0) * (if v.testBit k then 1 else 0)) + 64 * hi) * 64 ^ m ∧
      63 * lo ≤ (m + 1) * (64 ^ m - 1) := by
  induction m with
  | zero =>
    refine ⟨0, 0, ?_, by simp⟩
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [packRevAux, packFwd, hu, hv]
  | succ k ih =>
    rcases ih with ⟨lo, hi, hprod, hlo⟩
    let a := if u.testBit (k + 1) then 1 else 0; let b := if v.testBit (k + 1) then 1 else 0
    refine ⟨64 * lo + a * packFwd v (k + 1), hi + packRevAux u 0 (k + 1) * b, ?_, ?_⟩
    · rw [packRevAux_succ, packFwd_succ, Finset.sum_range_succ, mul_add, add_mul, add_mul,
        mul_assoc 64, hprod]
      dsimp only [a, b]; rw [pow_succ']; ring
    · rw [pow_succ', show k + 1 + 1 = k + 2 by ring]
      refine pack_step_bound k lo (a * packFwd v (k + 1)) (64 ^ k) hlo ?_
      have ha : a * packFwd v (k + 1) ≤ packFwd v (k + 1) := by dsimp only [a]; split_ifs <;> simp
      exact (Nat.mul_le_mul_left 63 ha).trans
        ((packFwd_bound v (k + 1)).trans_eq (by rw [pow_succ']))

private lemma pack_popCount60_xor (u v : UInt64) :
    popCount60 (u ^^^ v) + 2 * (((packRevAux u.toNat 0 60 * packFwd v.toNat 60) / 64 ^ 59) % 64) =
      popCount60 u + popCount60 v := by
  rcases pack_prod_decomp u.toNat v.toNat 59 with ⟨lo, hi, hprod, hlo⟩
  have hlt : lo < 64 ^ 59 := Nat.lt_of_mul_lt_mul_left <|
    (hlo.trans (Nat.mul_le_mul_left 60 (Nat.sub_le _ 1))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide : 60 < 63) (by positivity))
  have hd : (∑ k ∈ Finset.range 60,
      (if u.toNat.testBit k then 1 else 0) * (if v.toNat.testBit k then 1 else 0)) < 64 :=
    lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> decide)
      (by simp : (∑ _k ∈ Finset.range 60, 1) < 64)
  rw [hprod, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, ← Fin.sum_univ_eq_sum_range,
    ← sum_fin60_testBit_eq_popCount60 (u ^^^ v), ← sum_fin60_testBit_eq_popCount60 u,
    ← sum_fin60_testBit_eq_popCount60 v, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [UInt64.toNat_xor, Nat.testBit_xor]
  cases u.toNat.testBit k.1 <;> cases v.toNat.testBit k.1 <;> decide

private def checkPairs (base : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | x :: xs =>
      xs.all (fun y ↦ 30 + 2 * (((x.1 * y.2.1) / base) % 64) == x.2.2 + y.2.2) &&
        checkPairs base xs

private lemma checkPairs_true {base : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, checkPairs base l = true →
    l.Pairwise (fun x y ↦ 30 + 2 * (((x.1 * y.2.1) / base) % 64) = x.2.2 + y.2.2)
  | [], _ => .nil
  | _ :: _, h => by
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact List.pairwise_cons.mpr ⟨h.1, checkPairs_true h.2⟩

private lemma popCount60_bNV2OctalMasks_xor :
    ∀ i j : Fin 60, i ≠ j → popCount60 (bNV2OctalMasks i ^^^ bNV2OctalMasks j) = 30 := by
  have hall : checkPairs (64 ^ 59) (List.ofFn fun i : Fin 60 ↦
      (packRevAux (bNV2OctalMasks i).toNat 0 60, packFwd (bNV2OctalMasks i).toNat 60,
        popCount60 (bNV2OctalMasks i))) = true := by decide +kernel
  have hpair := List.pairwise_iff_getElem.mp (checkPairs_true hall)
  have step (a b : Fin 60) (hab : a.1 < b.1) :
      popCount60 (bNV2OctalMasks a ^^^ bNV2OctalMasks b) = 30 := by
    have h := hpair a.1 b.1 (by simp) (by simp) hab; simp only [List.getElem_ofFn, Fin.eta] at h
    exact Nat.add_right_cancel ((pack_popCount60_xor _ _).trans h.symm)
  intro i j hij
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (step i j) fun h ↦
    by rw [UInt64.xor_comm]; exact step j i h

/-- `H_{NV,2}` is an integer Hadamard matrix of order `60`. -/
theorem isHadamard_hNV2 : hNV2.IsHadamard := by
  rw [Matrix.isHadamard_int_iff_isPmOne]; refine ⟨isPmOne_hNV2, ?_⟩
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, hNV2_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pmOneRowOfMask_dotProduct]
  rcases eq_or_ne i j with rfl | hij
  · simp [show popCount60 0 = 0 by decide]
  · simp [hij, popCount60_bNV2OctalMasks_xor i j hij]

/-- Rows `0, 2, 4, 36` of `H_{NV,2}` have quadruple dot product `28`. -/
theorem hNV2_quadrupleDot_witness : hNV2.quadrupleDot 0 2 4 36 = 28 := by
  simp only [Matrix.quadrupleDot_apply, hNV2_apply, pmOneRowOfMask_quadrupleDot]; decide

end Papers.arxiv_2205_15498
