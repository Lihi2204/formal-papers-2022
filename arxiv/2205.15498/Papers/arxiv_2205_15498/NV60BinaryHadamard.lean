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

public import PaperLib.Combinatorics.HadamardMatrix.QuadrupleProfile
public import Papers.arxiv_2205_15498.HadamardCharacterization
public import Papers.arxiv_2205_15498.NV60BinaryHadamardData

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Binary Hadamard Matrix $H_{NV,2}$, Self-Dual Code $NV_{60}$, and Inequivalence with $H_{NV,1}$

Formalizes Section 4 of `arXiv:2205.15498v1` (`main.tex:791-915`, Proposition at lines 837–841)
under standard Lean axioms: `hNV2OnNV` (`isHadamard_hNV2OnNV`), ternary code membership and
generation (`hNV2OnNV_row_cast_mem_nvCode60`, `hammingNorm_hNV2OnNV_row`,
`generatedBy_hNV2OnNV_eq_nvCode60`), quadruple-dot separation (`hNV2OnNV_quadrupleDot_witness`
`= 28`, `abs_quadrupleDot_nvHadamard29_le` `≤ 20`), `not_isHadamardEquiv_hNV2OnNV_nvHadamard29`,
and `nvCode60_contains_two_inequivalent_hadamard`.
-/

public section

namespace Papers.arxiv_2205_15498

open scoped BigOperators Matrix OnePoint

local instance instFactPrime29BNV2 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-! ### 1. Index Bijection `equivFin60BNV2` and Hadamard Matrix `hNV2OnNV` -/

/-- Canonical index bijection `Bool × OnePoint (ZMod 29) ≃ Fin 60`: `(false, ∞) ↦ 0`,
`(false, coe x) ↦ 1 + x.val`, `(true, ∞) ↦ 30`, `(true, coe x) ↦ 31 + x.val`. -/
@[expose] def equivFin60BNV2 : Bool × OnePoint (ZMod 29) ≃ Fin 60 where
  toFun
    | (false, ∞) => 0 | (false, (x : ZMod 29)) => ⟨1 + x.val, by have := x.val_lt; omega⟩
    | (true, ∞) => 30 | (true, (x : ZMod 29)) => ⟨31 + x.val, by have := x.val_lt; omega⟩
  invFun j :=
    if j.1 < 30 then (false, if j.1 = 0 then ∞ else (((j.1 - 1 : ℕ) : ZMod 29) : _))
    else (true, if j.1 = 30 then ∞ else (((j.1 - 31 : ℕ) : ZMod 29) : _))
  left_inv q := by
    rcases q with ⟨_ | _, u⟩ <;> cases u using OnePoint.rec with
    | infty => rfl
    | coe x =>
      have := x.val_lt; simp [show 1 + x.val < 30 by omega,
        show ¬ 31 + x.val < 30 by omega, show 31 + x.val ≠ 30 by omega]
  right_inv j := Fin.ext (by
    by_cases h30 : j.1 < 30
    · by_cases h0 : j.1 = 0; · simp [h0]
      simp [h30, h0, ZMod.val_natCast_of_lt (by omega : j.1 - 1 < 29)]; omega
    · by_cases h30' : j.1 = 30; · simp [h30']
      simp [h30, h30', ZMod.val_natCast_of_lt (by omega : j.1 - 31 < 29)]; omega)

@[simp, grind =] theorem equivFin60BNV2_false_infty : equivFin60BNV2 (false, ∞) = 0 := rfl
@[simp, grind =] theorem equivFin60BNV2_false_coe (x : ZMod 29) :
    (equivFin60BNV2 (false, (x : OnePoint (ZMod 29)))).1 = 1 + x.val := rfl
@[simp, grind =] theorem equivFin60BNV2_true_infty : equivFin60BNV2 (true, ∞) = 30 := rfl
@[simp, grind =] theorem equivFin60BNV2_true_coe (x : ZMod 29) :
    (equivFin60BNV2 (true, (x : OnePoint (ZMod 29)))).1 = 31 + x.val := rfl

/-- `H_{NV,2}` reindexed onto `Bool × OnePoint (ZMod 29)` via `equivFin60BNV2`. -/
@[expose] def hNV2OnNV : Matrix (Bool × OnePoint (ZMod 29)) (Bool × OnePoint (ZMod 29)) ℤ :=
  hNV2.submatrix equivFin60BNV2 equivFin60BNV2
theorem hNV2OnNV_def : hNV2OnNV = hNV2.submatrix equivFin60BNV2 equivFin60BNV2 := rfl
@[simp, grind =] theorem hNV2OnNV_apply (i j : Bool × OnePoint (ZMod 29)) :
    hNV2OnNV i j = hNV2 (equivFin60BNV2 i) (equivFin60BNV2 j) := rfl

/-- `hNV2OnNV` is an integer Hadamard matrix of order `60`. -/
theorem isHadamard_hNV2OnNV : hNV2OnNV.IsHadamard :=
  (Matrix.IsHadamardEquiv.of_submatrix_equiv equivFin60BNV2 equivFin60BNV2 hNV2).isHadamard
    isHadamard_hNV2

/-! ### 2. `UInt64` Row Masks for `H_{NV,1}`, Ternary Code Membership, and Generation -/

private def h1OctalMasksList : List UInt64 := [
  0o77777777774000000000, 0o30152324766167322107, 0o14065152377073551043, 0o26032465177435664421,
  0o33015232477616732210, 0o35406515235707355104, 0o36603246514743566442, 0o37301523244361673221,
  0o17540651526170735510, 0o07660324655074356644, 0o23730152324436167322, 0o11754065154217073551,
  0o24766032466107435664, 0o12373015235043616732, 0o25175406514421707355, 0o32476603246210743566,
  0o15237301525104361673, 0o06517540656442170735, 0o23247660327221074356, 0o11523730155510436167,
  0o24651754066644217073, 0o12324766037322107435, 0o25152373017551043616, 0o32465175405664421707,
  0o15232476606732210743, 0o06515237307355104361, 0o03246517547566442170, 0o01523247665673221074,
  0o00651523734735510436, 0o20324651754356644217, 0o00000000004000000000, 0o41673221076762545301,
  0o60735510437371262540, 0o70356644215574531260, 0o74167322104676254530, 0o56073551044337126254,
  0o47035664424157453126, 0o43416732214067625453, 0o61607355106033712625, 0o50703566447015745312,
  0o44341673225406762545, 0o42160735516603371262, 0o61070356645301574531, 0o50434167326540676254,
  0o44216073555260337126, 0o62107035664530157453, 0o51043416736254067625, 0o64421607357126033712,
  0o72210703565453015745, 0o55104341676625406762, 0o66442160735312603371, 0o73221070356545301574,
  0o75510434165262540676, 0o56644216074531260337, 0o67322107036254530157, 0o73551043417126254067,
  0o75664421607453126033, 0o56732210707625453015, 0o47355104347712625406, 0o43566442165745312603]
private def h1OctalMasks (i : Fin 60) : UInt64 := h1OctalMasksList.getD i.1 0
private def nv29IntList : List ℤ :=
  [0, 1, 0, 0, -1, -1, -1, 1, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, -1, 1, 1, 1, 0, 0, -1]
private lemma quarticEntry_29 (x : ZMod 29) : quarticEntry 29 x = nv29IntList.getD x.val 0 := by
  rw [quarticEntry_eq_ite_pow (by decide : 29 % 8 = 5)]
  exact (by decide +kernel : ∀ y : ZMod 29, (if y = 0 then (0 : ℤ) else if y ^ 7 = 1 then 1
    else if y ^ 7 = -1 then -1 else 0) = nv29IntList.getD y.val 0) x

private def nvHadamard29Dec (p q : Bool × OnePoint (ZMod 29)) : ℤ :=
  match p.2, q.2 with
  | ∞, ∞ => if p.1 = q.1 then 1 else if p.1 then -1 else 1
  | ∞, (_ : ZMod 29) => if p.1 = q.1 then (if p.1 then -1 else 1) else -1
  | (_ : ZMod 29), ∞ => if p.1 then 1 else if q.1 then 1 else -1
  | (x : ZMod 29), (y : ZMod 29) =>
    let dx := nv29IntList.getD (y - x).val 0; let dy := nv29IntList.getD (2 * (y - x)).val 0
    let d0 : ℤ := if x = y then 1 else 0
    match p.1, q.1 with
    | false, false => dx + dy + d0 | false, true => dy - dx + d0
    | true, false => dy - dx - d0 | true, true => -dx - dy + d0

private lemma nvHadamard_eq_nvHadamard29Dec (p q : Bool × OnePoint (ZMod 29)) :
    nvHadamard 29 1 p q = nvHadamard29Dec p q := by
  have hns (x y : ZMod 29) : quarticEntry 29 (x - y) = -quarticEntry 29 (y - x) := by
    rw [show x - y = -(y - x) by ring, quarticEntry_neg (by decide : 29 % 8 = 5)]
  have hn2s (x y : ZMod 29) :
      quarticEntry 29 (2 * (x - y)) = -quarticEntry 29 (2 * (y - x)) := by
    rw [show 2 * (x - y) = -(2 * (y - x)) by ring, quarticEntry_neg (by decide : 29 % 8 = 5)]
  rcases p with ⟨b₁, u⟩; rcases q with ⟨b₂, v⟩
  cases u using OnePoint.rec <;> cases v using OnePoint.rec <;> cases b₁ <;> cases b₂
  all_goals try (simp [nvHadamard29Dec]; done)
  · rename_i x y
    simp only [nvHadamard29Dec, nvHadamard_false_false, one_smul, Matrix.add_apply,
      Matrix.sub_apply, nvMatrixX_coe_coe, rXMatrix_apply, Matrix.transpose_apply,
      nvMatrixY_coe_coe, rYMatrix_apply, Matrix.one_apply, OnePoint.coe_eq_coe]
    rw [hn2s x y, quarticEntry_29, quarticEntry_29]; split_ifs <;> ring
  · rename_i x y
    simp only [nvHadamard29Dec, nvHadamard_false_true, one_smul, Matrix.add_apply,
      nvMatrixY_coe_coe, rYMatrix_apply, Matrix.transpose_apply, nvMatrixX_coe_coe,
      rXMatrix_apply, Matrix.one_apply, OnePoint.coe_eq_coe]
    rw [hns x y, quarticEntry_29, quarticEntry_29]; split_ifs <;> ring
  · rename_i x y
    simp only [nvHadamard29Dec, nvHadamard_true_false, one_smul, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.transpose_apply, nvMatrixY_coe_coe, rYMatrix_apply,
      nvMatrixX_coe_coe, rXMatrix_apply, Matrix.one_apply, OnePoint.coe_eq_coe]
    rw [hn2s x y, quarticEntry_29, quarticEntry_29]; split_ifs <;> ring
  · rename_i x y
    simp only [nvHadamard29Dec, nvHadamard_true_true, one_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, nvMatrixX_coe_coe, rXMatrix_apply,
      nvMatrixY_coe_coe, rYMatrix_apply, Matrix.one_apply, OnePoint.coe_eq_coe]
    rw [hns x y, quarticEntry_29, quarticEntry_29]

private lemma pmOneRowOfMask_h1OctalMasks (r c : Fin 60) : pmOneRowOfMask (h1OctalMasks r) c =
    nvHadamard 29 1 (equivFin60BNV2.symm r) (equivFin60BNV2.symm c) := by
  have hchk : (List.finRange 60).all (fun r ↦ (List.finRange 60).all fun c ↦
      pmOneRowOfMask (h1OctalMasks r) c ==
        nvHadamard29Dec (equivFin60BNV2.symm r) (equivFin60BNV2.symm c)) = true := by
    decide +kernel
  rw [nvHadamard_eq_nvHadamard29Dec]; exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hchk r (List.mem_finRange r)) c (List.mem_finRange c))

private def packFwd (n : ℕ) : ℕ → ℕ | 0 => 0 | s + 1 => 64 * packFwd (n / 2) s + n % 2
private def packRevAux (n acc : ℕ) : ℕ → ℕ
  | 0 => acc | s + 1 => packRevAux (n / 2) (64 * acc + n % 2) s

private lemma packFwd_succ (n m : ℕ) :
    packFwd n (m + 1) = packFwd n m + (if n.testBit m then 1 else 0) * 64 ^ m := by
  induction m generalizing n with
  | zero => rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [packFwd, h, Nat.testBit_zero]
  | succ k ih => rw [packFwd, ih (n / 2), Nat.testBit_succ, packFwd]; ring

private lemma packRevAux_succ (n acc m : ℕ) :
    packRevAux n acc (m + 1) = 64 * packRevAux n acc m + (if n.testBit m then 1 else 0) := by
  induction m generalizing n acc with
  | zero => rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [packRevAux, h]
  | succ k ih => rw [packRevAux, ih (n / 2), Nat.testBit_succ]; rfl

private lemma packFwd_bound (n m : ℕ) : 63 * packFwd n m ≤ 64 ^ m - 1 := by
  induction m with | zero => simp [packFwd] | succ k ih =>
    rw [packFwd_succ, mul_add, pow_succ']
    have := Nat.one_le_pow k 64 (by decide)
    have : (if n.testBit k then 1 else 0) * 64 ^ k ≤ 64 ^ k := by split_ifs <;> simp
    omega

private lemma pack_prod_decomp (u v m : ℕ) : ∃ lo hi : ℕ,
    packRevAux u 0 (m + 1) * packFwd v (m + 1) = lo + ((∑ k ∈ Finset.range (m + 1),
      (if u.testBit k then 1 else 0) * (if v.testBit k then 1 else 0)) + 64 * hi) * 64 ^ m ∧
      63 * lo ≤ (m + 1) * (64 ^ m - 1) := by
  induction m with
  | zero =>
    refine ⟨0, 0, ?_, by simp⟩; rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [packRevAux, packFwd, hu, hv]
  | succ k ih =>
    rcases ih with ⟨lo, hi, hprod, hlo⟩
    let a := if u.testBit (k + 1) then 1 else 0; let b := if v.testBit (k + 1) then 1 else 0
    refine ⟨64 * lo + a * packFwd v (k + 1), hi + packRevAux u 0 (k + 1) * b, ?_, ?_⟩
    · rw [packRevAux_succ, packFwd_succ, Finset.sum_range_succ, mul_add, add_mul, add_mul,
        mul_assoc 64, hprod]; dsimp only [a, b]; rw [pow_succ']; ring
    · have hk : 1 ≤ 64 ^ k := Nat.one_le_pow k 64 (by decide)
      have h1 : 64 * (63 * lo) ≤ (k + 1) * (64 ^ (k + 1) - 1) := by
        rw [pow_succ']; zify [hk, show 1 ≤ 64 * 64 ^ k by omega] at hlo ⊢; nlinarith
      have ha : a * packFwd v (k + 1) ≤ packFwd v (k + 1) := by dsimp [a]; split_ifs <;> simp
      have h2 := (Nat.mul_le_mul_left 63 ha).trans (packFwd_bound v (k + 1)); linarith

private lemma pack_popCount60_xor (u v : UInt64) : popCount60 (u ^^^ v) +
    2 * (((packRevAux u.toNat 0 60 * packFwd v.toNat 60) / 64 ^ 59) % 64) =
    popCount60 u + popCount60 v := by
  rcases pack_prod_decomp u.toNat v.toNat 59 with ⟨lo, hi, hprod, hlo⟩
  have hlt : lo < 64 ^ 59 := Nat.lt_of_mul_lt_mul_left <| (hlo.trans
    (Nat.mul_le_mul_left 60 (Nat.sub_le _ 1))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide : 60 < 63) (by positivity))
  have hd : (∑ k ∈ Finset.range 60, (if u.toNat.testBit k then 1 else 0) *
      (if v.toNat.testBit k then 1 else 0)) < 64 :=
    (Finset.sum_le_sum fun k _ ↦ (by split_ifs <;> decide : _ ≤ 1)).trans_lt (by simp)
  have hsum (w : UInt64) : (∑ k : Fin 60, if w.toNat.testBit k.1 then (1 : ℕ) else 0) =
      popCount60 w := by
    have hdot := pmOneRowOfMask_dotProduct w 0; rw [UInt64.xor_zero] at hdot
    have h1 (j : Fin 60) : pmOneRowOfMask w j * pmOneRowOfMask 0 j =
        1 - 2 * ((if w.toNat.testBit (59 - j.1) then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      simp only [pmOneRowOfMask_apply, UInt64.toNat_zero, Nat.zero_testBit, Bool.false_eq_true,
        ↓reduceIte]; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, ← Nat.cast_sum] at hdot
    have hrev := (Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
      (fun k : Fin 60 ↦ if w.toNat.testBit k.1 then (1 : ℕ) else 0)
      (fun j : Fin 60 ↦ if w.toNat.testBit (59 - j.1) then 1 else 0)
      fun j ↦ by have := j.2; simp [Fin.rev, show 59 - (59 - j.1) = j.1 by omega]).symm
    rw [hrev] at hdot; simp only [nsmul_eq_mul, mul_one] at hdot; omega
  rw [show (60 : ℕ) = 59 + 1 from rfl, hprod, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
    ← Fin.sum_univ_eq_sum_range, ← hsum (u ^^^ v), ← hsum u, ← hsum v, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [UInt64.toNat_xor, Nat.testBit_xor]; cases u.toNat.testBit k.1 <;>
    cases v.toNat.testBit k.1 <;> decide

private lemma popCount60_h1_xor_bNV2_mod_three (r i : Fin 60) :
    popCount60 (h1OctalMasks r ^^^ bNV2OctalMasks i) % 3 = 0 := by
  let h1p := (List.ofFn h1OctalMasks).map fun u ↦ (packRevAux u.toNat 0 60, popCount60 u)
  let bp := (List.ofFn bNV2OctalMasks).map fun v ↦ (packFwd v.toNat 60, popCount60 v)
  have hchk : h1p.all (fun x ↦ bp.all (fun y ↦
      (x.2 + y.2 - 2 * (((x.1 * y.1) / 64 ^ 59) % 64)) % 3 == 0)) = true := by decide +kernel
  have hmod := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk _
    (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨r, rfl⟩, rfl⟩)) _
    (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩))
  rw [Nat.eq_sub_of_add_eq (pack_popCount60_xor (h1OctalMasks r) (bNV2OctalMasks i))]; exact hmod

/-- Every row of `hNV2OnNV` reduced modulo `3` is a codeword of `nvCode60`. -/
theorem hNV2OnNV_row_cast_mem_nvCode60 (i : Bool × OnePoint (ZMod 29)) :
    (fun j ↦ (hNV2OnNV i j : ZMod 3)) ∈ nvCode60 := by
  have hsd : nvCode60.IsSelfDual := nvCode60_def ▸ isSelfDual_nvCode (by decide) (Or.inl rfl)
  rw [← hsd.euclideanDual_eq, nvCode60_def,
    ← generatedBy_nvHadamard_eq_nvCode (p := 29) (by decide) (Or.inl rfl),
    Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
  rintro _ ⟨r, rfl⟩
  have hdotZ : (∑ j, nvHadamard 29 1 r j * hNV2OnNV i j) = 60 - 2 * (popCount60
      (h1OctalMasks (equivFin60BNV2 r) ^^^ bNV2OctalMasks (equivFin60BNV2 i)) : ℤ) := by
    rw [← Equiv.sum_comp equivFin60BNV2.symm, ← pmOneRowOfMask_dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [pmOneRowOfMask_h1OctalMasks, equivFin60BNV2.symm_apply_apply]; simp [hNV2OnNV_apply]
  rw [show ((nvHadamard 29 1).map (Int.cast : ℤ → ZMod 3)).row r ⬝ᵥ
      (fun j ↦ (hNV2OnNV i j : ZMod 3)) =
      ((∑ j, nvHadamard 29 1 r j * hNV2OnNV i j : ℤ) : ZMod 3) by simp [dotProduct], hdotZ]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero
    (popCount60_h1_xor_bNV2_mod_three (equivFin60BNV2 r) (equivFin60BNV2 i))
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨20 - 2 * (m : ℤ), by push_cast [hm]; ring⟩

private lemma hammingNorm_cast_eq_60
    (M : Matrix (Bool × OnePoint (ZMod 29)) (Bool × OnePoint (ZMod 29)) ℤ)
    (hpm : M.IsPmOne) (i : Bool × OnePoint (ZMod 29)) :
    hammingNorm (fun j ↦ (M i j : ZMod 3)) = 60 := by
  have hnz : ∀ j, (M i j : ZMod 3) ≠ 0 :=
    fun j ↦ by rcases hpm i j with h | h <;> rw [h] <;> decide
  rw [hammingNorm, Finset.filter_true_of_mem (fun j _ ↦ hnz j), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, OnePoint.card_onePoint, ZMod.card 29]

/-- Every row of `hNV2OnNV` reduced modulo `3` has Hamming weight `60`. -/
theorem hammingNorm_hNV2OnNV_row (i : Bool × OnePoint (ZMod 29)) :
    hammingNorm (fun j ↦ (hNV2OnNV i j : ZMod 3)) = 60 :=
  hammingNorm_cast_eq_60 hNV2OnNV (Matrix.isHadamard_int_iff_isPmOne.mp isHadamard_hNV2OnNV).1 i

private def hNV2MinorInvRows : List ℕ := [
  0x990156481619295, 0x5a052866081a962, 0x465969121055046, 0x55818426026150a, 0x510205a91649944,
  0x4012640140a2194, 0x65615a556844424, 0x54a2250511a6a1a, 0x4a10a1592926001, 0x5885aa900611450,
  0x4685aa8809695a1, 0x419050212a26906, 0x461029112262159, 0x4258a1688918818, 0x6280a64a0442412,
  0x5504a10959265a1, 0x568820646824196, 0x4204a11a9495922, 0x46428916a2a4549, 0x556a89609846482,
  0x5a419aa26996666, 0x46a45aa199a2592, 0x6aa9491aa1a5a88, 0x64019982664a916, 0x4899a54818a415a,
  0x6622895015a8a06, 0x66406a840846685, 0x604289240a46941, 0x554410469aa22a0, 0x256a6a9559a596a]
private lemma getD_ofFn_getD {α : Type*} {n m : ℕ} (f : Fin n → Fin m → α) (d : α)
    (i : Fin n) (k : Fin m) : ((List.ofFn fun a ↦ List.ofFn (f a)).getD i.1 []).getD k.1 d =
    f i k := by simp [List.getD_eq_getElem?_getD]
private def minorL (i k : Fin 30) : ℕ :=
  if (bNV2OctalMasks ⟨i.1 + 1, by omega⟩).toNat.testBit (58 - k.1) then 1 else 2
private def minorR (j k : Fin 30) : ℕ := (hNV2MinorInvRows.getD k.1 0 / 4 ^ j.1) % 4
private def hNV2MinorL : List (List ℕ) := List.ofFn fun i : Fin 30 ↦ List.ofFn (minorL i)
private def hNV2MinorR : List (List ℕ) := List.ofFn fun j : Fin 30 ↦ List.ofFn (minorR j)

private lemma hNV2Minor30_mul_inv :
    (Matrix.of fun i j : Fin 30 ↦ (hNV2 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ : ZMod 3)) *
      (Matrix.of fun i j : Fin 30 ↦ ((minorR j i : ℕ) : ZMod 3)) = 1 := by
  have hchk : (List.finRange 30).all (fun i ↦ (List.finRange 30).all (fun j ↦
      (List.ofFn fun k : Fin 30 ↦ (hNV2MinorL.getD i.1 []).getD k.1 0 *
        (hNV2MinorR.getD j.1 []).getD k.1 0).sum % 3 ==
        if i.1 = j.1 then 1 else 0)) = true := by decide +kernel
  ext i j
  have hij := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hchk i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [List.sum_ofFn] at hij
  have hterm (k : Fin 30) :
      (hNV2 ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ : ZMod 3) * ((minorR j k : ℕ) : ZMod 3) =
        (((hNV2MinorL.getD i.1 []).getD k.1 0 *
          (hNV2MinorR.getD j.1 []).getD k.1 0 : ℕ) : ZMod 3) := by
    rw [hNV2MinorL, hNV2MinorR, getD_ofFn_getD minorL 0 i k, getD_ofFn_getD minorR 0 j k]
    have h1 : (hNV2 ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ : ZMod 3) =
        ((minorL i k : ℕ) : ZMod 3) := by
      rw [hNV2_apply, pmOneRowOfMask_apply, show 59 - (k.1 + 1) = 58 - k.1 by omega]
      dsimp [minorL]
      cases (bNV2OctalMasks ⟨i.1 + 1, by omega⟩).toNat.testBit (58 - k.1) <;> decide
    rw [h1, ← Nat.cast_mul]
  simp_rw [Matrix.mul_apply, Matrix.of_apply, hterm]
  rw [← Nat.cast_sum, ← ZMod.natCast_mod _ 3, hij]
  by_cases heq : i = j <;> simp [heq, Matrix.one_apply, Fin.val_ne_of_ne]

/-- The ternary reduction of `hNV2OnNV` generates `nvCode60`. -/
theorem generatedBy_hNV2OnNV_eq_nvCode60 :
    (hNV2OnNV.map (Int.cast : ℤ → ZMod 3)).generatedBy = nvCode60 := by
  set H3 := hNV2OnNV.map (Int.cast : ℤ → ZMod 3)
  have hle : H3.generatedBy ≤ nvCode60 :=
    Matrix.generatedBy_le_iff.mpr hNV2OnNV_row_cast_mem_nvCode60
  have hfin_nv : Module.finrank (ZMod 3) nvCode60 = 30 := by
    rw [nvCode60_def, finrank_nvCode (p := 29) (by decide) (Or.inl rfl)]
  let e : Fin 30 ↪ Bool × OnePoint (ZMod 29) :=
    ⟨fun i ↦ equivFin60BNV2.symm ⟨i.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      simpa using congrArg Fin.val (equivFin60BNV2.symm.injective h))⟩
  have he (k : Fin 30) : equivFin60BNV2 (e k) = ⟨k.1 + 1, by omega⟩ :=
    equivFin60BNV2.apply_symm_apply _
  have hdet : (H3.submatrix e e).det ≠ 0 := by
    have hsub : H3.submatrix e e = Matrix.of fun i j : Fin 30 ↦
        (hNV2 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ : ZMod 3) := by
      ext i j; dsimp only [H3]
      rw [Matrix.submatrix_apply, Matrix.map_apply, hNV2OnNV_apply, he i, he j]; rfl
    rw [hsub]; have hmul := congrArg Matrix.det hNV2Minor30_mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at hmul; exact left_ne_zero_of_mul_eq_one hmul
  have hrank := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨e, e, hdet⟩
  have hmono := (Submodule.finrank_mono hle).trans_eq hfin_nv
  rw [← Matrix.finrank_generatedBy] at hrank
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_nv]; omega)

/-! ### 3. Quadruple Dot Witness for `hNV2OnNV` and Upper Bound `≤ 20` on `H_{NV,1}` -/

/-- Four distinct rows of `hNV2OnNV` have quadruple dot product `28`. -/
theorem hNV2OnNV_quadrupleDot_witness :
    hNV2OnNV.quadrupleDot (false, ∞) (false, (1 : ZMod 29))
      (false, (3 : ZMod 29)) (true, (5 : ZMod 29)) = 28 := by
  rw [hNV2OnNV_def, Matrix.quadrupleDot_submatrix _ equivFin60BNV2 equivFin60BNV2]
  exact hNV2_quadrupleDot_witness

private def shiftPerm29 (c : ZMod 29) : Equiv.Perm (Bool × OnePoint (ZMod 29)) where
  toFun | (b, ∞) => (b, ∞) | (b, (x : ZMod 29)) => (b, ((x + c : ZMod 29) : _))
  invFun | (b, ∞) => (b, ∞) | (b, (x : ZMod 29)) => (b, ((x - c : ZMod 29) : _))
  left_inv q := by rcases q with ⟨b, u⟩; cases u using OnePoint.rec <;> simp
  right_inv q := by rcases q with ⟨b, u⟩; cases u using OnePoint.rec <;> simp

private lemma nvHadamard29_shift (c : ZMod 29) (i j : Bool × OnePoint (ZMod 29)) :
    nvHadamard 29 1 (shiftPerm29 c i) (shiftPerm29 c j) = nvHadamard 29 1 i j := by
  rcases i with ⟨_ | _, u⟩ <;> rcases j with ⟨_ | _, v⟩ <;>
    cases u using OnePoint.rec <;> cases v using OnePoint.rec <;>
    simp [shiftPerm29, nvHadamard_false_false, nvHadamard_false_true, nvHadamard_true_false,
      nvHadamard_true_true, nvMatrixX_coe_coe, nvMatrixY_coe_coe, rXMatrix_apply, rYMatrix_apply,
      Matrix.one_apply]

private lemma quadrupleDot_natAbs_congr_of_perm
    (e : Equiv.Perm (Bool × OnePoint (ZMod 29))) (s : Bool × OnePoint (ZMod 29) → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hH : ∀ i j, nvHadamard 29 1 i j = s i * nvHadamard 29 1 (e i) (e j) * s j)
    (i₁ i₂ i₃ i₄ : Bool × OnePoint (ZMod 29)) :
    ((nvHadamard 29 1).quadrupleDot i₁ i₂ i₃ i₄).natAbs =
      ((nvHadamard 29 1).quadrupleDot (e i₁) (e i₂) (e i₃) (e i₄)).natAbs := by
  have heq : (nvHadamard 29 1).quadrupleDot i₁ i₂ i₃ i₄ = (s i₁ * s i₂ * s i₃ * s i₄) *
      (nvHadamard 29 1).quadrupleDot (e i₁) (e i₂) (e i₃) (e i₄) := by
    simp only [Matrix.quadrupleDot_apply, Finset.mul_sum]; conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH i₁ j, hH i₂ j, hH i₃ j, hH i₄ j]; rcases hs j with hj | hj <;> simp [hj] <;> ring
  have hs_abs (i) : (s i).natAbs = 1 := by rcases hs i with h | h <;> simp [h]
  rw [heq]; simp [Int.natAbs_mul, hs_abs]

private lemma quadrupleDot_natAbs_of_mask_perm (p : Equiv.Perm (Fin 60)) (sm : UInt64)
    (hchk : (List.finRange 60).all (fun a ↦
      let sa := sm.toNat.testBit (59 - a.1); let pa := p a
      (List.finRange 60).all fun b ↦
        (h1OctalMasks a).toNat.testBit (59 - b.1) ==
          (sa == ((h1OctalMasks pa).toNat.testBit (59 - (p b).1) ==
            sm.toNat.testBit (59 - b.1)))) = true) :
    ∀ q₁ q₂ q₃ q₄ : Bool × OnePoint (ZMod 29),
      ((nvHadamard 29 1).quadrupleDot q₁ q₂ q₃ q₄).natAbs =
        ((nvHadamard 29 1).quadrupleDot (equivFin60BNV2.symm (p (equivFin60BNV2 q₁)))
          (equivFin60BNV2.symm (p (equivFin60BNV2 q₂)))
          (equivFin60BNV2.symm (p (equivFin60BNV2 q₃)))
          (equivFin60BNV2.symm (p (equivFin60BNV2 q₄)))).natAbs := by
  refine quadrupleDot_natAbs_congr_of_perm (equivFin60BNV2.trans (p.trans equivFin60BNV2.symm))
    (fun q ↦ pmOneRowOfMask sm (equivFin60BNV2 q))
    (fun q ↦ by simp only [pmOneRowOfMask_apply]; split_ifs <;> simp) fun i j ↦ ?_
  have hbool (b₀ b₁ b₂ b₃ : Bool) (h : b₀ = (b₁ == (b₂ == b₃))) : (if b₀ then (1 : ℤ) else -1) =
      (if b₁ then 1 else -1) * (if b₂ then 1 else -1) * (if b₃ then 1 else -1) := by
    subst h; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  let a := equivFin60BNV2 i; let b := equivFin60BNV2 j
  have hpm := hbool _ _ _ _ (beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hchk a (List.mem_finRange a)) b (List.mem_finRange b)))
  simp only [← pmOneRowOfMask_apply] at hpm
  conv_lhs => rw [← equivFin60BNV2.symm_apply_apply i, ← equivFin60BNV2.symm_apply_apply j,
    ← pmOneRowOfMask_h1OctalMasks]
  simp only [Equiv.trans_apply]; rw [← pmOneRowOfMask_h1OctalMasks (p a) (p b)]; exact hpm

private def invFin60List : List ℕ := [
  1, 0, 29, 45, 50, 8, 24, 25, 5, 49, 17, 57, 52, 43, 21, 33, 58, 10, 48, 39,
  34, 14, 42, 26, 6, 7, 23, 41, 46, 2, 31, 30, 59, 15, 20, 38, 54, 55, 35, 19,
  47, 27, 22, 13, 51, 3, 28, 40, 18, 9, 4, 44, 12, 56, 36, 37, 53, 11, 16, 32]
private def invFin60Fn (k : Fin 60) : Fin 60 :=
  ⟨invFin60List.getD k.1 0, (by decide : ∀ x : Fin 60, invFin60List.getD x.1 0 < 60) k⟩
private def invFin60 : Equiv.Perm (Fin 60) := ⟨invFin60Fn, invFin60Fn, by decide, by decide⟩
private def flipFin60Fn (k : Fin 60) : Fin 60 :=
  if _ : k.1 = 0 then 30 else if _ : k.1 = 30 then 0 else if _ : k.1 = 1 then 31
  else if _ : k.1 = 31 then 1 else ⟨61 - k.1, by omega⟩
private def flipFin60 : Equiv.Perm (Fin 60) := ⟨flipFin60Fn, flipFin60Fn, by decide, by decide⟩
private def mul16FinFn (k : Fin 60) : Fin 60 :=
  if k.1 = 0 ∨ k.1 = 30 then k else if k.1 < 30 then ⟨1 + (16 * (k.1 - 1)) % 29, by omega⟩
  else ⟨31 + (16 * (k.1 - 31)) % 29, by omega⟩
private def mul16InvFinFn (k : Fin 60) : Fin 60 :=
  if k.1 = 0 ∨ k.1 = 30 then k else if k.1 < 30 then ⟨1 + (20 * (k.1 - 1)) % 29, by omega⟩
  else ⟨31 + (20 * (k.1 - 31)) % 29, by omega⟩
private def mul16Fin : Equiv.Perm (Fin 60) := ⟨mul16FinFn, mul16InvFinFn, by decide, by decide⟩

private def orbitBucketList : List ℕ := [
  9, 8, 0, 1, 1, 2, 2, 2, 0, 3, 2, 3, 1, 3, 2, 1, 3, 0, 1, 3, 1, 0, 1, 2, 0, 0, 0, 3, 3, 2,
  8, 8, 4, 5, 5, 6, 6, 6, 4, 7, 6, 7, 5, 7, 6, 5, 7, 4, 5, 7, 5, 4, 5, 6, 4, 4, 4, 7, 7, 6]
private def toRepStepList : List ℕ := [
  0, 0, 0, 0, 6, 0, 2, 6, 4, 0, 5, 2, 1, 6, 3, 4, 1, 6, 2, 5, 5, 1, 3, 1, 2, 5, 3, 3, 4, 4,
  0, 0, 0, 0, 6, 0, 2, 6, 4, 0, 5, 2, 1, 6, 3, 4, 1, 6, 2, 5, 5, 1, 3, 1, 2, 5, 3, 3, 4, 4]
private def repList : List ℕ := [2, 3, 5, 9, 32, 33, 35, 39]

private lemma orbitBucket_mul16_iter (n : ℕ) (k : Fin 60) :
    orbitBucketList.getD ((mul16Fin^[n]) k).1 0 = orbitBucketList.getD k.1 0 := by
  have h1 : ∀ x : Fin 60, orbitBucketList.getD (mul16Fin x).1 0 = orbitBucketList.getD x.1 0 := by
    decide
  induction n with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', h1, ih]

private lemma mul16Fin_iter_ne_zero {w : Fin 60} (hw : w ≠ 0) (n : ℕ) : (mul16Fin^[n]) w ≠ 0 := by
  intro h; have h1 := congrArg (fun z : Fin 60 ↦ orbitBucketList.getD z.1 0) h
  rw [orbitBucket_mul16_iter] at h1
  have hw8 := (by decide : ∀ u : Fin 60, u ≠ 0 → orbitBucketList.getD u.1 0 ≤ 8) w hw
  change _ = (9 : ℕ) at h1; omega

private lemma quadrupleDot_mul16_iter (k : ℕ) (a b c d : Fin 60) :
    ((nvHadamard 29 1).quadrupleDot (equivFin60BNV2.symm ((mul16Fin^[k]) a))
      (equivFin60BNV2.symm ((mul16Fin^[k]) b)) (equivFin60BNV2.symm ((mul16Fin^[k]) c))
      (equivFin60BNV2.symm ((mul16Fin^[k]) d))).natAbs =
      ((nvHadamard 29 1).quadrupleDot (equivFin60BNV2.symm a) (equivFin60BNV2.symm b)
        (equivFin60BNV2.symm c) (equivFin60BNV2.symm d)).natAbs := by
  have hmul16 := quadrupleDot_natAbs_of_mask_perm mul16Fin 0o77777777777777777777
    (by decide +kernel)
  induction k with | zero => rfl | succ m ih =>
    simp only [Function.iterate_succ_apply']; refine Eq.trans ?_ ih
    simpa only [equivFin60BNV2.apply_symm_apply] using (hmul16
      (equivFin60BNV2.symm ((mul16Fin^[m]) a)) (equivFin60BNV2.symm ((mul16Fin^[m]) b))
      (equivFin60BNV2.symm ((mul16Fin^[m]) c)) (equivFin60BNV2.symm ((mul16Fin^[m]) d))).symm

private def checkCanonicalBounds : Bool :=
  let base := 64 ^ 59
  let h1p := (List.range 60).map fun c ↦ let mc := h1OctalMasksList.getD c 0
    (c, orbitBucketList.getD c 0, packFwd mc.toNat 60, popCount60 mc)
  let m0 := h1OctalMasksList.getD 0 0
  (List.range 8).all fun i ↦
    let r := repList.getD i 0; let mr := h1OctalMasksList.getD r 0
    (List.range 60).all fun b ↦
      if b == 0 || b == r || orbitBucketList.getD b 0 < i then true
      else
        let x := m0 ^^^ mr ^^^ h1OctalMasksList.getD b 0
        let xr := packRevAux x.toNat 0 60; let xc := popCount60 x
        h1p.all fun (c, oc, cf, cc) ↦
          if c ≤ b || c == r || oc < i then true
          else let pc := xc + cc - 2 * (((xr * cf) / base) % 64); 20 ≤ pc && pc ≤ 40

private lemma quadrupleDot_row0_canonical_le (a b c : Fin 60) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ho1 : orbitBucketList.getD a.1 0 ≤ orbitBucketList.getD b.1 0)
    (ho2 : orbitBucketList.getD a.1 0 ≤ orbitBucketList.getD c.1 0)
    (hsort : orbitBucketList.getD a.1 0 = 8 ∨ (orbitBucketList.getD a.1 0 < 8 ∧
      a.1 = repList.getD (orbitBucketList.getD a.1 0) 0 ∧ b.1 < c.1)) :
    ((nvHadamard 29 1).quadrupleDot (false, ∞)
      (equivFin60BNV2.symm a) (equivFin60BNV2.symm b) (equivFin60BNV2.symm c)).natAbs ≤ 20 := by
  have hchk : checkCanonicalBounds = true := by decide +kernel
  have hq : (nvHadamard 29 1).quadrupleDot (false, ∞) (equivFin60BNV2.symm a)
      (equivFin60BNV2.symm b) (equivFin60BNV2.symm c) = 60 - 2 * (popCount60
      (h1OctalMasks 0 ^^^ h1OctalMasks a ^^^ h1OctalMasks b ^^^ h1OctalMasks c) : ℤ) := by
    rw [← pmOneRowOfMask_quadrupleDot, Matrix.quadrupleDot_apply,
      ← Equiv.sum_comp equivFin60BNV2.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (false, ∞) = equivFin60BNV2.symm 0 from rfl, ← pmOneRowOfMask_h1OctalMasks 0 j,
      ← pmOneRowOfMask_h1OctalMasks a j,
      ← pmOneRowOfMask_h1OctalMasks b j, ← pmOneRowOfMask_h1OctalMasks c j]
  rw [hq, show ∀ pc : ℕ, (60 - 2 * (pc : ℤ)).natAbs ≤ 20 ↔ 20 ≤ pc ∧ pc ≤ 40 from
    fun _ ↦ by omega]
  rcases hsort with ha8 | ⟨ha_lt, ha_rep, _⟩
  · have h8 (x : Fin 60) (hx : orbitBucketList.getD x.1 0 = 8) : x = 1 ∨ x = 30 ∨ x = 31 :=
      (by decide : ∀ y : Fin 60, orbitBucketList.getD y.1 0 = 8 → y = 1 ∨ y = 30 ∨ y = 31) x hx
    have hle8 (x : Fin 60) (hx0 : x ≠ 0) : orbitBucketList.getD x.1 0 ≤ 8 :=
      (by decide : ∀ y : Fin 60, y ≠ 0 → orbitBucketList.getD y.1 0 ≤ 8) x hx0
    rcases h8 a ha8 with rfl | rfl | rfl <;>
      rcases h8 b (by have := hle8 b hb0; omega) with rfl | rfl | rfl <;>
      rcases h8 c (by have := hle8 c hc0; omega) with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide
  · dsimp only [checkCanonicalBounds] at hchk; set i := orbitBucketList.getD a.1 0
    have hall_b := List.all_eq_true.mp (List.all_eq_true.mp hchk i (List.mem_range.mpr ha_lt))
      b.1 (List.mem_range.mpr b.2)
    rw [show (b.1 == 0 || b.1 == repList.getD i 0 || orbitBucketList.getD b.1 0 < i) = false by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨⟨Fin.val_ne_of_ne hb0, ha_rep ▸ Fin.val_ne_of_ne hab.symm⟩, by omega⟩] at hall_b
    simp only [Bool.false_eq_true, ↓reduceIte] at hall_b
    have hall_c := List.all_eq_true.mp hall_b _
      (List.mem_map.mpr ⟨c.1, List.mem_range.mpr c.2, rfl⟩)
    rw [show (c.1 ≤ b.1 || c.1 == repList.getD i 0 || orbitBucketList.getD c.1 0 < i) = false by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨⟨by omega, ha_rep ▸ Fin.val_ne_of_ne hac.symm⟩, by omega⟩] at hall_c
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hall_c
    have hpop := Nat.eq_sub_of_add_eq (pack_popCount60_xor (h1OctalMasksList.getD 0 0 ^^^
      h1OctalMasksList.getD (repList.getD i 0) 0 ^^^ h1OctalMasksList.getD b.1 0)
      (h1OctalMasksList.getD c.1 0))
    simp only [h1OctalMasks, Fin.val_zero, ha_rep, hpop]; exact hall_c

private lemma quadrupleDot_row0_sort_le (x y z : Fin 60) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hox : orbitBucketList.getD x.1 0 ≤ orbitBucketList.getD y.1 0)
    (hoy : orbitBucketList.getD x.1 0 ≤ orbitBucketList.getD z.1 0) :
    ((nvHadamard 29 1).quadrupleDot (false, ∞) (equivFin60BNV2.symm x)
      (equivFin60BNV2.symm y) (equivFin60BNV2.symm z)).natAbs ≤ 20 := by
  by_cases hx8 : orbitBucketList.getD x.1 0 = 8
  · exact quadrupleDot_row0_canonical_le x y z hx0 hy0 hz0 hxy hxz hyz hox hoy (Or.inl hx8)
  have hx_lt : orbitBucketList.getD x.1 0 < 8 := by
    have := (by decide : ∀ w : Fin 60, w ≠ 0 → orbitBucketList.getD w.1 0 ≤ 8) x hx0; omega
  let n := toRepStepList.getD x.1 0
  have hinj : Function.Injective (mul16Fin^[n]) := mul16Fin.injective.iterate n
  wlog hyz_lt : ((mul16Fin^[n]) y).1 < ((mul16Fin^[n]) z).1 generalizing y z
  · rw [Matrix.quadrupleDot_swap₃₄]; exact this z y hz0 hy0 hxz hxy hyz.symm hoy hox
      (by have := Fin.val_ne_of_ne (hinj.ne hyz); omega)
  have heqn := quadrupleDot_mul16_iter n 0 x y z
  rw [show (mul16Fin^[n]) 0 = 0 from by
    induction n with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl,
    show equivFin60BNV2.symm 0 = (false, ∞) from rfl] at heqn
  rw [← heqn]
  exact quadrupleDot_row0_canonical_le ((mul16Fin^[n]) x) ((mul16Fin^[n]) y) ((mul16Fin^[n]) z)
    (mul16Fin_iter_ne_zero hx0 n) (mul16Fin_iter_ne_zero hy0 n) (mul16Fin_iter_ne_zero hz0 n)
    (hinj.ne hxy) (hinj.ne hxz) (hinj.ne hyz)
    (by rwa [orbitBucket_mul16_iter, orbitBucket_mul16_iter])
    (by rwa [orbitBucket_mul16_iter, orbitBucket_mul16_iter])
    (Or.inr ⟨by rwa [orbitBucket_mul16_iter], by
      rw [orbitBucket_mul16_iter]
      exact (by decide : ∀ w : Fin 60, orbitBucketList.getD w.1 0 < 8 →
        ((mul16Fin^[toRepStepList.getD w.1 0]) w).1 =
          repList.getD (orbitBucketList.getD w.1 0) 0) x hx_lt, hyz_lt⟩)

private lemma quadrupleDot_row0_le (j₂ j₃ j₄ : Bool × OnePoint (ZMod 29))
    (h₀₂ : (false, ∞) ≠ j₂) (h₀₃ : (false, ∞) ≠ j₃) (h₀₄ : (false, ∞) ≠ j₄)
    (h₂₃ : j₂ ≠ j₃) (h₂₄ : j₂ ≠ j₄) (h₃₄ : j₃ ≠ j₄) :
    ((nvHadamard 29 1).quadrupleDot (false, ∞) j₂ j₃ j₄).natAbs ≤ 20 := by
  let a := equivFin60BNV2 j₂; let b := equivFin60BNV2 j₃; let c := equivFin60BNV2 j₄
  have hnz {q} (hq : (false, ∞) ≠ q) : equivFin60BNV2 q ≠ 0 :=
    fun h ↦ hq (equivFin60BNV2.injective (equivFin60BNV2_false_infty.trans h.symm))
  have ha0 := hnz h₀₂; have hb0 := hnz h₀₃; have hc0 := hnz h₀₄
  have hab := equivFin60BNV2.injective.ne h₂₃; have hac := equivFin60BNV2.injective.ne h₂₄
  have hbc := equivFin60BNV2.injective.ne h₃₄
  rw [← equivFin60BNV2.symm_apply_apply j₂, ← equivFin60BNV2.symm_apply_apply j₃,
    ← equivFin60BNV2.symm_apply_apply j₄]
  set oa := orbitBucketList.getD a.1 0; set ob := orbitBucketList.getD b.1 0
  set oc := orbitBucketList.getD c.1 0
  by_cases ha_min : oa ≤ ob ∧ oa ≤ oc
  · exact quadrupleDot_row0_sort_le a b c ha0 hb0 hc0 hab hac hbc ha_min.1 ha_min.2
  · by_cases hb_min : ob ≤ oa ∧ ob ≤ oc
    · rw [Matrix.quadrupleDot_swap₂₃]
      exact quadrupleDot_row0_sort_le b a c hb0 ha0 hc0 hab.symm hbc hac hb_min.1 hb_min.2
    · rw [Matrix.quadrupleDot_swap₃₄, Matrix.quadrupleDot_swap₂₃]
      exact quadrupleDot_row0_sort_le c a b hc0 ha0 hb0 hac.symm hbc.symm hab
        (by omega) (by omega)

/-- Every four pairwise distinct rows of `H_{NV,1} := nvHadamard 29 1` have quadruple dot product
of absolute value at most `20`. -/
theorem abs_quadrupleDot_nvHadamard29_le (i₁ i₂ i₃ i₄ : Bool × OnePoint (ZMod 29))
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₁₄ : i₁ ≠ i₄)
    (h₂₃ : i₂ ≠ i₃) (h₂₄ : i₂ ≠ i₄) (h₃₄ : i₃ ≠ i₄) :
    ((nvHadamard 29 1).quadrupleDot i₁ i₂ i₃ i₄).natAbs ≤ 20 := by
  have hshift (c : ZMod 29) := quadrupleDot_natAbs_congr_of_perm (shiftPerm29 c) (fun _ ↦ 1)
    (fun _ ↦ Or.inl rfl) (fun i j ↦ by simp [nvHadamard29_shift])
  have hinv := quadrupleDot_natAbs_of_mask_perm invFin60 0o41673221074762545301
    (by decide +kernel)
  have hflip := quadrupleDot_natAbs_of_mask_perm flipFin60 0o37777777774000000000
    (by decide +kernel)
  let invP := equivFin60BNV2.trans (invFin60.trans equivFin60BNV2.symm)
  let flipP := equivFin60BNV2.trans (flipFin60.trans equivFin60BNV2.symm)
  have step_fc (x : ZMod 29) {q₂ q₃ q₄ : Bool × OnePoint (ZMod 29)}
      (hx₂ : (false, (x : OnePoint (ZMod 29))) ≠ q₂)
      (hx₃ : (false, (x : OnePoint (ZMod 29))) ≠ q₃)
      (hx₄ : (false, (x : OnePoint (ZMod 29))) ≠ q₄) (hq₂₃ : q₂ ≠ q₃) (hq₂₄ : q₂ ≠ q₄)
      (hq₃₄ : q₃ ≠ q₄) : ((nvHadamard 29 1).quadrupleDot (false, x) q₂ q₃ q₄).natAbs ≤ 20 := by
    let e := (shiftPerm29 (-x)).trans invP
    have hinv0 : invP (false, ((0 : ZMod 29) : OnePoint (ZMod 29))) = (false, ∞) := rfl
    have h0 : e (false, x) = (false, ∞) := by simpa [e, shiftPerm29] using hinv0
    rw [hshift (-x), hinv]; change ((nvHadamard 29 1).quadrupleDot (e (false, x))
      (e q₂) (e q₃) (e q₄)).natAbs ≤ 20; rw [h0]
    exact quadrupleDot_row0_le _ _ _ (h0 ▸ e.injective.ne hx₂) (h0 ▸ e.injective.ne hx₃)
      (h0 ▸ e.injective.ne hx₄) (e.injective.ne hq₂₃) (e.injective.ne hq₂₄) (e.injective.ne hq₃₄)
  rcases i₁ with ⟨_ | _, u⟩ <;> cases u using OnePoint.rec
  · exact quadrupleDot_row0_le i₂ i₃ i₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
  · rename_i x; exact step_fc x h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
  · have h0 : flipP (true, ∞) = (false, ∞) := rfl; rw [hflip]
    change ((nvHadamard 29 1).quadrupleDot (flipP (true, ∞)) (flipP i₂) (flipP i₃)
      (flipP i₄)).natAbs ≤ 20; rw [h0]
    exact quadrupleDot_row0_le _ _ _ (h0 ▸ flipP.injective.ne h₁₂) (h0 ▸ flipP.injective.ne h₁₃)
      (h0 ▸ flipP.injective.ne h₁₄) (flipP.injective.ne h₂₃) (flipP.injective.ne h₂₄)
      (flipP.injective.ne h₃₄)
  · rename_i x
    have hft : (flipP (true, (x : OnePoint (ZMod 29)))).1 = false ∧
        (flipP (true, (x : OnePoint (ZMod 29)))).2 ≠ ∞ := (by decide : ∀ z : ZMod 29,
      let q := equivFin60BNV2.symm (flipFin60 (equivFin60BNV2 (true, (z : OnePoint (ZMod 29)))))
      q.1 = false ∧ q.2 ≠ ∞) x
    rw [hflip]; change ((nvHadamard 29 1).quadrupleDot (flipP (true, x)) (flipP i₂) (flipP i₃)
      (flipP i₄)).natAbs ≤ 20
    rcases hqp : flipP (true, (x : OnePoint (ZMod 29))) with ⟨_ | _, w⟩
    · rw [hqp] at hft; cases w using OnePoint.rec with
      | infty => exact absurd rfl hft.2
      | coe y =>
        exact step_fc y (hqp ▸ flipP.injective.ne h₁₂) (hqp ▸ flipP.injective.ne h₁₃)
          (hqp ▸ flipP.injective.ne h₁₄) (flipP.injective.ne h₂₃) (flipP.injective.ne h₂₄)
          (flipP.injective.ne h₃₄)
    · rw [hqp] at hft; simp at hft

/-! ### 4. Section 4 Main Proposition (`main.tex:837-841`): Two Inequivalent Matrices in `NV₆₀` -/

/-- `H_{NV,2}` (`hNV2OnNV`) and `H_{NV,1}` (`nvHadamard 29 1`) are not Hadamard equivalent. -/
theorem not_isHadamardEquiv_hNV2OnNV_nvHadamard29 :
    ¬ hNV2OnNV.IsHadamardEquiv (nvHadamard 29 1) := by
  refine Matrix.not_isHadamardEquiv_of_exists_quadrupleDot_natAbs_gt (K := 20) ?_
    abs_quadrupleDot_nvHadamard29_le
  refine ⟨(false, ∞), (false, (1 : ZMod 29)), (false, (3 : ZMod 29)), (true, (5 : ZMod 29)),
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [hNV2OnNV_quadrupleDot_witness]; decide

/-- **Section 4 Proposition (`main.tex:837-841`)**: the ternary extremal self-dual code `NV₆₀`
of length `60` contains at least two inequivalent Hadamard matrices of order `60` whose rows are
codewords of weight `60`. -/
theorem nvCode60_contains_two_inequivalent_hadamard :
    ∃ H₁ H₂ : Matrix (Bool × OnePoint (ZMod 29)) (Bool × OnePoint (ZMod 29)) ℤ,
      H₁.IsHadamard ∧ H₂.IsHadamard ∧
      (∀ i, (fun j ↦ (H₁ i j : ZMod 3)) ∈ nvCode60 ∧
        hammingNorm (fun j ↦ (H₁ i j : ZMod 3)) = 60) ∧
      (∀ i, (fun j ↦ (H₂ i j : ZMod 3)) ∈ nvCode60 ∧
        hammingNorm (fun j ↦ (H₂ i j : ZMod 3)) = 60) ∧
      ¬ H₁.IsHadamardEquiv H₂ := by
  have h1 := isHadamard_nvHadamard (p := 29) (by decide) (Or.inl rfl)
  refine ⟨hNV2OnNV, nvHadamard 29 1, isHadamard_hNV2OnNV, h1,
    fun i ↦ ⟨hNV2OnNV_row_cast_mem_nvCode60 i, hammingNorm_hNV2OnNV_row i⟩, fun i ↦ ⟨?_,
      hammingNorm_cast_eq_60 (nvHadamard 29 1) (Matrix.isHadamard_int_iff_isPmOne.mp h1).1 i⟩,
    not_isHadamardEquiv_hNV2OnNV_nvHadamard29⟩
  exact nvCode60_def.symm ▸ nvHadamard_row_cast_mem_nvCode (p := 29) (by decide) 1 i

end Papers.arxiv_2205_15498
