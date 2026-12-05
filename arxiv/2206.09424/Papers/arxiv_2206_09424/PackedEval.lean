module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Avalanche
public import Papers.arxiv_2206_09424.BitTree
public import Papers.arxiv_2206_09424.Cryptanalysis
public import Papers.arxiv_2206_09424.Defs
public import Papers.arxiv_2206_09424.Nonlinearity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# GMP Base-256 Packed Differential, SAC, and BIC-SAC Kernel Evaluators (`arXiv:2206.09424`)

This module provides formally verified, kernel-executable GMP packed evaluators for the `8`-bit
S-box differential and avalanche criteria of Khan et al. (`arXiv:2206.09424`, Sections 4.2–4.5):

* `BitTree.halfSumPow256Xor` and `BitTree.dpRowHalfLe`: GMP base-256 packed differential histogram
  exploiting the pairing involution `x ↦ x + Δx` (`BitTree.dpCount_le_of_dpRowHalfLe`,
  `BitTree.dpCount_eq_two_mul_halfDigit`).
* `BitTree.halfSumSacWord`: `64`-bit base-256 word packing all `8` SAC avalanche counts for an
  input bit `r` in a single `128`-leaf pass (`BitTree.sacCount_eq_two_mul_halfSacDigit`).
* `BitTree.halfSumBicWeight`: exact combinatorial Hamming-weight identity
  `∑_{j < k} 1[f_j ≠ f_k] = d · (8 - d)` evaluating all `28` BIC-SAC pairs simultaneously
  (`BitTree.sum_bicSacCount_eq_two_mul_halfSumBicWeight`).
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto Finset

namespace BitTree

/-! ### GMP Base-256 Packed Differential Histogram Verifier -/

/-- Pure kernel-primitive `8`-bit bitwise XOR (zero `Nat.xor` well-founded recursion). -/
@[expose]
def xor8 (a b : ℕ) : ℕ :=
  let a0 := Nat.mod a 2; let b0 := Nat.mod b 2
  let a1 := Nat.mod (Nat.div a 2) 2; let b1 := Nat.mod (Nat.div b 2) 2
  let a2 := Nat.mod (Nat.div a 4) 2; let b2 := Nat.mod (Nat.div b 4) 2
  let a3 := Nat.mod (Nat.div a 8) 2; let b3 := Nat.mod (Nat.div b 8) 2
  let a4 := Nat.mod (Nat.div a 16) 2; let b4 := Nat.mod (Nat.div b 16) 2
  let a5 := Nat.mod (Nat.div a 32) 2; let b5 := Nat.mod (Nat.div b 32) 2
  let a6 := Nat.mod (Nat.div a 64) 2; let b6 := Nat.mod (Nat.div b 64) 2
  let a7 := Nat.mod (Nat.div a 128) 2; let b7 := Nat.mod (Nat.div b 128) 2
  Nat.add
    (Nat.add
      (Nat.add (if Nat.beq a0 b0 then 0 else 1) (if Nat.beq a1 b1 then 0 else 2))
      (Nat.add (if Nat.beq a2 b2 then 0 else 4) (if Nat.beq a3 b3 then 0 else 8)))
    (Nat.add
      (Nat.add (if Nat.beq a4 b4 then 0 else 16) (if Nat.beq a5 b5 then 0 else 32))
      (Nat.add (if Nat.beq a6 b6 then 0 else 64) (if Nat.beq a7 b7 then 0 else 128)))

/-- `xor8 a b < 256` for all `a b : ℕ`. -/
theorem xor8_lt_256 (a b : ℕ) : xor8 a b < 256 := by
  have hle (c : Bool) (w : ℕ) : (if c = true then 0 else w) ≤ w := by
    cases c <;> simp
  unfold xor8
  dsimp only
  have h0 := hle (Nat.beq (Nat.mod a 2) (Nat.mod b 2)) 1
  have h1 := hle (Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2)) 2
  have h2 := hle (Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2)) 4
  have h3 := hle (Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2)) 8
  have h4 := hle (Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2)) 16
  have h5 := hle (Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2)) 32
  have h6 := hle (Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2)) 64
  have h7 := hle (Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2)) 128
  change (((if Nat.beq (Nat.mod a 2) (Nat.mod b 2) = true then 0 else 1) +
      (if Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2) = true then 0 else 2)) +
    ((if Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2) = true then 0 else 4) +
      (if Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2) = true then 0 else 8))) +
    (((if Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2) = true then 0 else 16) +
      (if Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2) = true then 0 else 32)) +
    ((if Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2) = true then 0 else 64) +
      (if Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2) = true then 0 else 128)))
    < 256
  omega

/-- `xor8` is commutative. -/
theorem xor8_comm (a b : ℕ) : xor8 a b = xor8 b a := by
  have hsym (x y : ℕ) : Nat.beq x y = Nat.beq y x :=
    Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, Nat.beq_eq]; exact eq_comm)
  unfold xor8
  dsimp only
  rw [hsym (Nat.mod a 2), hsym (Nat.mod (Nat.div a 2) 2), hsym (Nat.mod (Nat.div a 4) 2),
    hsym (Nat.mod (Nat.div a 8) 2), hsym (Nat.mod (Nat.div a 16) 2),
    hsym (Nat.mod (Nat.div a 32) 2), hsym (Nat.mod (Nat.div a 64) 2),
    hsym (Nat.mod (Nat.div a 128) 2)]

/-- `natToBitString8 (xor8 a b) = natToBitString8 a + natToBitString8 b`. -/
theorem natToBitString8_xor8 (a b : ℕ) :
    natToBitString8 (xor8 a b) = natToBitString8 a + natToBitString8 b := by
  have hbit (c : ℕ → Bool) (k : ℕ) (hk : k < 8) :
      natBit
        ((if c 0 then 0 else 1) + (if c 1 then 0 else 2) +
          ((if c 2 then 0 else 4) + (if c 3 then 0 else 8)) +
         ((if c 4 then 0 else 16) + (if c 5 then 0 else 32) +
          ((if c 6 then 0 else 64) + (if c 7 then 0 else 128)))) k = !(c k) := by
    rw [natBit_eq_decide]
    have hcases :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;>
      cases c 4 <;> cases c 5 <;> cases c 6 <;> cases c 7 <;> rfl
  funext i
  have hci (k : ℕ) :
      Nat.beq (Nat.mod (Nat.div a (2 ^ k)) 2) (Nat.mod (Nat.div b (2 ^ k)) 2) =
        !(natBit a k ^^ natBit b k) :=
    beq_mod2_iff_xor_false (Nat.div a (2 ^ k)) (Nat.div b (2 ^ k))
  have h := hbit (fun k ↦ Nat.beq (Nat.mod (Nat.div a (2 ^ k)) 2) (Nat.mod (Nat.div b (2 ^ k)) 2))
    i.val i.isLt
  have hxeq : xor8 a b =
      (if Nat.beq (Nat.mod (Nat.div a (2 ^ 0)) 2) (Nat.mod (Nat.div b (2 ^ 0)) 2) then 0 else 1) +
      (if Nat.beq (Nat.mod (Nat.div a (2 ^ 1)) 2) (Nat.mod (Nat.div b (2 ^ 1)) 2) then 0 else 2) +
      ((if Nat.beq (Nat.mod (Nat.div a (2 ^ 2)) 2) (Nat.mod (Nat.div b (2 ^ 2)) 2) then 0 else 4) +
       (if Nat.beq (Nat.mod (Nat.div a (2 ^ 3)) 2) (Nat.mod (Nat.div b (2 ^ 3)) 2) then 0 else 8)) +
      ((if Nat.beq (Nat.mod (Nat.div a (2 ^ 4)) 2) (Nat.mod (Nat.div b (2 ^ 4)) 2) then 0 else 16) +
       (if Nat.beq (Nat.mod (Nat.div a (2 ^ 5)) 2) (Nat.mod (Nat.div b (2 ^ 5)) 2) then 0 else 32) +
       ((if Nat.beq (Nat.mod (Nat.div a (2 ^ 6)) 2) (Nat.mod (Nat.div b (2 ^ 6)) 2) then 0
          else 64) +
        (if Nat.beq (Nat.mod (Nat.div a (2 ^ 7)) 2) (Nat.mod (Nat.div b (2 ^ 7)) 2) then 0
          else 128))) := by
    have hd0 (m : ℕ) : Nat.div m (2 ^ 0) = m := Nat.div_one m
    simp only [hd0]
    unfold xor8
    rfl
  rw [Pi.add_apply, Bool.add_eq_xor]
  change natBit (xor8 a b) i.val = (natBit a i.val ^^ natBit b i.val)
  rw [hxeq, h, hci, Bool.not_not]

/-- `xor8 a b` equals the `Byte` value of `natToBitString8 a + natToBitString8 b`. -/
theorem xor8_eq_val_equivFin (a b : ℕ) :
    xor8 a b = (BitString.equivFin 8 (natToBitString8 a + natToBitString8 b) : ℕ) := by
  let lhs : Byte := ⟨xor8 a b, xor8_lt_256 a b⟩
  let rhs : Byte := BitString.equivFin 8 (natToBitString8 a + natToBitString8 b)
  have hsymm : (BitString.equivFin 8).symm lhs = (BitString.equivFin 8).symm rhs := by
    rw [← natToBitString8_eq_equivFin_symm lhs, Equiv.symm_apply_apply]
    exact natToBitString8_xor8 a b
  exact congrArg Fin.val ((BitString.equivFin 8).symm.injective hsymm)

/-- Generic sum of `f a b` over paired leaves of two depth-`n` trees. -/
@[expose]
def sumZipNat (f : ℕ → ℕ → ℕ) : {n : ℕ} → BitTree ℕ n → BitTree ℕ n → ℕ
  | 0, .leaf a, .leaf b => f a b
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => Nat.add (sumZipNat f l₁ l₂) (sumZipNat f r₁ r₂)

private theorem sumZipNat_eq_sum (f : ℕ → ℕ → ℕ) :
    ∀ {n : ℕ} (t₁ t₂ : BitTree ℕ n),
      sumZipNat f t₁ t₂ = ∑ x : BitString n, f (t₁.get x) (t₂.get x)
  | 0, .leaf a, .leaf b => by
      have hsub : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      rw [hsub, Finset.sum_singleton]
      rfl
  | n + 1, .node l₁ r₁, .node l₂ r₂ => by
      rw [sumZipNat, sum_bitString_succ]
      change sumZipNat f l₁ l₂ + sumZipNat f r₁ r₂ = _
      rw [sumZipNat_eq_sum f l₁ l₂, sumZipNat_eq_sum f r₁ r₂]
      congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        have h1 (u v : BitTree ℕ n) : (BitTree.node u v).get (Fin.snoc y false) = u.get y := by
          let x : BitString (n + 1) := Fin.snoc y false
          change (if x (Fin.last n) then v.get (Fin.init x) else u.get (Fin.init x)) = u.get y
          simp only [x, Fin.snoc_last, Fin.init_snoc, Bool.false_eq_true, ↓reduceIte]
        rw [h1 l₁ r₁, h1 l₂ r₂]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        have h2 (u v : BitTree ℕ n) : (BitTree.node u v).get (Fin.snoc y true) = v.get y := by
          let x : BitString (n + 1) := Fin.snoc y true
          change (if x (Fin.last n) then v.get (Fin.init x) else u.get (Fin.init x)) = v.get y
          simp only [x, Fin.snoc_last, Fin.init_snoc, ↓reduceIte]
        rw [h2 l₁ r₁, h2 l₂ r₂]

/-- Generic half-sum exploiting the involution `x ↦ x ⊕ dx` for any commutative `f : ℕ → ℕ → ℕ`
(cuts leaf count in half from `256` to `128` for every nonzero `dx`). -/
@[expose]
def halfSumZipNat (f : ℕ → ℕ → ℕ) : {n : ℕ} → ℕ → ℕ → BitTree ℕ n → ℕ
  | 0, _, _, _ => 0
  | _ + 1, dx, p, .node l r =>
      if Nat.beq (Nat.mod (Nat.div dx p) 2) 1 then
        sumZipNat f l (r.xorShiftAux dx (Nat.div p 2))
      else
        Nat.add (halfSumZipNat f dx (Nat.div p 2) l) (halfSumZipNat f dx (Nat.div p 2) r)

private theorem xorShiftAux_eq_xorShift_gen {α : Type*} (dx : ℕ) :
    ∀ {n : ℕ} (f : BitString n) (u : BitTree α n) (p : ℕ),
      (∀ k, n = k + 1 → p = 2 ^ k) → (∀ i : Fin n, f i = natBit dx i.val) →
      u.xorShiftAux dx p = u.xorShift f
  | 0, _, .leaf _, _, _, _ => rfl
  | m + 1, f, .node l r, p, hp, hf => by
      have hpm : p = 2 ^ m := hp m rfl
      have hnext : ∀ k, m = k + 1 → Nat.div p 2 = 2 ^ k := by
        intro k hk; subst hk; rw [hpm, pow_succ]; change (2 ^ k * 2) / 2 = 2 ^ k; omega
      have hlast : f (Fin.last m) = Nat.beq (Nat.mod (Nat.div dx p) 2) 1 := by
        rw [hf (Fin.last m), hpm]; rfl
      have hinit : ∀ i : Fin m, Fin.init f i = natBit dx i.val := fun i ↦ hf i.castSucc
      have ihl := xorShiftAux_eq_xorShift_gen dx (Fin.init f) l (Nat.div p 2) hnext hinit
      have ihr := xorShiftAux_eq_xorShift_gen dx (Fin.init f) r (Nat.div p 2) hnext hinit
      change (if Nat.beq (Nat.mod (Nat.div dx p) 2) 1 then
          BitTree.node (r.xorShiftAux dx (Nat.div p 2)) (l.xorShiftAux dx (Nat.div p 2))
        else BitTree.node (l.xorShiftAux dx (Nat.div p 2)) (r.xorShiftAux dx (Nat.div p 2))) =
        (if f (Fin.last m) then
          BitTree.node (r.xorShift (Fin.init f)) (l.xorShift (Fin.init f))
        else BitTree.node (l.xorShift (Fin.init f)) (r.xorShift (Fin.init f)))
      rw [hlast, ihl, ihr]

private theorem two_mul_halfSumZipNat (g : ℕ → ℕ → ℕ) (hcomm : ∀ a b, g a b = g b a)
    (t : BitTree ℕ 8) (dx : ℕ) (hdx : natToBitString8 dx ≠ 0) :
    2 * halfSumZipNat g dx 128 t = sumZipNat g t (t.xorShift (natToBitString8 dx)) := by
  have hgen : ∀ {n : ℕ} (f : BitString n) (u : BitTree ℕ n) (p : ℕ),
      f ≠ 0 → (∀ k, n = k + 1 → p = 2 ^ k) → (∀ i : Fin n, f i = natBit dx i.val) →
      2 * halfSumZipNat g dx p u = sumZipNat g u (u.xorShift f) := by
    intro n f u p hne hp hf
    induction u generalizing p with
    | leaf a =>
      exfalso
      apply hne
      funext i
      exact Fin.elim0 i
    | node l r ihl ihr =>
      rename_i m
      have hpm : p = 2 ^ m := hp m rfl
      have hnext : ∀ k, m = k + 1 → Nat.div p 2 = 2 ^ k := by
        intro k hk; subst hk; rw [hpm, pow_succ]; change (2 ^ k * 2) / 2 = 2 ^ k; omega
      have hlast : f (Fin.last m) = Nat.beq (Nat.mod (Nat.div dx p) 2) 1 := by
        rw [hf (Fin.last m), hpm]; rfl
      have hinit : ∀ i : Fin m, Fin.init f i = natBit dx i.val := fun i ↦ hf i.castSucc
      change 2 * (if Nat.beq (Nat.mod (Nat.div dx p) 2) 1 then
          sumZipNat g l (r.xorShiftAux dx (Nat.div p 2))
        else Nat.add (halfSumZipNat g dx (Nat.div p 2) l)
          (halfSumZipNat g dx (Nat.div p 2) r)) =
        sumZipNat g (BitTree.node l r) (if f (Fin.last m) then
          BitTree.node (r.xorShift (Fin.init f)) (l.xorShift (Fin.init f))
        else BitTree.node (l.xorShift (Fin.init f)) (r.xorShift (Fin.init f)))
      rw [← hlast]
      cases hfl : f (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hinitNe : Fin.init f ≠ 0 := by
          intro h0
          apply hne
          rw [← Fin.snoc_init_self f, h0, hfl]
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Fin.snoc_last, Bool.zero_eq_false]
          · simp [Fin.snoc_castSucc]
        change 2 * (halfSumZipNat g dx (Nat.div p 2) l + halfSumZipNat g dx (Nat.div p 2) r) =
          sumZipNat g l (l.xorShift (Fin.init f)) + sumZipNat g r (r.xorShift (Fin.init f))
        rw [mul_add, ihl (Fin.init f) (Nat.div p 2) hinitNe hnext hinit,
          ihr (Fin.init f) (Nat.div p 2) hinitNe hnext hinit]
      · simp only [↓reduceIte]
        rw [xorShiftAux_eq_xorShift_gen dx (Fin.init f) r (Nat.div p 2) hnext hinit]
        change 2 * sumZipNat g l (r.xorShift (Fin.init f)) =
          sumZipNat g l (r.xorShift (Fin.init f)) + sumZipNat g r (l.xorShift (Fin.init f))
        have hsym : sumZipNat g r (l.xorShift (Fin.init f)) =
            sumZipNat g l (r.xorShift (Fin.init f)) := by
          rw [sumZipNat_eq_sum, sumZipNat_eq_sum]
          let e : BitString m ≃ BitString m := Equiv.addRight (Fin.init f)
          rw [← Fintype.sum_equiv e
            (fun x ↦ g (l.get x) ((r.xorShift (Fin.init f)).get x))
            (fun y ↦ g (r.get y) ((l.xorShift (Fin.init f)).get y))]
          intro x
          simp only [e, Equiv.coe_addRight, get_xorShift, hcomm]
          have hinv : x + Fin.init f + Fin.init f = x := by
            funext i
            simp [Pi.add_apply, Bool.add_eq_xor]
          rw [hinv]
        rw [hsym, two_mul]
  exact hgen (natToBitString8 dx) t 128 hdx
    (fun k hk ↦ by rw [show k = 7 by omega]; rfl) (fun _ ↦ rfl)

/-- Half-sum of `256 ^ (xor8 a b)` exploiting the pairing involution `x ↦ x ⊕ dx`. -/
@[expose]
def halfSumPow256Xor (dx p : ℕ) (t : BitTree ℕ 8) : ℕ :=
  halfSumZipNat (fun a b ↦ Nat.pow 256 (xor8 a b)) dx p t

private theorem two_mul_halfSumPow256Xor (t : BitTree ℕ 8) (dx : ℕ)
    (hdx : natToBitString8 dx ≠ 0) :
    2 * halfSumPow256Xor dx 128 t =
      ∑ x : BitString 8, 256 ^ xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x) := by
  unfold halfSumPow256Xor
  rw [two_mul_halfSumZipNat _ (fun a b ↦ by rw [xor8_comm]) t dx hdx, sumZipNat_eq_sum]
  rfl

/-- Balanced depth-`k` check that every base-`256` digit of `h` (in positions `0, …, 2^k - 1`)
is at most `B`. -/
@[expose]
def digits256Le (B : ℕ) : ℕ → ℕ → Bool
  | 0, h => Nat.ble h B
  | n + 1, h =>
      match h with
      | 0 => true
      | m + 1 =>
          let base := Nat.pow 256 (Nat.pow 2 n)
          digits256Le B n (Nat.mod (Nat.add m 1) base) &&
            digits256Le B n (Nat.div (Nat.add m 1) base)

private theorem digits256Le_sound (B : ℕ) :
    ∀ (k h : ℕ), h < 256 ^ (2 ^ k) → digits256Le B k h = true →
      ∀ j < 2 ^ k, (h / 256 ^ j) % 256 ≤ B
  | 0, h, hlt, hok, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      have hle : h ≤ B := Nat.ble_eq.mp hok
      have hmod : (h / 256 ^ 0) % 256 = h := by
        rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using hlt)]
      omega
  | n + 1, h, hlt, hok, j, hj => by
      cases h with
      | zero =>
        simp
      | succ m =>
        set base := 256 ^ (2 ^ n)
        have hbase_pos : 0 < base := Nat.pow_pos (by omega)
        have hsq : base * base = 256 ^ (2 ^ (n + 1)) := by
          dsimp only [base]
          rw [← pow_add, pow_succ, mul_two]
        have hmod_lt : (m + 1) % base < base := Nat.mod_lt _ hbase_pos
        have hdiv_lt : (m + 1) / base < base := by
          rw [Nat.div_lt_iff_lt_mul hbase_pos, hsq]
          exact hlt
        simp only [digits256Le, Bool.and_eq_true] at hok
        rcases hok with ⟨hlo, hhi⟩
        by_cases hjlt : j < 2 ^ n
        · have hdvd : 256 ^ (j + 1) ∣ base := by
            dsimp only [base]
            exact Nat.pow_dvd_pow 256 (by omega)
          rcases hdvd with ⟨q, hq⟩
          have hdecomp : m + 1 = (m + 1) % base + base * ((m + 1) / base) :=
            (Nat.mod_add_div (m + 1) base).symm
          have hdiv_eq : (m + 1) / 256 ^ j =
              ((m + 1) % base) / 256 ^ j + 256 * (q * ((m + 1) / base)) := by
            have hstep : base * ((m + 1) / base) = 256 ^ j * (256 * (q * ((m + 1) / base))) := by
              rw [hq, pow_succ]
              ring
            conv_lhs => rw [hdecomp, hstep, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
          rw [hdiv_eq, Nat.add_mul_mod_self_left]
          exact digits256Le_sound B n ((m + 1) % base) hmod_lt hlo j hjlt
        · set r := j - 2 ^ n
          have hrlt : r < 2 ^ n := by
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
            omega
          have hj_eq : j = 2 ^ n + r := by omega
          have hdiv_eq : (m + 1) / 256 ^ j = ((m + 1) / base) / 256 ^ r := by
            rw [hj_eq, pow_add, ← Nat.div_div_eq_div_mul]
          rw [hdiv_eq]
          exact digits256Le_sound B n ((m + 1) / base) hdiv_lt hhi r hrlt

private theorem sum_range_lt_pow256 (c : ℕ → ℕ) :
    ∀ (N : ℕ), (∀ i < N, c i < 256) → ∑ i ∈ Finset.range N, c i * 256 ^ i < 256 ^ N
  | 0, _ => by simp
  | N + 1, hc => by
      rw [Finset.sum_range_succ]
      have hih := sum_range_lt_pow256 c N (fun i hi ↦ hc i (by omega))
      have hN : c N ≤ 255 := by have := hc N (by omega); omega
      have hpow : 256 ^ (N + 1) = 256 ^ N + 255 * 256 ^ N := by rw [pow_succ]; omega
      calc ∑ i ∈ Finset.range N, c i * 256 ^ i + c N * 256 ^ N
          < 256 ^ N + c N * 256 ^ N := by omega
        _ ≤ 256 ^ N + 255 * 256 ^ N := Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _
        _ = 256 ^ (N + 1) := hpow.symm

private theorem sum_pow256_div_mod (N : ℕ) (c : ℕ → ℕ) (hc : ∀ i < N, c i < 256)
    (y : ℕ) (hy : y < N) :
    ((∑ i ∈ Finset.range N, c i * 256 ^ i) / 256 ^ y) % 256 = c y := by
  have hsplit :
      ∑ i ∈ Finset.range N, c i * 256 ^ i =
        (∑ i ∈ Finset.range y, c i * 256 ^ i) + c y * 256 ^ y +
          ∑ i ∈ Finset.Ico (y + 1) N, c i * 256 ^ i := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun i ↦ c i * 256 ^ i) (by omega : y + 1 ≤ N)).symm
    rw [Finset.sum_range_succ _ y] at h1
    exact h1
  have hlow : ∑ i ∈ Finset.range y, c i * 256 ^ i < 256 ^ y :=
    sum_range_lt_pow256 c y (fun i hi ↦ hc i (by omega))
  have hhigh_dvd : 256 ^ (y + 1) ∣ ∑ i ∈ Finset.Ico (y + 1) N, c i * 256 ^ i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hiy : y + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 256 hiy) _
  rcases hhigh_dvd with ⟨q, hq⟩
  have hdiv :
      (∑ i ∈ Finset.range N, c i * 256 ^ i) / 256 ^ y = c y + 256 * q := by
    rw [hsplit, hq]
    have hre :
        (∑ i ∈ Finset.range y, c i * 256 ^ i) + c y * 256 ^ y + 256 ^ (y + 1) * q =
          (∑ i ∈ Finset.range y, c i * 256 ^ i) + 256 ^ y * (c y + 256 * q) := by
      rw [pow_succ]
      ring
    rw [hre, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlow, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc y hy)]

private theorem halfSumPow256Xor_eq_sum (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (dx : ℕ) (hdx : natToBitString8 dx ≠ 0) :
    halfSumPow256Xor dx 128 t =
      ∑ y ∈ Finset.range 256,
        (dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y) / 2) * 256 ^ y := by
  have htwo := two_mul_halfSumPow256Xor t dx hdx
  have hmaps : ∀ x ∈ (Finset.univ : Finset (BitString 8)),
      xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x) ∈ Finset.range 256 := fun x _ ↦
    Finset.mem_range.mpr (xor8_lt_256 _ _)
  have hfib :=
    (Finset.sum_fiberwise_of_maps_to hmaps
      (fun x ↦ 256 ^ xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x))).symm
  have hcard (y : ℕ) (hy : y < 256) :
      #{x ∈ (Finset.univ : Finset (BitString 8)) |
          xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x) = y} =
        dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y) := by
    rw [dpCount_eq_card]
    refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, get_xorShift,
      sboxOfNatTree_apply ht]
    rw [xor8_eq_val_equivFin]
    constructor
    · intro hval
      let b : Byte := ⟨y, hy⟩
      have hb : BitString.equivFin 8 (natToBitString8 (t.get x) +
          natToBitString8 (t.get (x + natToBitString8 dx))) = b := Fin.ext hval
      have hsymm := congrArg (BitString.equivFin 8).symm hb
      rw [Equiv.symm_apply_apply, ← natToBitString8_eq_equivFin_symm b] at hsymm
      exact hsymm
    · intro hbit
      rw [hbit]
      let b : Byte := ⟨y, hy⟩
      have hsymm : natToBitString8 y = (BitString.equivFin 8).symm b :=
        natToBitString8_eq_equivFin_symm b
      rw [hsymm, Equiv.apply_symm_apply]
  have hrhs :
      ∑ x : BitString 8, 256 ^ xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x) =
        2 * ∑ y ∈ Finset.range 256,
          (dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y) / 2) * 256 ^ y := by
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hconst :
        ∑ x ∈ Finset.univ with xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x) = y,
            256 ^ xor8 (t.get x) ((t.xorShift (natToBitString8 dx)).get x) =
          ∑ _x ∈ Finset.univ with xor8 (t.get _x) ((t.xorShift (natToBitString8 dx)).get _x) = y,
            256 ^ y := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, hcard y (Finset.mem_range.mp hy)]
    have hev : Even (dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y)) :=
      even_dpCount (sboxOfNatTree t) hdx (natToBitString8 y)
    rcases hev with ⟨k, hk⟩
    rw [hk]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    ring
  rw [hrhs] at htwo
  omega

/-- Pure-`Nat` GMP base-256 DP upper-bound check: tests whether every differential count for input
difference `dx ≠ 0` is at most `2 * halfBound`. -/
@[expose]
def dpRowHalfLe (t : BitTree ℕ 8) (dx halfBound : ℕ) : Bool :=
  digits256Le halfBound 8 (halfSumPow256Xor dx 128 t)

/-- Soundness of `dpRowHalfLe`: if `t.dpRowHalfLe dx halfBound = true` (`natToBitString8 dx ≠ 0`),
then `dpCount (sboxOfNatTree t) (natToBitString8 dx) dy ≤ 2 * halfBound` for every `dy`. -/
theorem dpCount_le_of_dpRowHalfLe (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (dx halfBound : ℕ) (hdx : natToBitString8 dx ≠ 0)
    (hok : t.dpRowHalfLe dx halfBound = true) (dy : BitString 8) :
    dpCount (sboxOfNatTree t) (natToBitString8 dx) dy ≤ 2 * halfBound := by
  have hsum := halfSumPow256Xor_eq_sum t ht dx hdx
  have hc (y : ℕ) (_ : y < 256) :
      dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y) / 2 < 256 := by
    have hle : dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y) ≤ 256 := by
      rw [dpCount_eq_card]
      calc #(Finset.univ.filter _) ≤ #(Finset.univ : Finset (BitString 8)) :=
            Finset.card_filter_le _ _
        _ = 256 := by rw [Finset.card_univ, Fintype.card_pi]; simp
    omega
  have hlt : halfSumPow256Xor dx 128 t < 256 ^ (2 ^ 8) := by
    rw [hsum]
    exact sum_range_lt_pow256 _ 256 hc
  have hdig := digits256Le_sound halfBound 8 (halfSumPow256Xor dx 128 t) hlt hok
  set y : Byte := BitString.equivFin 8 dy
  have hdy : natToBitString8 y.val = dy := by
    rw [natToBitString8_eq_equivFin_symm, Equiv.symm_apply_apply]
  have hle_half :
      dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y.val) / 2 ≤ halfBound := by
    have h1 := hdig y.val y.isLt
    rw [hsum, sum_pow256_div_mod 256 _ hc y.val y.isLt] at h1
    exact h1
  have hev := even_dpCount (sboxOfNatTree t) hdx dy
  rw [hdy] at hle_half
  rcases hev with ⟨k, hk⟩
  omega

/-- Exact extraction of `dpCount` at a concrete witness `(dx, dy)` from the base-256 digit of
`halfSumPow256Xor dx 128 t`. -/
theorem dpCount_eq_two_mul_halfDigit (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (dx y : ℕ) (hdx : natToBitString8 dx ≠ 0) (hy : y < 256) :
    dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 y) =
      2 * ((halfSumPow256Xor dx 128 t / 256 ^ y) % 256) := by
  have hsum := halfSumPow256Xor_eq_sum t ht dx hdx
  have hc (i : ℕ) (_ : i < 256) :
      dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 i) / 2 < 256 := by
    have hle : dpCount (sboxOfNatTree t) (natToBitString8 dx) (natToBitString8 i) ≤ 256 := by
      rw [dpCount_eq_card]
      calc #(Finset.univ.filter _) ≤ #(Finset.univ : Finset (BitString 8)) :=
            Finset.card_filter_le _ _
        _ = 256 := by rw [Finset.card_univ, Fintype.card_pi]; simp
    omega
  rw [hsum, sum_pow256_div_mod 256 _ hc y hy]
  have hev := even_dpCount (sboxOfNatTree t) hdx (natToBitString8 y)
  rcases hev with ⟨k, hk⟩
  omega


/-! ### Packed 64-Bit SAC and Hamming-Weight BIC-SAC Evaluators -/

/-- Pack all `8` bit-flip indicators between `a` and `b` into a single `64`-bit base-`256` word. -/
@[expose]
def sacWord8 (a b : ℕ) : ℕ :=
  Nat.add
    (Nat.add
      (Nat.add (if Nat.beq (Nat.mod a 2) (Nat.mod b 2) then 0 else 1)
        (if Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2) then 0 else 256))
      (Nat.add (if Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2) then 0 else 65536)
        (if Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2) then 0 else 16777216)))
    (Nat.add
      (Nat.add
        (if Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2) then 0
          else 4294967296)
        (if Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2) then 0
          else 1099511627776))
      (Nat.add
        (if Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2) then 0
          else 281474976710656)
        (if Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2) then 0
          else 72057594037927936)))

private theorem sacWord8_comm (a b : ℕ) : sacWord8 a b = sacWord8 b a := by
  have hsym (x y : ℕ) : Nat.beq x y = Nat.beq y x :=
    Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, Nat.beq_eq]; exact eq_comm)
  unfold sacWord8
  rw [hsym (Nat.mod a 2), hsym (Nat.mod (Nat.div a 2) 2), hsym (Nat.mod (Nat.div a 4) 2),
    hsym (Nat.mod (Nat.div a 8) 2), hsym (Nat.mod (Nat.div a 16) 2),
    hsym (Nat.mod (Nat.div a 32) 2), hsym (Nat.mod (Nat.div a 64) 2),
    hsym (Nat.mod (Nat.div a 128) 2)]

private theorem bitFlipIndicator_eq (a b w : ℕ) :
    (if Nat.beq (Nat.mod (Nat.div a (2 ^ w)) 2) (Nat.mod (Nat.div b (2 ^ w)) 2) = true
      then (0 : ℕ) else 1) =
    if natBit a w ≠ natBit b w then 1 else 0 := by
  have hbeq := beq_mod2_iff_xor_false (Nat.div a (2 ^ w)) (Nat.div b (2 ^ w))
  rw [hbeq]
  change (if (!(natBit a w ^^ natBit b w)) = true then (0 : ℕ) else 1) =
    if natBit a w ≠ natBit b w then 1 else 0
  have hiff (u v : Bool) :
      (if (!(u ^^ v)) = true then (0 : ℕ) else 1) = if u ≠ v then 1 else 0 := by
    cases u <;> cases v <;> decide
  exact hiff _ _

private theorem sacWord8_eq_sum (a b : ℕ) :
    sacWord8 a b =
      ∑ w : Fin 8, (if natBit a w.val ≠ natBit b w.val then 1 else 0) * 256 ^ w.val := by
  rw [Fin.sum_univ_eight]
  have hd0 (m : ℕ) : Nat.div m (2 ^ 0) = m := Nat.div_one m
  have hw (k : ℕ) (p : ℕ) (hp : 256 ^ k = p) :
      (if Nat.beq (Nat.mod (Nat.div a (2 ^ k)) 2) (Nat.mod (Nat.div b (2 ^ k)) 2) = true
        then 0 else p) =
      (if natBit a k ≠ natBit b k then 1 else 0) * 256 ^ k := by
    rw [hp, ← bitFlipIndicator_eq]
    split_ifs <;> simp
  have h0 := hw 0 1 (by decide)
  have h1 := hw 1 256 (by decide)
  have h2 := hw 2 65536 (by decide)
  have h3 := hw 3 16777216 (by decide)
  have h4 := hw 4 4294967296 (by decide)
  have h5 := hw 5 1099511627776 (by decide)
  have h6 := hw 6 281474976710656 (by decide)
  have h7 := hw 7 72057594037927936 (by decide)
  simp only [hd0, pow_one, show (2 : ℕ) ^ 2 = 4 from rfl, show (2 : ℕ) ^ 3 = 8 from rfl,
    show (2 : ℕ) ^ 4 = 16 from rfl, show (2 : ℕ) ^ 5 = 32 from rfl,
    show (2 : ℕ) ^ 6 = 64 from rfl,
    show (2 : ℕ) ^ 7 = 128 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold sacWord8
  change (((if Nat.beq (Nat.mod a 2) (Nat.mod b 2) = true then 0 else 1) +
      (if Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2) = true then 0 else 256)) +
    ((if Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2) = true then 0 else 65536) +
      (if Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2) = true then 0
        else 16777216))) +
    (((if Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2) = true then 0
        else 4294967296) +
      (if Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2) = true then 0
        else 1099511627776)) +
    ((if Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2) = true then 0
        else 281474976710656) +
      (if Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2) = true then 0
        else 72057594037927936))) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 8).val = 2 from rfl,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  ring

private theorem even_sacCount {n m : ℕ} (S : SBox n m) (r : Fin n) (w : Fin m) :
    Even (sacCount S r w) := by
  let S' : SBox n 1 := fun x _ ↦ S x w
  have hne : unitVec r ≠ 0 := by
    intro h0
    have h1 := congrFun h0 r
    simp [unitVec_apply] at h1
  have heq : sacCount S r w = dpCount S' (unitVec r) (fun _ ↦ true) := by
    rw [sacCount_eq_card, dpCount_eq_card]
    refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
    constructor
    · intro h
      funext i
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases h1 : S x w <;> cases h2 : S (x + unitVec r) w <;> simp_all
    · intro h
      have h0 := congrFun h 0
      simp only [Pi.add_apply, Bool.add_eq_xor] at h0
      cases h1 : S x w <;> cases h2 : S (x + unitVec r) w <;> simp_all
  rw [heq]
  exact even_dpCount S' hne (fun _ ↦ true)

/-- Half-sum of packed `64`-bit SAC words for input-bit flip `r : ℕ`. -/
@[expose]
def halfSumSacWord (t : BitTree ℕ 8) (r : ℕ) : ℕ :=
  halfSumZipNat sacWord8 (2 ^ r) 128 t

/-- Exact extraction of all `8` SAC counts for input bit `r` from a single `64`-bit integer
`t.halfSumSacWord r.val`. -/
theorem sacCount_eq_two_mul_halfSacDigit (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (r w : Fin 8) :
    sacCount (sboxOfNatTree t) r w = 2 * ((t.halfSumSacWord r.val / 256 ^ w.val) % 256) := by
  have hunit_ne : natToBitString8 (2 ^ r.val) ≠ 0 := by
    rw [← unitVec_eq_natToBitString8]
    intro h0
    have h1 := congrFun h0 r
    simp [unitVec_apply] at h1
  have htwo := two_mul_halfSumZipNat sacWord8 sacWord8_comm t (2 ^ r.val) hunit_ne
  rw [sumZipNat_eq_sum] at htwo
  have hsum_eq :
      ∑ x : BitString 8, sacWord8 (t.get x) ((t.xorShift (natToBitString8 (2 ^ r.val))).get x) =
        2 * ∑ i ∈ Finset.range 8,
          (if h : i < 8 then sacCount (sboxOfNatTree t) r ⟨i, h⟩ / 2 else 0) * 256 ^ i := by
    simp_rw [sacWord8_eq_sum]
    rw [Finset.sum_comm, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦
      ∑ x : BitString 8,
        (if natBit (t.get x) i ≠ natBit ((t.xorShift (natToBitString8 (2 ^ r.val))).get x) i then 1
          else 0) * 256 ^ i)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi8 : i < 8 := Finset.mem_range.mp hi
    simp only [hi8, ↓reduceDIte]
    rw [← Finset.sum_mul]
    have hcnt :
        ∑ x : BitString 8,
            (if natBit (t.get x) i ≠ natBit ((t.xorShift (natToBitString8 (2 ^ r.val))).get x) i
              then 1 else 0) =
          sacCount (sboxOfNatTree t) r ⟨i, hi8⟩ := by
      rw [sacCount_eq_card, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [get_xorShift, ← unitVec_eq_natToBitString8, sboxOfNatTree_apply ht,
        sboxOfNatTree_apply ht]
      change (if natBit (t.get x) i ≠ natBit (t.get (x + unitVec r)) i then (1 : ℕ) else 0) =
        if (natBit (t.get x) i ^^ natBit (t.get (x + unitVec r)) i) = true then 1 else 0
      have hiff (u v : Bool) :
          (if u ≠ v then (1 : ℕ) else 0) = if (u ^^ v) = true then 1 else 0 := by
        cases u <;> cases v <;> decide
      exact hiff _ _
    rw [hcnt]
    obtain ⟨k, hk⟩ := even_sacCount (sboxOfNatTree t) r ⟨i, hi8⟩
    rw [hk]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    ring
  have hhalf :
      t.halfSumSacWord r.val =
        ∑ i ∈ Finset.range 8,
          (if h : i < 8 then sacCount (sboxOfNatTree t) r ⟨i, h⟩ / 2 else 0) * 256 ^ i := by
    unfold halfSumSacWord
    omega
  have hc (i : ℕ) (hi : i < 8) :
      (if h : i < 8 then sacCount (sboxOfNatTree t) r ⟨i, h⟩ / 2 else 0) < 256 := by
    simp only [hi, ↓reduceDIte]
    have hle : sacCount (sboxOfNatTree t) r ⟨i, hi⟩ ≤ 256 := by
      rw [sacCount_eq_card]
      calc #(Finset.univ.filter _) ≤ #(Finset.univ : Finset (BitString 8)) :=
            Finset.card_filter_le _ _
        _ = 256 := by rw [Finset.card_univ, Fintype.card_pi]; simp
    omega
  rw [hhalf, sum_pow256_div_mod 8 _ hc w.val w.isLt]
  simp only [w.isLt, ↓reduceDIte]
  obtain ⟨k, hk⟩ := even_sacCount (sboxOfNatTree t) r w
  rw [hk]
  omega

/-- Hamming-weight product `d * (8 - d)` counting unordered output-bit pairs `(j < k)` whose XOR
flips between `a` and `b`. -/
@[expose]
def bicWeight8 (a b : ℕ) : ℕ :=
  let d :=
    Nat.add
      (Nat.add
        (Nat.add (if Nat.beq (Nat.mod a 2) (Nat.mod b 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2) then 0 else 1))
        (Nat.add (if Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2) then 0 else 1)))
      (Nat.add
        (Nat.add (if Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2) then 0 else 1))
        (Nat.add (if Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2) then 0 else 1)))
  match d with
  | 0 => 0
  | k + 1 => Nat.mul (Nat.add k 1) (Nat.sub 7 k)

private theorem bicWeight8_comm (a b : ℕ) : bicWeight8 a b = bicWeight8 b a := by
  have hsym (x y : ℕ) : Nat.beq x y = Nat.beq y x :=
    Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, Nat.beq_eq]; exact eq_comm)
  unfold bicWeight8
  dsimp only
  rw [hsym (Nat.mod a 2), hsym (Nat.mod (Nat.div a 2) 2), hsym (Nat.mod (Nat.div a 4) 2),
    hsym (Nat.mod (Nat.div a 8) 2), hsym (Nat.mod (Nat.div a 16) 2),
    hsym (Nat.mod (Nat.div a 32) 2), hsym (Nat.mod (Nat.div a 64) 2),
    hsym (Nat.mod (Nat.div a 128) 2)]

private theorem card_lt_ne_eq_mul_compl (f : Fin 8 → Bool) :
    #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ f p.1 ≠ f p.2) =
      #(Finset.univ.filter fun w : Fin 8 ↦ f w = true) *
        (8 - #(Finset.univ.filter fun w : Fin 8 ↦ f w = true)) := by
  set A := Finset.univ.filter fun w : Fin 8 ↦ f w = true
  set B := Finset.univ.filter fun w : Fin 8 ↦ f w = false
  have hAB : #A + #B = 8 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hA hB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      rw [hA] at hB
      exact absurd hB (by decide)
    have hunion : A ∪ B = Finset.univ := by
      ext w
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases f w <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hB_eq : #B = 8 - #A := by omega
  have hsym_card :
      #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.2 < p.1 ∧ f p.1 ≠ f p.2) =
        #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ f p.1 ≠ f p.2) := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, Ne.symm hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp.1, Ne.symm hp.2], rfl⟩
  have htot1 :
      #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ f p.1 ≠ f p.2) =
        2 * #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ f p.1 ≠ f p.2) := by
    have hdisj :
        Disjoint (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ f p.1 ≠ f p.2)
          (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.2 < p.1 ∧ f p.1 ≠ f p.2) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1.1 h2.1
    have hunion :
        (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ f p.1 ≠ f p.2) ∪
          (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.2 < p.1 ∧ f p.1 ≠ f p.2) =
          Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ f p.1 ≠ f p.2 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
      · intro hne
        have hpne : p.1 ≠ p.2 := fun heq ↦ hne (congrArg f heq)
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · exact Or.inl ⟨hlt, hne⟩
        · exact Or.inr ⟨hgt, hne⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hsym_card, two_mul]
  have htot2 :
      #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ f p.1 ≠ f p.2) = 2 * (#A * #B) := by
    have hdisj : Disjoint (A ×ˢ B) (B ×ˢ A) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [A, B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.1] at h2
      exact absurd h2.1 (by decide)
    have hunion :
        (A ×ˢ B) ∪ (B ×ˢ A) = Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ f p.1 ≠ f p.2 := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases f p.1 <;> cases f p.2 <;> decide
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      mul_comm #B #A, two_mul]
  rw [hB_eq] at htot2
  omega

private theorem bicWeight8_eq_card_pairs (a b : ℕ) :
    bicWeight8 a b =
      #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
          p.1 < p.2 ∧
          (natBit a p.1.val ^^ natBit a p.2.val) ≠ (natBit b p.1.val ^^ natBit b p.2.val)) := by
  let f : Fin 8 → Bool := fun w ↦ natBit a w.val != natBit b w.val
  have hf_iff (j k : Fin 8) :
      ((natBit a j.val ^^ natBit a k.val) ≠ (natBit b j.val ^^ natBit b k.val)) ↔ f j ≠ f k := by
    dsimp only [f]
    cases natBit a j.val <;> cases natBit a k.val <;>
      cases natBit b j.val <;> cases natBit b k.val <;> decide
  have hcard_eq :
      #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
          p.1 < p.2 ∧
          (natBit a p.1.val ^^ natBit a p.2.val) ≠ (natBit b p.1.val ^^ natBit b p.2.val)) =
        #(Finset.univ.filter fun w : Fin 8 ↦ f w = true) *
          (8 - #(Finset.univ.filter fun w : Fin 8 ↦ f w = true)) := by
    rw [← card_lt_ne_eq_mul_compl f]
    refine congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf_iff]
  rw [hcard_eq]
  have hd_eq :
      ((if Nat.beq (Nat.mod a 2) (Nat.mod b 2) = true then 0 else 1) +
        (if Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2) = true then 0 else 1) +
        ((if Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2) = true then 0 else 1) +
          (if Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2) = true then 0 else 1))) +
      ((if Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2) = true then 0 else 1) +
        (if Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2) = true then 0 else 1) +
        ((if Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2) = true then 0 else 1) +
          (if Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2) = true then 0
            else 1))) =
        #(Finset.univ.filter fun w : Fin 8 ↦ f w = true) := by
    rw [Finset.card_filter, Fin.sum_univ_eight]
    have hd0 (m : ℕ) : Nat.div m (2 ^ 0) = m := Nat.div_one m
    have hbit (k : Fin 8) :
        (if Nat.beq (Nat.mod (Nat.div a (2 ^ k.val)) 2) (Nat.mod (Nat.div b (2 ^ k.val)) 2) = true
          then (0 : ℕ) else 1) = if f k = true then 1 else 0 := by
      rw [bitFlipIndicator_eq]
      dsimp only [f]
      have hiff (u v : Bool) :
          (if u ≠ v then (1 : ℕ) else 0) = if (u != v) = true then 1 else 0 := by
        cases u <;> cases v <;> decide
      exact hiff _ _
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
    have h4 := hbit 4; have h5 := hbit 5; have h6 := hbit 6; have h7 := hbit 7
    simp only [Fin.val_zero, hd0, Fin.val_one, pow_one,
      show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl,
      show (2 : ℕ) ^ 2 = 4 from rfl, show (2 : ℕ) ^ 3 = 8 from rfl,
      show (2 : ℕ) ^ 4 = 16 from rfl, show (2 : ℕ) ^ 5 = 32 from rfl,
      show (2 : ℕ) ^ 6 = 64 from rfl,
      show (2 : ℕ) ^ 7 = 128 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  unfold bicWeight8
  dsimp only
  set d :=
    Nat.add
      (Nat.add
        (Nat.add (if Nat.beq (Nat.mod a 2) (Nat.mod b 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2) then 0 else 1))
        (Nat.add (if Nat.beq (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2) then 0 else 1)))
      (Nat.add
        (Nat.add (if Nat.beq (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2) then 0 else 1))
        (Nat.add (if Nat.beq (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2) then 0 else 1)
          (if Nat.beq (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2) then 0 else 1)))
  have hdeq : d = #(Finset.univ.filter fun w : Fin 8 ↦ f w = true) := hd_eq
  rw [← hdeq]
  cases d with
  | zero => simp
  | succ k =>
    change (k + 1) * (7 - k) = (k + 1) * (8 - (k + 1))
    congr 1
    omega

/-- Half-sum of BIC-SAC Hamming weights `d * (8 - d)` for input bit `r : ℕ`. -/
@[expose]
def halfSumBicWeight (t : BitTree ℕ 8) (r : ℕ) : ℕ :=
  halfSumZipNat bicWeight8 (2 ^ r) 128 t

/-- Exact sum of `bicSacCount (sboxOfNatTree t) r j k` over all `28` unordered pairs `j < k`,
computed in a single `128`-leaf pass via `halfSumBicWeight`. -/
theorem sum_bicSacCount_eq_two_mul_halfSumBicWeight (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (r : Fin 8) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦ p.1 < p.2),
      bicSacCount (sboxOfNatTree t) r p.1 p.2 = 2 * t.halfSumBicWeight r.val := by
  have hunit_ne : natToBitString8 (2 ^ r.val) ≠ 0 := by
    rw [← unitVec_eq_natToBitString8]
    intro h0
    have h1 := congrFun h0 r
    simp [unitVec_apply] at h1
  unfold halfSumBicWeight
  rw [two_mul_halfSumZipNat bicWeight8 bicWeight8_comm t (2 ^ r.val) hunit_ne, sumZipNat_eq_sum]
  have hstep :
      ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦ p.1 < p.2),
          bicSacCount (sboxOfNatTree t) r p.1 p.2 =
        ∑ x : BitString 8,
          ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦ p.1 < p.2),
            if (natBit (t.get x) p.1.val ^^ natBit (t.get x) p.2.val) ≠
                (natBit ((t.xorShift (natToBitString8 (2 ^ r.val))).get x) p.1.val ^^
                  natBit ((t.xorShift (natToBitString8 (2 ^ r.val))).get x) p.2.val)
            then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [bicSacCount_eq_card, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [get_xorShift, ← unitVec_eq_natToBitString8, sboxOfNatTree_apply ht,
      sboxOfNatTree_apply ht]
    change (if ((natBit (t.get x) p.1.val ^^ natBit (t.get x) p.2.val) ^^
        (natBit (t.get (x + unitVec r)) p.1.val ^^ natBit (t.get (x + unitVec r)) p.2.val)) = true
      then (1 : ℕ) else 0) =
      if (natBit (t.get x) p.1.val ^^ natBit (t.get x) p.2.val) ≠
        (natBit (t.get (x + unitVec r)) p.1.val ^^ natBit (t.get (x + unitVec r)) p.2.val)
      then 1 else 0
    have hiff (u v : Bool) :
        (if (u ^^ v) = true then (1 : ℕ) else 0) = if u ≠ v then 1 else 0 := by
      cases u <;> cases v <;> decide
    exact hiff _ _
  rw [hstep]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bicWeight8_eq_card_pairs, Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hlt : p.1 < p.2 <;> simp [hlt]


/-! ### GMP Base-1024 Packed Fast Walsh–Hadamard Transform Evaluator (Section 4.4) -/

/-- Precomputed base-1024 block shifts `1024 ^ (2 ^ k)` for `k = 0, …, 7`. -/
@[expose]
def shift1024 : ℕ → ℕ
  | 0 => 1024
  | 1 => 1048576
  | 2 => 1099511627776
  | 3 => 1208925819614629174706176
  | 4 => 1461501637330902918203684832716283019655932542976
  | 5 => 1024 ^ 32
  | 6 => 1024 ^ 64
  | 7 => 1024 ^ 128
  | _ => 1

/-- Precomputed non-negative difference-bias blocks `2^(k+1) * ∑_{j < 2^k} 1024^j` for `k < 8`. -/
@[expose]
def cBias1024 : ℕ → ℕ
  | 0 => 2
  | 1 => 4 * (1024 ^ 2 - 1) / 1023
  | 2 => 8 * (1024 ^ 4 - 1) / 1023
  | 3 => 16 * (1024 ^ 8 - 1) / 1023
  | 4 => 32 * (1024 ^ 16 - 1) / 1023
  | 5 => 64 * (1024 ^ 32 - 1) / 1023
  | 6 => 128 * (1024 ^ 64 - 1) / 1023
  | 7 => 256 * (1024 ^ 128 - 1) / 1023
  | _ => 0

/-- Linear-use GMP base-1024 packed Fast Walsh–Hadamard Transform: packs all `2^n` shifted Walsh
coefficients `W(φ) + 2^n ∈ [0, 2^(n+1)]` into a single `ℕ` with each recursive call evaluated
strictly once (`fl * (S + 1) + C * S - fr * (S - 1)`). -/
@[expose]
def fwhtPack (β : ℕ) : (n : ℕ) → BitTree ℕ n → ℕ
  | 0 => fun
    | .leaf b => if natDot8 b β then 0 else 2
  | k + 1 => fun
    | .node l r =>
      Nat.sub
        (Nat.add (Nat.mul (fwhtPack β k l) (Nat.add (shift1024 k) 1))
          (Nat.mul (cBias1024 k) (shift1024 k)))
        (Nat.mul (fwhtPack β k r) (Nat.sub (shift1024 k) 1))

/-- Balanced binary-tree checker verifying every base-`1024` digit of `w` lies in `[lo, hi]`. -/
@[expose]
def checkInRange1024 (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, w => Nat.ble lo w && Nat.ble w hi
  | _ + 1, 0 => Nat.ble lo 0 && Nat.ble 0 hi
  | k + 1, n + 1 =>
    checkInRange1024 lo hi k (Nat.mod (Nat.add n 1) (shift1024 k)) &&
    checkInRange1024 lo hi k (Nat.div (Nat.add n 1) (shift1024 k))

/-- Fast GMP base-1024 check that every Walsh coefficient of component `β` has magnitude `≤ B`. -/
@[expose]
def walshPackLe (t : BitTree ℕ 8) (β bound : ℕ) : Bool :=
  checkInRange1024 (256 - bound) (256 + bound) 8 (fwhtPack β 8 t)

/-- Short-circuiting `if`-based range checker avoiding `Bool.and` elaboration recursion depth. -/
@[expose]
def checkRangeIf (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => if f lo then checkRangeIf f (Nat.add lo 1) len else false

/-- Soundness of `checkRangeIf`. -/
theorem checkRangeIf_eq_true_iff (f : ℕ → Bool) :
    ∀ (lo len : ℕ), checkRangeIf f lo len = true ↔ ∀ k : ℕ, lo ≤ k → k < lo + len → f k = true
  | lo, 0 => by
      simp only [checkRangeIf, add_zero, true_iff]
      intro k h1 h2
      omega
  | lo, len + 1 => by
      simp only [checkRangeIf]
      cases hf : f lo
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        intro h
        have h0 := h lo le_rfl (by omega)
        rw [hf] at h0
        exact Bool.false_ne_true h0
      · simp only [↓reduceIte, checkRangeIf_eq_true_iff]
        constructor
        · intro hrest k h1 h2
          by_cases hk : k = lo
          · subst hk; exact hf
          · exact hrest k (by change lo + 1 ≤ k; omega) (by change k < lo + 1 + len; omega)
        · intro h k h1 h2
          exact h k (by change lo + 1 ≤ k at h1; omega) (by change k < lo + 1 + len at h2; omega)

private theorem shift1024_eq (k : ℕ) (hk : k < 8) : shift1024 k = 1024 ^ (2 ^ k) := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem geom_sum_1024 (M : ℕ) :
    1023 * ∑ i ∈ Finset.range M, 1024 ^ i + 1 = 1024 ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem mul_pow1024_sub_one_div (c M : ℕ) :
    c * (1024 ^ M - 1) / 1023 = c * ∑ i ∈ Finset.range M, 1024 ^ i := by
  have hg := geom_sum_1024 M
  have hsub : 1024 ^ M - 1 = 1023 * ∑ i ∈ Finset.range M, 1024 ^ i := by omega
  rw [hsub, show c * (1023 * ∑ i ∈ Finset.range M, 1024 ^ i) =
      (c * ∑ i ∈ Finset.range M, 1024 ^ i) * 1023 by ring,
    Nat.mul_div_cancel _ (by omega)]

private theorem cBias1024_eq (k : ℕ) (hk : k < 8) :
    cBias1024 k = 2 ^ (k + 1) * ∑ i ∈ Finset.range (2 ^ k), 1024 ^ i := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [cBias1024]
  · rw [cBias1024, show (2 ^ (1 + 1) : ℕ) = 4 by rfl, show (2 ^ 1 : ℕ) = 2 by rfl]
    exact mul_pow1024_sub_one_div 4 2
  · rw [cBias1024, show (2 ^ (2 + 1) : ℕ) = 8 by rfl, show (2 ^ 2 : ℕ) = 4 by rfl]
    exact mul_pow1024_sub_one_div 8 4
  · rw [cBias1024, show (2 ^ (3 + 1) : ℕ) = 16 by rfl, show (2 ^ 3 : ℕ) = 8 by rfl]
    exact mul_pow1024_sub_one_div 16 8
  · rw [cBias1024, show (2 ^ (4 + 1) : ℕ) = 32 by rfl, show (2 ^ 4 : ℕ) = 16 by rfl]
    exact mul_pow1024_sub_one_div 32 16
  · rw [cBias1024, show (2 ^ (5 + 1) : ℕ) = 64 by rfl, show (2 ^ 5 : ℕ) = 32 by rfl]
    exact mul_pow1024_sub_one_div 64 32
  · rw [cBias1024, show (2 ^ (6 + 1) : ℕ) = 128 by rfl, show (2 ^ 6 : ℕ) = 64 by rfl]
    exact mul_pow1024_sub_one_div 128 64
  · rw [cBias1024, show (2 ^ (7 + 1) : ℕ) = 256 by rfl, show (2 ^ 7 : ℕ) = 128 by rfl]
    exact mul_pow1024_sub_one_div 256 128

private def bitVal : {n : ℕ} → BitString n → ℕ
  | 0, _ => 0
  | k + 1, φ => bitVal (Fin.init φ) + if φ (Fin.last k) then 2 ^ k else 0

private theorem bitVal_lt : ∀ {n : ℕ} (φ : BitString n), bitVal φ < 2 ^ n
  | 0, _ => by simp [bitVal]
  | k + 1, φ => by
      have ih := bitVal_lt (Fin.init φ)
      simp only [bitVal, pow_succ, mul_two]
      split_ifs <;> omega

private theorem bitVal_injective : ∀ {n : ℕ}, Function.Injective (@bitVal n)
  | 0, x, y, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, x, y, h => by
      have hx := bitVal_lt (Fin.init x)
      have hy := bitVal_lt (Fin.init y)
      simp only [bitVal] at h
      have hlast : x (Fin.last k) = y (Fin.last k) := by
        cases hx0 : x (Fin.last k) <;> cases hy0 : y (Fin.last k)
        · rfl
        · simp [hx0, hy0] at h; omega
        · simp [hx0, hy0] at h; omega
        · rfl
      have hinit_val : bitVal (Fin.init x) = bitVal (Fin.init y) := by
        rw [hlast] at h
        omega
      have hinit : Fin.init x = Fin.init y := bitVal_injective hinit_val
      rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hinit, hlast]

private theorem sum_bitVal_eq_range :
    ∀ {n : ℕ} (f : ℕ → ℕ), ∑ φ : BitString n, f (bitVal φ) = ∑ j ∈ Finset.range (2 ^ n), f j
  | 0, f => by
      have hsub : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      rw [hsub, Finset.sum_singleton]
      simp [bitVal]
  | k + 1, f => by
      rw [sum_bitString_succ, pow_succ, mul_two, Finset.sum_range_add]
      congr 1
      · simp only [bitVal, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact sum_bitVal_eq_range f
      · simp only [bitVal, Fin.init_snoc, Fin.snoc_last, ↓reduceIte]
        have h := @sum_bitVal_eq_range k (fun j ↦ f (2 ^ k + j))
        simpa [add_comm] using h

private def walshVal (β : ℕ) : {n : ℕ} → BitTree ℕ n → BitString n → ℤ
  | 0, .leaf b, _ => if natDot8 b β then (-1 : ℤ) else 1
  | _ + 1, .node l r, φ =>
      if φ (Fin.last _) then walshVal β l (Fin.init φ) - walshVal β r (Fin.init φ)
      else walshVal β l (Fin.init φ) + walshVal β r (Fin.init φ)

private theorem abs_walshVal_le (β : ℕ) :
    ∀ {n : ℕ} (t : BitTree ℕ n) (φ : BitString n),
      -(2 : ℤ) ^ n ≤ walshVal β t φ ∧ walshVal β t φ ≤ (2 : ℤ) ^ n
  | 0, .leaf b, _ => by
      simp only [walshVal, pow_zero]
      split_ifs <;> omega
  | k + 1, .node l r, φ => by
      have ihl := abs_walshVal_le β l (Fin.init φ)
      have ihr := abs_walshVal_le β r (Fin.init φ)
      simp only [walshVal, pow_succ]
      split_ifs <;> omega

private theorem dotProduct_snoc_aux {n : ℕ} (y : BitString n) (b : Bool) (φ : BitString (n + 1)) :
    Fin.snoc y b ⬝ᵥ φ = ((y ⬝ᵥ Fin.init φ) ^^ (b && φ (Fin.last n))) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private theorem walshVal_eq_sum (β : ℕ) :
    ∀ {n : ℕ} (t : BitTree ℕ n) (φ : BitString n),
      walshVal β t φ =
        ∑ x : BitString n,
          (if x ⬝ᵥ φ then (-1 : ℤ) else 1) * (if natDot8 (t.get x) β then (-1 : ℤ) else 1)
  | 0, .leaf b, φ => by
      have hsub : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      rw [hsub, Finset.sum_singleton]
      have hdot : (Fin.elim0 ⬝ᵥ φ) = false := by simp [dotProduct, Bool.zero_eq_false]
      have hget : (BitTree.leaf b).get Fin.elim0 = b := rfl
      rw [hdot, hget]
      simp [walshVal]
  | k + 1, .node l r, φ => by
      rw [sum_bitString_succ, walshVal]
      have hgl (y : BitString k) : (BitTree.node l r).get (Fin.snoc y false) = l.get y := by
        let x : BitString (k + 1) := Fin.snoc y false
        change (if x (Fin.last k) then r.get (Fin.init x) else l.get (Fin.init x)) = l.get y
        simp only [x, Fin.snoc_last, Fin.init_snoc, Bool.false_eq_true, ↓reduceIte]
      have hgr (y : BitString k) : (BitTree.node l r).get (Fin.snoc y true) = r.get y := by
        let x : BitString (k + 1) := Fin.snoc y true
        change (if x (Fin.last k) then r.get (Fin.init x) else l.get (Fin.init x)) = r.get y
        simp only [x, Fin.snoc_last, Fin.init_snoc, ↓reduceIte]
      have hl :
          ∑ y : BitString k,
              (if Fin.snoc y false ⬝ᵥ φ then (-1 : ℤ) else 1) *
                (if natDot8 ((BitTree.node l r).get (Fin.snoc y false)) β then (-1 : ℤ) else 1) =
            walshVal β l (Fin.init φ) := by
        rw [walshVal_eq_sum β l (Fin.init φ)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hgl, dotProduct_snoc_aux]
        simp
      rw [hl]
      cases hlast : φ (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr :
            ∑ y : BitString k,
                (if Fin.snoc y true ⬝ᵥ φ then (-1 : ℤ) else 1) *
                  (if natDot8 ((BitTree.node l r).get (Fin.snoc y true)) β then (-1 : ℤ) else 1) =
              walshVal β r (Fin.init φ) := by
          rw [walshVal_eq_sum β r (Fin.init φ)]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hgr, dotProduct_snoc_aux, hlast]
          simp
        rw [hr]
      · simp only [↓reduceIte]
        have hr :
            ∑ y : BitString k,
                (if Fin.snoc y true ⬝ᵥ φ then (-1 : ℤ) else 1) *
                  (if natDot8 ((BitTree.node l r).get (Fin.snoc y true)) β then (-1 : ℤ) else 1) =
              -(walshVal β r (Fin.init φ)) := by
          rw [walshVal_eq_sum β r (Fin.init φ), ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hgr, dotProduct_snoc_aux, hlast]
          simp only [Bool.and_true, Bool.xor_true]
          cases y ⬝ᵥ Fin.init φ <;> cases natDot8 (r.get y) β <;> simp
        rw [hr, sub_eq_add_neg]

private theorem fwhtPack_eq_sum (β : ℕ) :
    ∀ {n : ℕ} (_ : n ≤ 8) (t : BitTree ℕ n),
      fwhtPack β n t =
        ∑ φ : BitString n, (walshVal β t φ + (2 : ℤ) ^ n).toNat * 1024 ^ bitVal φ
  | 0, _, .leaf b => by
      have hsub : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      rw [hsub, Finset.sum_singleton]
      simp only [fwhtPack, walshVal, bitVal, pow_zero, mul_one]
      cases natDot8 b β <;> rfl
  | k + 1, hk, .node l r => by
      have hkl : k ≤ 8 := by omega
      have hk8 : k < 8 := by omega
      have ihl := fwhtPack_eq_sum β hkl l
      have ihr := fwhtPack_eq_sum β hkl r
      set L := fwhtPack β k l
      set R := fwhtPack β k r
      set S := shift1024 k
      set C := cBias1024 k
      have hS_eq : S = 1024 ^ (2 ^ k) := shift1024_eq k hk8
      have hS_pos : 1 ≤ S := by rw [hS_eq]; exact Nat.one_le_pow _ _ (by omega)
      have hC_sum : C = ∑ ψ : BitString k, 2 ^ (k + 1) * 1024 ^ bitVal ψ := by
        rw [show C = 2 ^ (k + 1) * ∑ i ∈ Finset.range (2 ^ k), 1024 ^ i from cBias1024_eq k hk8,
          ← sum_bitVal_eq_range, Finset.mul_sum]
      have hR_le_C : R ≤ C := by
        rw [ihr, hC_sum]
        refine Finset.sum_le_sum fun ψ _ ↦ ?_
        have hb := abs_walshVal_le β r ψ
        have hle : (walshVal β r ψ + (2 : ℤ) ^ k).toNat ≤ 2 ^ (k + 1) := by
          have h2 : ((2 ^ (k + 1) : ℕ) : ℤ) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by
            push_cast; rw [pow_succ]; ring
          omega
        exact Nat.mul_le_mul_right _ hle
      have hsub_ok : R * (S - 1) ≤ L * (S + 1) + C * S := by
        have h1 : R * (S - 1) ≤ R * S := Nat.mul_le_mul_left R (by omega)
        have h2 : R * S ≤ C * S := Nat.mul_le_mul_right S hR_le_C
        omega
      have hlhs_eq : fwhtPack β (k + 1) (.node l r) = L * (S + 1) + C * S - R * (S - 1) := rfl
      rw [hlhs_eq]
      apply Int.ofNat.inj
      change ((L * (S + 1) + C * S - R * (S - 1) : ℕ) : ℤ) =
        ((∑ φ : BitString (k + 1),
          (walshVal β (BitTree.node l r) φ + (2 : ℤ) ^ (k + 1)).toNat * 1024 ^ bitVal φ : ℕ) : ℤ)
      rw [Nat.cast_sub hsub_ok, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub hS_pos, Nat.cast_one]
      have halg :
          (L : ℤ) * ((S : ℤ) + 1) + (C : ℤ) * (S : ℤ) - (R : ℤ) * ((S : ℤ) - 1) =
            ((L : ℤ) + (R : ℤ)) + ((L : ℤ) + (C : ℤ) - (R : ℤ)) * (S : ℤ) := by ring
      rw [halg]
      have hL_Z : (L : ℤ) =
          ∑ ψ : BitString k, (walshVal β l ψ + (2 : ℤ) ^ k) * ((1024 : ℤ) ^ bitVal ψ) := by
        rw [ihl, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hb := abs_walshVal_le β l ψ
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega)]
      have hR_Z : (R : ℤ) =
          ∑ ψ : BitString k, (walshVal β r ψ + (2 : ℤ) ^ k) * ((1024 : ℤ) ^ bitVal ψ) := by
        rw [ihr, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hb := abs_walshVal_le β r ψ
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega)]
      have hC_Z : (C : ℤ) =
          ∑ ψ : BitString k, ((2 : ℤ) ^ (k + 1)) * ((1024 : ℤ) ^ bitVal ψ) := by
        rw [hC_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        push_cast
        rfl
      rw [Nat.cast_sum, sum_bitString_succ]
      congr 1
      · rw [hL_Z, hR_Z, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hbl := abs_walshVal_le β l ψ
        have hbr := abs_walshVal_le β r ψ
        have h2 : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by rw [pow_succ]; ring
        simp only [walshVal, bitVal, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
          add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      · rw [hL_Z, hC_Z, hR_Z, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hbl := abs_walshVal_le β l ψ
        have hbr := abs_walshVal_le β r ψ
        have h2 : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by rw [pow_succ]; ring
        simp only [walshVal, bitVal, Fin.init_snoc, Fin.snoc_last, ↓reduceIte,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Int.toNat_of_nonneg (by omega), hS_eq, Nat.cast_pow, Nat.cast_ofNat, pow_add]
        ring

private theorem sum_range_lt_pow1024 (c : ℕ → ℕ) :
    ∀ (N : ℕ), (∀ i < N, c i < 1024) → ∑ i ∈ Finset.range N, c i * 1024 ^ i < 1024 ^ N
  | 0, _ => by simp
  | N + 1, hc => by
      rw [Finset.sum_range_succ]
      have hih := sum_range_lt_pow1024 c N (fun i hi ↦ hc i (by omega))
      have hN : c N ≤ 1023 := by have := hc N (by omega); omega
      have hpow : 1024 ^ (N + 1) = 1024 ^ N + 1023 * 1024 ^ N := by rw [pow_succ]; omega
      calc ∑ i ∈ Finset.range N, c i * 1024 ^ i + c N * 1024 ^ N
          < 1024 ^ N + c N * 1024 ^ N := by omega
        _ ≤ 1024 ^ N + 1023 * 1024 ^ N := by
            have := Nat.mul_le_mul_right (1024 ^ N) hN; omega
        _ = 1024 ^ (N + 1) := hpow.symm

private theorem div_mod_sum_pow1024 (c : ℕ → ℕ) (N : ℕ) (hc : ∀ i < N, c i < 1024)
    (j : ℕ) (hj : j < N) :
    ((∑ i ∈ Finset.range N, c i * 1024 ^ i) / 1024 ^ j) % 1024 = c j := by
  have hsplit :
      ∑ i ∈ Finset.range N, c i * 1024 ^ i =
        (∑ i ∈ Finset.range j, c i * 1024 ^ i) + c j * 1024 ^ j +
          1024 ^ (j + 1) * ∑ k ∈ Finset.range (N - (j + 1)), c (j + 1 + k) * 1024 ^ k := by
    have h1 : N = (j + 1) + (N - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  have hlow : ∑ i ∈ Finset.range j, c i * 1024 ^ i < 1024 ^ j :=
    sum_range_lt_pow1024 c j (fun i hi ↦ hc i (by omega))
  have hpos : 0 < 1024 ^ j := Nat.pow_pos (by omega)
  set A := ∑ i ∈ Finset.range j, c i * 1024 ^ i
  set B := ∑ k ∈ Finset.range (N - (j + 1)), c (j + 1 + k) * 1024 ^ k
  have hrewrite :
      A + c j * 1024 ^ j + 1024 ^ (j + 1) * B = A + (c j + 1024 * B) * 1024 ^ j := by
    rw [pow_succ]; ring
  rw [hsplit, hrewrite, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j hj)]

private theorem checkInRange1024_sound (lo hi : ℕ) :
    ∀ (k w : ℕ), k ≤ 8 → w < 1024 ^ (2 ^ k) → checkInRange1024 lo hi k w = true →
      ∀ j < 2 ^ k, lo ≤ (w / 1024 ^ j) % 1024 ∧ (w / 1024 ^ j) % 1024 ≤ hi
  | 0, w, _, hlt, hok, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [checkInRange1024, Bool.and_eq_true, Nat.ble_eq] at hok
      have hmod : (w / 1024 ^ 0) % 1024 = w := by
        rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using hlt)]
      rw [hmod]
      exact hok
  | n + 1, 0, _, _, hok, j, _ => by
      simp only [checkInRange1024, Bool.and_eq_true, Nat.ble_eq] at hok
      simpa using hok
  | n + 1, m + 1, hk, hlt, hok, j, hj => by
      have hn8 : n < 8 := by omega
      set base := 1024 ^ (2 ^ n)
      have hshift : shift1024 n = base := shift1024_eq n hn8
      have hbase_pos : 0 < base := Nat.pow_pos (by omega)
      have hsq : base * base = 1024 ^ (2 ^ (n + 1)) := by
        dsimp only [base]
        rw [← pow_add, pow_succ, mul_two]
      have hmod_lt : (m + 1) % base < base := Nat.mod_lt _ hbase_pos
      have hdiv_lt : (m + 1) / base < base := by
        rw [Nat.div_lt_iff_lt_mul hbase_pos, hsq]
        exact hlt
      simp only [checkInRange1024, hshift, Bool.and_eq_true] at hok
      rcases hok with ⟨hlo, hhi⟩
      by_cases hjlt : j < 2 ^ n
      · have hdvd : 1024 ^ (j + 1) ∣ base := by
          dsimp only [base]
          exact Nat.pow_dvd_pow 1024 (by omega)
        rcases hdvd with ⟨q, hq⟩
        have hdecomp : m + 1 = (m + 1) % base + base * ((m + 1) / base) :=
          (Nat.mod_add_div (m + 1) base).symm
        have hdiv_eq : (m + 1) / 1024 ^ j =
            ((m + 1) % base) / 1024 ^ j + 1024 * (q * ((m + 1) / base)) := by
          have hstep : base * ((m + 1) / base) = 1024 ^ j * (1024 * (q * ((m + 1) / base))) := by
            rw [hq, pow_succ]
            ring
          conv_lhs => rw [hdecomp, hstep, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
        rw [hdiv_eq, Nat.add_mul_mod_self_left]
        exact checkInRange1024_sound lo hi n ((m + 1) % base) (by omega) hmod_lt hlo j hjlt
      · set r := j - 2 ^ n
        have hrlt : r < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
          omega
        have hj_eq : j = 2 ^ n + r := by omega
        have hdiv_eq : (m + 1) / 1024 ^ j = ((m + 1) / base) / 1024 ^ r := by
          rw [hj_eq, pow_add, ← Nat.div_div_eq_div_mul]
        rw [hdiv_eq]
        exact checkInRange1024_sound lo hi n ((m + 1) / base) (by omega) hdiv_lt hhi r hrlt

/-- **Soundness of GMP base-1024 packed FWHT**: if `t.walshPackLe β.val B = true` (with `B ≤ 256`),
then `maxAbsWalshNat (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) ≤ B`. -/
theorem maxAbsWalshNat_le_of_walshPackLe (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (β : Byte) (B : ℕ) (hB : B ≤ 256) (hok : t.walshPackLe β.val B = true) :
    maxAbsWalshNat (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) ≤ B := by
  let c : ℕ → ℕ := fun j ↦
    ∑ φ : BitString 8, if bitVal φ = j then (walshVal β.val t φ + 256).toNat else 0
  have hc_at (φ : BitString 8) : c (bitVal φ) = (walshVal β.val t φ + 256).toNat := by
    dsimp only [c]
    rw [Finset.sum_eq_single φ]
    · simp
    · intro ψ _ hne
      have hne' : bitVal ψ ≠ bitVal φ := fun h ↦ hne (bitVal_injective h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ φ) h
  have hc_lt (j : ℕ) (_ : j < 256) : c j < 1024 := by
    by_cases hex : ∃ φ : BitString 8, bitVal φ = j
    · obtain ⟨φ, rfl⟩ := hex
      rw [hc_at φ]
      have hb := abs_walshVal_le β.val t φ
      omega
    · push Not at hex
      have h0 : c j = 0 := Finset.sum_eq_zero fun φ _ ↦ by simp [hex φ]
      omega
  have hpack_sum : fwhtPack β.val 8 t = ∑ j ∈ Finset.range 256, c j * 1024 ^ j := by
    rw [fwhtPack_eq_sum β.val le_rfl t]
    have hrhs :
        ∑ j ∈ Finset.range 256, c j * 1024 ^ j =
          ∑ φ : BitString 8,
            ∑ j ∈ Finset.range 256,
              (if bitVal φ = j then (walshVal β.val t φ + 256).toNat else 0) * 1024 ^ j := by
      dsimp only [c]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_eq_single (bitVal φ)]
    · simp
    · intro j _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (bitVal_lt φ)) hnot
  have hlt : fwhtPack β.val 8 t < 1024 ^ (2 ^ 8) := by
    rw [hpack_sum]
    exact sum_range_lt_pow1024 c 256 hc_lt
  have hbounds := checkInRange1024_sound (256 - B) (256 + B) 8 (fwhtPack β.val 8 t) le_rfl hlt hok
  apply (maxAbsWalshNat_le_iff _ B).mpr
  intro φ
  have hdig : (fwhtPack β.val 8 t / 1024 ^ bitVal φ) % 1024 = (walshVal β.val t φ + 256).toNat := by
    rw [hpack_sum, div_mod_sum_pow1024 c 256 hc_lt (bitVal φ) (bitVal_lt φ), hc_at φ]
  have ⟨hlo, hhi⟩ := hbounds (bitVal φ) (bitVal_lt φ)
  rw [hdig] at hlo hhi
  have hwalsh_eq :
      walshVal β.val t φ =
        walshInt (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) φ := by
    rw [walshVal_eq_sum, walshInt_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcomp :
        componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β) x =
          natDot8 (t.get x) β.val := by
      rw [componentFunc_apply, sboxOfNatTree_apply ht, ← natToBitString8_eq_equivFin_symm,
        natDot8_eq_dotProduct]
    rw [hcomp]
    cases x ⬝ᵥ φ <;> cases natDot8 (t.get x) β.val <;> decide
  have hb := abs_walshVal_le β.val t φ
  rw [← hwalsh_eq]
  omega


end BitTree

end Papers.arxiv_2206_09424
