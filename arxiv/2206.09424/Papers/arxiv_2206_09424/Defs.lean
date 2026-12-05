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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Core S-Box Carriers and Bit-String Helpers (`arXiv:2206.09424`)

This module defines the shared substitution-box carriers and bit-vector primitives used throughout
our Lean 4 formalization of Khan et al., *Construction and Optimization of TRNG Based Substitution
Boxes for Block Encryption Algorithms* (`arXiv:2206.09424`, DOI: `10.32604/cmc.2022.027655`),
built on `Cslib.BitString`, `Cslib.BooleanFunction`, and `Cslib.Crypto.Byte`.

## Main definitions

* `Papers.arxiv_2206_09424.SBox`: an `(n, m)`-bit substitution box `BitString n → BitString m`
  (Section 1, `paper.md:19`).
* `Papers.arxiv_2206_09424.BijectiveSBox`: a bijective `n`-bit S-box `Equiv.Perm (BitString n)`.
* `Papers.arxiv_2206_09424.sboxOfByteFun`, `Papers.arxiv_2206_09424.bijectiveSBoxOfBytePerm`:
  conversion between byte lookup tables (`Byte → Byte`) and `8`-bit S-boxes.
* `Papers.arxiv_2206_09424.coordFunc`, `Papers.arxiv_2206_09424.componentFunc`: coordinate and
  linear component Boolean functions of an S-box.
* `Papers.arxiv_2206_09424.maskSupport`: support finset of a bit-string mask.
* `Papers.arxiv_2206_09424.unitVec`: `r`-th standard unit basis vector `e_r ∈ 𝔽₂ⁿ`
  (Section 4.2, Eq. (4), `paper.md:246`).
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto Finset

/-- An `(n, m)`-substitution box `F : 𝔽₂ⁿ → 𝔽₂ᵐ` (Section 1, `paper.md:19`), represented on the
canonical `Cslib.BitString` carrier. -/
abbrev SBox (n m : ℕ) : Type := BitString n → BitString m

/-- A bijective `n`-bit substitution box `Equiv.Perm (BitString n)`. -/
abbrev BijectiveSBox (n : ℕ) : Type := Equiv.Perm (BitString n)

/-- Convert a byte-level lookup table `Byte → Byte` to an `8`-bit S-box via `BitString.equivFin 8`
(least-significant-bit-first encoding matching bit positions `0, …, 7`). -/
def sboxOfByteFun (f : Byte → Byte) : SBox 8 8 :=
  fun x ↦ (BitString.equivFin 8).symm (f (BitString.equivFin 8 x))

/-- Evaluation equation for `sboxOfByteFun`. -/
theorem sboxOfByteFun_apply (f : Byte → Byte) (x : BitString 8) :
    sboxOfByteFun f x = (BitString.equivFin 8).symm (f (BitString.equivFin 8 x)) := by
  rfl

/-- Applying `BitString.equivFin 8` to `sboxOfByteFun f x` recovers `f (BitString.equivFin 8 x)`. -/
@[simp] theorem equivFin_sboxOfByteFun (f : Byte → Byte) (x : BitString 8) :
    BitString.equivFin 8 (sboxOfByteFun f x) = f (BitString.equivFin 8 x) := by
  simp [sboxOfByteFun]

/-- Convert a byte-level permutation `Equiv.Perm Byte` to a bijective `8`-bit S-box. -/
def bijectiveSBoxOfBytePerm (e : Equiv.Perm Byte) : BijectiveSBox 8 :=
  (BitString.equivFin 8).trans (e.trans (BitString.equivFin 8).symm)

/-- Underlying S-box map of `bijectiveSBoxOfBytePerm e`. -/
theorem bijectiveSBoxOfBytePerm_apply (e : Equiv.Perm Byte) (x : BitString 8) :
    bijectiveSBoxOfBytePerm e x = sboxOfByteFun e x := by
  rfl

/-- The inverse of `bijectiveSBoxOfBytePerm e` corresponds to `e.symm`. -/
@[simp] theorem bijectiveSBoxOfBytePerm_symm (e : Equiv.Perm Byte) :
    (bijectiveSBoxOfBytePerm e).symm = bijectiveSBoxOfBytePerm e.symm := by
  ext x
  simp [bijectiveSBoxOfBytePerm]

/-- A byte function `f` induces a bijective `8`-bit S-box iff `f` is bijective on `Byte`. -/
theorem bijective_sboxOfByteFun_iff (f : Byte → Byte) :
    Function.Bijective (sboxOfByteFun f) ↔ Function.Bijective f := by
  constructor
  · intro hf
    have hcomp : f = (BitString.equivFin 8) ∘ (sboxOfByteFun f) ∘ (BitString.equivFin 8).symm := by
      funext b
      simp [sboxOfByteFun]
    rw [hcomp]
    exact (BitString.equivFin 8).bijective.comp (hf.comp (BitString.equivFin 8).symm.bijective)
  · intro hf
    exact (BitString.equivFin 8).symm.bijective.comp (hf.comp (BitString.equivFin 8).bijective)

/-- The `w`-th coordinate Boolean function `g_w(x) = S(x)_w` of an `(n, m)`-S-box. -/
def coordFunc {n m : ℕ} (S : SBox n m) (w : Fin m) : BooleanFunction n :=
  fun x ↦ S x w

/-- Pointwise evaluation of a coordinate Boolean function. -/
theorem coordFunc_apply {n m : ℕ} (S : SBox n m) (w : Fin m) (x : BitString n) :
    coordFunc S w x = S x w := by
  rfl

/-- The linear component Boolean function `g_β(x) = S(x) · β` associated to output mask `β`. -/
def componentFunc {n m : ℕ} (S : SBox n m) (β : BitString m) : BooleanFunction n :=
  fun x ↦ S x ⬝ᵥ β

/-- Pointwise evaluation of a linear component Boolean function. -/
theorem componentFunc_apply {n m : ℕ} (S : SBox n m) (β : BitString m) (x : BitString n) :
    componentFunc S β x = S x ⬝ᵥ β := by
  rfl

/-- Support of a bit string: the finite set of indices where the bit is `true`. -/
def maskSupport {n : ℕ} (φ : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ φ i = true

/-- Membership in `maskSupport φ`. -/
theorem mem_maskSupport {n : ℕ} (φ : BitString n) (i : Fin n) :
    i ∈ maskSupport φ ↔ φ i = true := by
  simp [maskSupport]

/-- The support of `φ` is empty iff `φ = 0`. -/
theorem maskSupport_eq_empty_iff {n : ℕ} (φ : BitString n) :
    maskSupport φ = ∅ ↔ φ = 0 := by
  constructor
  · intro h
    funext i
    have hi : i ∉ maskSupport φ := by simp [h]
    simpa [mem_maskSupport, Bool.zero_eq_false] using hi
  · intro h
    subst h
    ext i
    simp [maskSupport, Bool.zero_eq_false]

/-- The map `φ ↦ maskSupport φ` is a bijection `BitString n ≃ Finset (Fin n)`. -/
theorem maskSupport_bijective (n : ℕ) : Function.Bijective (maskSupport (n := n)) := by
  refine ⟨fun φ₁ φ₂ h ↦ funext fun i ↦ ?_, fun s ↦ ⟨fun i ↦ decide (i ∈ s), ?_⟩⟩
  · have hi := Finset.ext_iff.mp h i
    simp only [mem_maskSupport] at hi
    cases h1 : φ₁ i <;> cases h2 : φ₂ i <;> simp_all
  · ext i
    simp [mem_maskSupport]

/-- Equivalence between `n`-bit masks and subsets of `Fin n`. -/
def maskSupportEquiv (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := maskSupport
  invFun s i := decide (i ∈ s)
  left_inv φ := by
    funext i
    simp [mem_maskSupport]
  right_inv s := by
    ext i
    simp [mem_maskSupport]

/-- Applying `maskSupportEquiv n` returns `maskSupport`. -/
theorem maskSupportEquiv_apply {n : ℕ} (φ : BitString n) :
    maskSupportEquiv n φ = maskSupport φ := by
  rfl

/-- Applying `(maskSupportEquiv n).symm` evaluates membership as a `Bool`. -/
theorem maskSupportEquiv_symm_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (maskSupportEquiv n).symm s i = decide (i ∈ s) := by
  rfl

/-- Dot product `x ⬝ᵥ φ` equals `parityOn (maskSupport φ) x`. -/
theorem dotProduct_eq_parityOn_maskSupport {n : ℕ} (x φ : BitString n) :
    x ⬝ᵥ φ = parityOn (maskSupport φ) x := by
  simpa [maskSupport] using BitString.dotProduct_eq_parityOn x φ

/-- The `r`-th standard unit basis vector `e_r ∈ 𝔽₂ⁿ` with `1` in coordinate `r` and `0` elsewhere
(Section 4.2, Eq. (4), `paper.md:246`). -/
def unitVec {n : ℕ} (r : Fin n) : BitString n :=
  Pi.single r true

/-- Coordinate evaluation of `unitVec r`. -/
theorem unitVec_apply {n : ℕ} (r w : Fin n) :
    unitVec r w = if w = r then true else false := by
  by_cases h : w = r
  · subst h
    simp [unitVec]
  · simp [unitVec, h, Bool.zero_eq_false]

/-- Adding `unitVec r` in `𝔽₂ⁿ` flips coordinate `r`. -/
theorem add_unitVec_eq_update {n : ℕ} (x : BitString n) (r : Fin n) :
    x + unitVec r = Function.update x r (!x r) := by
  funext w
  by_cases h : w = r
  · subst h
    simp [Pi.add_apply, unitVec_apply, Bool.add_eq_xor]
  · simp [Pi.add_apply, unitVec_apply, h, Bool.add_eq_xor]

/-- Adding `unitVec r` equals `Cslib.BitString.flipOn {r}`. -/
theorem add_unitVec_eq_flipOn {n : ℕ} (x : BitString n) (r : Fin n) :
    x + unitVec r = BitString.flipOn {r} x := by
  rw [add_unitVec_eq_update, BitString.flipOn_singleton]

/-- The linear component along `unitVec w` is the `w`-th coordinate Boolean function. -/
theorem componentFunc_unitVec {n m : ℕ} (S : SBox n m) (w : Fin m) :
    componentFunc S (unitVec w) = coordFunc S w := by
  funext x
  rw [componentFunc_apply, coordFunc_apply, unitVec, dotProduct_single]
  cases S x w <;> rfl

/-- The unit vector `unitVec r` is nonzero. -/
theorem unitVec_ne_zero {n : ℕ} (r : Fin n) : unitVec r ≠ 0 := by
  intro h
  have hr := congrFun h r
  simp [unitVec_apply, Bool.zero_eq_false] at hr

end Papers.arxiv_2206_09424
