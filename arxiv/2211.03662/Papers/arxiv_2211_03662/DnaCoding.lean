module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawad Ahmed, Muneeb Ur Rehman, Jawad Ahmad,
   Muhammad Shahbaz Khan, Wadii Boulila, Gautam Srivastava, Jerry Chun-Wei Lin, William J.
   Buchanan, "A DNA Based Colour Image Encryption Scheme Using A Convolutional Autoencoder",
   arXiv:2211.03662, https://arxiv.org/abs/2211.03662, DOI: https://doi.org/10.1145/3570165.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# DNA Nucleotide Coding Rules and Byte-Level DNA Operations

Formalization of Section 3.2 (*DNA Coding*, `main.tex:391-411`, Table 1) and the DNA-domain
encoding, XOR, and decoding primitives used in Section 4.2 (`main.tex:730-739`) of
arXiv:2211.03662.

## Main definitions

- `Papers.arxiv_2211_03662.DnaBase`: the four DNA nucleotide bases `A`, `C`, `G`, `T` with
  Watson-Crick complementation (`DnaBase.complement`).
- `Papers.arxiv_2211_03662.IsComplementaryCoding`: predicate characterizing bijections
  `BitVec 2 ≃ DnaBase` that intertwine bitwise complementation (`00 ↔ 11`, `01 ↔ 10`) with
  Watson-Crick complementation (`A ↔ T`, `C ↔ G`).
- `Papers.arxiv_2211_03662.DnaRule`: the eight complementary coding rules `R1`–`R8` of
  Table 1 (`main.tex:395-411`).
- `Papers.arxiv_2211_03662.encodePixel` / `decodePixel`: byte-level DNA encoding and decoding
  between 8-bit grayscale pixels (`BitVec 8`) and quadruples of DNA bases (`Fin 4 → DnaBase`).
- `Papers.arxiv_2211_03662.dnaXor`: rule-induced DNA XOR operation on `DnaBase`.

## Main results

- `Papers.arxiv_2211_03662.card_bijections_bitVec2_dnaBase`: there are exactly `24`
  bijections `BitVec 2 ≃ DnaBase` (`main.tex:392`).
- `Papers.arxiv_2211_03662.complementaryCoding_iff_exists_dnaRule` and
  `Papers.arxiv_2211_03662.card_complementaryCodings`: exactly `8` of the `24` coding rules
  satisfy the complementary criterion, and they are precisely `R1`–`R8` of Table 1
  (`main.tex:392-411`).
- `Papers.arxiv_2211_03662.encodePixel_200_R2`: pixel `200` (`11001000₂`) encodes to `TACA`
  under rule `R2` (`main.tex:392`).
- `Papers.arxiv_2211_03662.dnaPixelDiffuseEquiv`: for any fixed encoding, mask-encoding,
  XOR, and decoding rules, the DNA diffusion stage (Steps 8–12, `main.tex:730-739`) is a
  bijection on `BitVec 8`.
-/

public section

namespace Papers.arxiv_2211_03662

/-- The four DNA nucleotide bases: Adenine (`A`), Cytosine (`C`), Guanine (`G`), and Thymine
(`T`) (`main.tex:392`). -/
inductive DnaBase : Type
  | A
  | C
  | G
  | T
  deriving DecidableEq, Repr

namespace DnaBase

/-- Equivalence identifying `DnaBase` with `Fin 4`. -/
def equivFin : DnaBase ≃ Fin 4 where
  toFun
    | .A => 0
    | .C => 1
    | .G => 2
    | .T => 3
  invFun
    | ⟨0, _⟩ => .A
    | ⟨1, _⟩ => .C
    | ⟨2, _⟩ => .G
    | ⟨3, _⟩ => .T
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype DnaBase :=
  Fintype.ofEquiv (Fin 4) equivFin.symm

instance instNonempty : Nonempty DnaBase := ⟨.A⟩

/-- Cardinality of the four-base DNA alphabet. -/
@[simp]
theorem card_eq_four : Fintype.card DnaBase = 4 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

/-- Watson-Crick base complementation: `A ↔ T` and `C ↔ G` (`main.tex:392`). -/
def complement : DnaBase → DnaBase
  | .A => .T
  | .C => .G
  | .G => .C
  | .T => .A

/-- Complementation sends `A` to `T`. -/
@[simp] theorem complement_A : complement .A = .T := by rfl

/-- Complementation sends `C` to `G`. -/
@[simp] theorem complement_C : complement .C = .G := by rfl

/-- Complementation sends `G` to `C`. -/
@[simp] theorem complement_G : complement .G = .C := by rfl

/-- Complementation sends `T` to `A`. -/
@[simp] theorem complement_T : complement .T = .A := by rfl

/-- Watson-Crick complementation is an involution. -/
@[simp]
theorem complement_complement (b : DnaBase) : b.complement.complement = b := by
  cases b <;> rfl

/-- Watson-Crick complementation is involutive. -/
theorem complement_involutive : Function.Involutive complement :=
  complement_complement

/-- No DNA base is its own Watson-Crick complement. -/
theorem complement_ne_self (b : DnaBase) : b.complement ≠ b := by
  cases b <;> decide

/-- Watson-Crick complementation as a permutation of `DnaBase`. -/
def complementEquiv : Equiv.Perm DnaBase :=
  complement_involutive.toPerm complement

@[simp]
theorem complementEquiv_apply (b : DnaBase) : complementEquiv b = b.complement := by rfl

@[simp]
theorem complementEquiv_symm : complementEquiv.symm = complementEquiv := by rfl

end DnaBase

/-- Equivalence identifying `BitVec n` with `Fin (2 ^ n)`. -/
def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

/-- Predicate characterizing bijections `BitVec 2 ≃ DnaBase` that preserve the complementary
pairs `(00, 11)`, `(01, 10)` and `(A, T)`, `(C, G)` (`main.tex:392`). -/
@[expose]
def IsComplementaryCoding (e : BitVec 2 ≃ DnaBase) : Prop :=
  ∀ b : BitVec 2, e (~~~b) = (e b).complement

instance instDecidablePredIsComplementaryCoding :
    DecidablePred IsComplementaryCoding := fun e => by
  unfold IsComplementaryCoding
  infer_instance

/-- Bitwise complementation on 2-bit codes has no fixed points (`00 ↔ 11`, `01 ↔ 10`). -/
theorem bitVec2_not_ne_self (b : BitVec 2) : ~~~b ≠ b := by
  revert b
  decide

/-- There are exactly `24` bijective coding rules between `BitVec 2` and `DnaBase`
(`main.tex:392`). -/
theorem card_bijections_bitVec2_dnaBase :
    Fintype.card (BitVec 2 ≃ DnaBase) = 24 := by
  have hcard : Fintype.card (BitVec 2) = 4 := by
    rw [Fintype.card_congr (bitVecEquivFin 2), Fintype.card_fin]
    rfl
  have e : BitVec 2 ≃ DnaBase := (bitVecEquivFin 2).trans DnaBase.equivFin.symm
  rw [Fintype.card_equiv e, hcard]
  rfl

/-- The eight complementary DNA coding rules `R1`–`R8` tabulated in Table 1
(`main.tex:395-411`). -/
inductive DnaRule : Type
  | R1
  | R2
  | R3
  | R4
  | R5
  | R6
  | R7
  | R8
  deriving DecidableEq, Repr

namespace DnaRule

/-- Equivalence identifying `DnaRule` with `Fin 8`. -/
def equivFin : DnaRule ≃ Fin 8 where
  toFun
    | .R1 => 0
    | .R2 => 1
    | .R3 => 2
    | .R4 => 3
    | .R5 => 4
    | .R6 => 5
    | .R7 => 6
    | .R8 => 7
  invFun
    | ⟨0, _⟩ => .R1
    | ⟨1, _⟩ => .R2
    | ⟨2, _⟩ => .R3
    | ⟨3, _⟩ => .R4
    | ⟨4, _⟩ => .R5
    | ⟨5, _⟩ => .R6
    | ⟨6, _⟩ => .R7
    | ⟨7, _⟩ => .R8
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype DnaRule :=
  Fintype.ofEquiv (Fin 8) equivFin.symm

instance instNonempty : Nonempty DnaRule := ⟨.R1⟩

/-- Cardinality of the eight Table 1 DNA coding rules. -/
@[simp]
theorem card_eq_eight : Fintype.card DnaRule = 8 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

/-- Encode a 2-bit code as a DNA nucleotide base according to Table 1 (`main.tex:403-408`). -/
def encode : DnaRule → BitVec 2 → DnaBase
  | .R1, b => match b.toNat with | 0 => .A | 1 => .C | 2 => .G | _ => .T
  | .R2, b => match b.toNat with | 0 => .A | 1 => .G | 2 => .C | _ => .T
  | .R3, b => match b.toNat with | 0 => .C | 1 => .A | 2 => .T | _ => .G
  | .R4, b => match b.toNat with | 0 => .C | 1 => .T | 2 => .A | _ => .G
  | .R5, b => match b.toNat with | 0 => .G | 1 => .A | 2 => .T | _ => .C
  | .R6, b => match b.toNat with | 0 => .G | 1 => .T | 2 => .A | _ => .C
  | .R7, b => match b.toNat with | 0 => .T | 1 => .C | 2 => .G | _ => .A
  | .R8, b => match b.toNat with | 0 => .T | 1 => .G | 2 => .C | _ => .A

/-- Decode a DNA nucleotide base back to a 2-bit code according to Table 1
(`main.tex:403-408`). -/
def decode : DnaRule → DnaBase → BitVec 2
  | .R1, x => match x with | .A => 0#2 | .C => 1#2 | .G => 2#2 | .T => 3#2
  | .R2, x => match x with | .A => 0#2 | .G => 1#2 | .C => 2#2 | .T => 3#2
  | .R3, x => match x with | .C => 0#2 | .A => 1#2 | .T => 2#2 | .G => 3#2
  | .R4, x => match x with | .C => 0#2 | .T => 1#2 | .A => 2#2 | .G => 3#2
  | .R5, x => match x with | .G => 0#2 | .A => 1#2 | .T => 2#2 | .C => 3#2
  | .R6, x => match x with | .G => 0#2 | .T => 1#2 | .A => 2#2 | .C => 3#2
  | .R7, x => match x with | .T => 0#2 | .C => 1#2 | .G => 2#2 | .A => 3#2
  | .R8, x => match x with | .T => 0#2 | .G => 1#2 | .C => 2#2 | .A => 3#2

/-- Decoding reverses encoding for every Table 1 rule. -/
@[simp]
theorem decode_encode (r : DnaRule) (b : BitVec 2) : r.decode (r.encode b) = b := by
  revert r b
  decide

/-- Encoding reverses decoding for every Table 1 rule. -/
@[simp]
theorem encode_decode (r : DnaRule) (x : DnaBase) : r.encode (r.decode x) = x := by
  revert r x
  decide

/-- Each Table 1 DNA rule as an explicit bijection `BitVec 2 ≃ DnaBase`. -/
def equiv (r : DnaRule) : BitVec 2 ≃ DnaBase where
  toFun := r.encode
  invFun := r.decode
  left_inv := r.decode_encode
  right_inv := r.encode_decode

@[simp]
theorem equiv_apply (r : DnaRule) (b : BitVec 2) : r.equiv b = r.encode b := by rfl

@[simp]
theorem equiv_symm_apply (r : DnaRule) (x : DnaBase) : r.equiv.symm x = r.decode x := by rfl

/-- Every rule `R1`–`R8` in Table 1 satisfies the complementary coding criterion. -/
theorem isComplementary (r : DnaRule) : IsComplementaryCoding r.equiv := by
  intro b
  revert r b
  decide

/-- All eight Table 1 rules induce pairwise distinct bijections `BitVec 2 ≃ DnaBase`. -/
theorem equiv_injective : Function.Injective equiv := by
  intro r₁ r₂ h
  have h0 : r₁.encode 0#2 = r₂.encode 0#2 := DFunLike.congr_fun h 0#2
  have h1 : r₁.encode 1#2 = r₂.encode 1#2 := DFunLike.congr_fun h 1#2
  cases r₁ <;> cases r₂ <;> simp only [encode] at h0 h1 <;> first | rfl | contradiction

/-- Complementation equivariance of decoding for every Table 1 rule. -/
@[simp]
theorem decode_complement (r : DnaRule) (x : DnaBase) :
    r.decode x.complement = ~~~(r.decode x) := by
  revert r x
  decide

/-- Complementation equivariance of encoding for every Table 1 rule. -/
@[simp]
theorem encode_not (r : DnaRule) (b : BitVec 2) :
    r.encode (~~~b) = (r.encode b).complement :=
  r.isComplementary b

end DnaRule

/-- Lookup the unique Table 1 rule determined by the images of `00` and `01`. -/
private def ruleOfPair : DnaBase → DnaBase → Option DnaRule
  | .A, .C => some .R1
  | .A, .G => some .R2
  | .C, .A => some .R3
  | .C, .T => some .R4
  | .G, .A => some .R5
  | .G, .T => some .R6
  | .T, .C => some .R7
  | .T, .G => some .R8
  | _, _ => none

/-- Classification of complementary DNA coding rules (`main.tex:392`, Table 1): a bijection
`BitVec 2 ≃ DnaBase` satisfies the complementary criterion if and only if it is one of the
eight rules `R1`–`R8` in Table 1. -/
theorem complementaryCoding_iff_exists_dnaRule (e : BitVec 2 ≃ DnaBase) :
    IsComplementaryCoding e ↔ ∃ r : DnaRule, e = r.equiv := by
  constructor
  · intro hcomp
    have h01 : e 1#2 ≠ e 0#2 := e.injective.ne (by decide)
    have h03 : e 3#2 = (e 0#2).complement := hcomp 0#2
    have h12 : e 2#2 = (e 1#2).complement := hcomp 1#2
    have h1_ne_comp0 : e 1#2 ≠ (e 0#2).complement := by
      rw [← h03]
      exact e.injective.ne (by decide)
    have hpair : ∃ r : DnaRule, r.encode 0#2 = e 0#2 ∧ r.encode 1#2 = e 1#2 := by
      cases h0 : e 0#2 <;> cases h1 : e 1#2 <;>
        simp only [h0, h1, DnaBase.complement] at h01 h1_ne_comp0
      · exact absurd rfl h01
      · exact ⟨.R1, rfl, rfl⟩
      · exact ⟨.R2, rfl, rfl⟩
      · exact absurd rfl h1_ne_comp0
      · exact ⟨.R3, rfl, rfl⟩
      · exact absurd rfl h01
      · exact absurd rfl h1_ne_comp0
      · exact ⟨.R4, rfl, rfl⟩
      · exact ⟨.R5, rfl, rfl⟩
      · exact absurd rfl h1_ne_comp0
      · exact absurd rfl h01
      · exact ⟨.R6, rfl, rfl⟩
      · exact absurd rfl h1_ne_comp0
      · exact ⟨.R7, rfl, rfl⟩
      · exact ⟨.R8, rfl, rfl⟩
      · exact absurd rfl h01
    rcases hpair with ⟨r, hr0, hr1⟩
    refine ⟨r, ?_⟩
    ext b
    have hb : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by revert b; decide
    rcases hb with rfl | rfl | rfl | rfl
    · exact hr0.symm
    · exact hr1.symm
    · rw [h12, ← hr1]
      exact (r.isComplementary 1#2).symm
    · rw [h03, ← hr0]
      exact (r.isComplementary 0#2).symm
  · rintro ⟨r, rfl⟩
    exact r.isComplementary

/-- Explicit equivalence between `DnaRule` and the subtype of complementary bijections
`BitVec 2 ≃ DnaBase`. -/
def dnaRuleEquivComplementary :
    DnaRule ≃ { e : BitVec 2 ≃ DnaBase // IsComplementaryCoding e } where
  toFun r := ⟨r.equiv, r.isComplementary⟩
  invFun s :=
    match ruleOfPair (s.1 0#2) (s.1 1#2) with
    | some r => r
    | none => .R1
  left_inv r := by cases r <;> rfl
  right_inv s := by
    rcases s with ⟨e, he⟩
    obtain ⟨r, rfl⟩ := (complementaryCoding_iff_exists_dnaRule e).mp he
    cases r <;> rfl

/-- Exactly `8` out of the `24` coding rules satisfy the complementary criterion
(`main.tex:392`). -/
theorem card_complementaryCodings :
    Fintype.card { e : BitVec 2 ≃ DnaBase // IsComplementaryCoding e } = 8 := by
  rw [← Fintype.card_congr dnaRuleEquivComplementary, DnaRule.card_eq_eight]

/-- The group of complement-preserving permutations of `DnaBase` (the dihedral group $D_4$ of
the two complementary pairs `{A, T}` and `{C, G}`) has order `8`. -/
theorem card_complementPreserving_perms :
    Fintype.card { σ : Equiv.Perm DnaBase // ∀ b, σ b.complement = (σ b).complement } = 8 := by
  let e : { σ : Equiv.Perm DnaBase // ∀ b, σ b.complement = (σ b).complement } ≃
      { f : BitVec 2 ≃ DnaBase // IsComplementaryCoding f } :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨DnaRule.R1.equiv.trans σ, fun b => by
          change σ (DnaRule.R1.encode (~~~b)) = (σ (DnaRule.R1.encode b)).complement
          rw [DnaRule.encode_not, hσ]⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨DnaRule.R1.equiv.symm.trans f, fun x => by
          change f (DnaRule.R1.decode x.complement) = (f (DnaRule.R1.decode x)).complement
          rw [DnaRule.decode_complement, hf]⟩
      left_inv := fun ⟨σ, _⟩ => by ext x; simp
      right_inv := fun ⟨f, _⟩ => by ext b; simp }
  rw [Fintype.card_congr e, card_complementaryCodings]

/-- Split an 8-bit grayscale pixel (`0..255`) into four 2-bit groups in MSB-first order
(`main.tex:392`). -/
def pixelToTwoBitsFun (p : BitVec 8) : Fin 4 → BitVec 2
  | ⟨0, _⟩ => p.extractLsb' 6 2
  | ⟨1, _⟩ => p.extractLsb' 4 2
  | ⟨2, _⟩ => p.extractLsb' 2 2
  | ⟨3, _⟩ => p.extractLsb' 0 2

/-- Reassemble four MSB-first 2-bit groups into an 8-bit grayscale pixel (`main.tex:392`). -/
def twoBitsToPixelFun (g : Fin 4 → BitVec 2) : BitVec 8 :=
  BitVec.ofNat 8 (64 * (g 0).toNat + 16 * (g 1).toNat + 4 * (g 2).toNat + (g 3).toNat)

/-- Reassembling the four 2-bit groups of a pixel recovers the pixel. -/
@[simp]
theorem twoBitsToPixelFun_pixelToTwoBitsFun (p : BitVec 8) :
    twoBitsToPixelFun (pixelToTwoBitsFun p) = p := by
  apply BitVec.eq_of_toNat_eq
  have hp : p.toNat < 256 := p.isLt
  simp only [twoBitsToPixelFun, pixelToTwoBitsFun, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Splitting a reassembled 4-tuple of 2-bit groups recovers the original 4-tuple. -/
@[simp]
theorem pixelToTwoBitsFun_twoBitsToPixelFun (g : Fin 4 → BitVec 2) :
    pixelToTwoBitsFun (twoBitsToPixelFun g) = g := by
  have h0 : (g 0).toNat < 4 := (g 0).isLt
  have h1 : (g 1).toNat < 4 := (g 1).isLt
  have h2 : (g 2).toNat < 4 := (g 2).isLt
  have h3 : (g 3).toNat < 4 := (g 3).isLt
  funext j
  rcases j with ⟨j, hj⟩
  interval_cases j <;>
    (apply BitVec.eq_of_toNat_eq;
      simp only [pixelToTwoBitsFun, twoBitsToPixelFun, BitVec.extractLsb'_toNat,
        BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow])
  · change _ = (g 0).toNat; omega
  · change _ = (g 1).toNat; omega
  · change _ = (g 2).toNat; omega
  · change _ = (g 3).toNat; omega

/-- Explicit equivalence between 8-bit grayscale pixels (`BitVec 8`) and quadruples of 2-bit
groups (`Fin 4 → BitVec 2`) (`main.tex:392`). -/
def pixelToTwoBits : BitVec 8 ≃ (Fin 4 → BitVec 2) where
  toFun := pixelToTwoBitsFun
  invFun := twoBitsToPixelFun
  left_inv := twoBitsToPixelFun_pixelToTwoBitsFun
  right_inv := pixelToTwoBitsFun_twoBitsToPixelFun

@[simp]
theorem pixelToTwoBits_apply (p : BitVec 8) : pixelToTwoBits p = pixelToTwoBitsFun p := by rfl

@[simp]
theorem pixelToTwoBits_symm_apply (g : Fin 4 → BitVec 2) :
    pixelToTwoBits.symm g = twoBitsToPixelFun g := by rfl

/-- Splitting a byte into four 2-bit groups commutes with bitwise complement. -/
@[simp]
theorem pixelToTwoBits_not (p : BitVec 8) (j : Fin 4) :
    pixelToTwoBits (~~~p) j = ~~~(pixelToTwoBits p j) := by
  fin_cases j <;> (ext i hi; interval_cases i <;> simp [pixelToTwoBits, pixelToTwoBitsFun])

/-- Splitting a byte into four 2-bit groups commutes with bitwise XOR. -/
@[simp]
theorem pixelToTwoBits_xor (p q : BitVec 8) (j : Fin 4) :
    pixelToTwoBits (p ^^^ q) j = pixelToTwoBits p j ^^^ pixelToTwoBits q j := by
  fin_cases j <;> (ext i hi; interval_cases i <;> simp [pixelToTwoBits, pixelToTwoBitsFun])

/-- Encode an 8-bit pixel as a 4-base DNA sequence under a Table 1 rule (`main.tex:392`). -/
def encodePixelEquiv (r : DnaRule) : BitVec 8 ≃ (Fin 4 → DnaBase) :=
  pixelToTwoBits.trans (Equiv.piCongrRight fun _ => r.equiv)

/-- Encode an 8-bit pixel under rule `r`. -/
def encodePixel (r : DnaRule) (p : BitVec 8) : Fin 4 → DnaBase :=
  encodePixelEquiv r p

/-- Decode a 4-base DNA sequence back to an 8-bit pixel under rule `r`. -/
def decodePixel (r : DnaRule) (s : Fin 4 → DnaBase) : BitVec 8 :=
  (encodePixelEquiv r).symm s

/-- DNA decoding reverses DNA encoding on every 8-bit pixel (`main.tex:392`). -/
@[simp]
theorem decodePixel_encodePixel (r : DnaRule) (p : BitVec 8) :
    decodePixel r (encodePixel r p) = p :=
  (encodePixelEquiv r).symm_apply_apply p

/-- DNA encoding reverses DNA decoding on every 4-base DNA sequence (`main.tex:392`). -/
@[simp]
theorem encodePixel_decodePixel (r : DnaRule) (s : Fin 4 → DnaBase) :
    encodePixel r (decodePixel r s) = s :=
  (encodePixelEquiv r).apply_symm_apply s

/-- Encoding a bitwise-complemented pixel yields the basewise Watson-Crick complement. -/
theorem encodePixel_not (r : DnaRule) (p : BitVec 8) (j : Fin 4) :
    encodePixel r (~~~p) j = (encodePixel r p j).complement := by
  change r.encode (pixelToTwoBits (~~~p) j) = (r.encode (pixelToTwoBits p j)).complement
  rw [pixelToTwoBits_not, DnaRule.encode_not]

/-- Worked example from Section 3.2 (`main.tex:392`): pixel value `200` (binary `11001000`)
encodes under rule `R2` to the DNA sequence `TACA`, and decodes back to `200`. -/
theorem encodePixel_200_R2 :
    encodePixel .R2 (BitVec.ofNat 8 200) = ![DnaBase.T, DnaBase.A, DnaBase.C, DnaBase.A] := by
  funext j
  fin_cases j <;> rfl

/-- Decoding `TACA` under rule `R2` recovers pixel value `200` (`main.tex:392`). -/
theorem decodePixel_TACA_R2 :
    decodePixel .R2 ![DnaBase.T, DnaBase.A, DnaBase.C, DnaBase.A] = BitVec.ofNat 8 200 := by
  rw [← encodePixel_200_R2, decodePixel_encodePixel]

/-- DNA-domain XOR induced by a Table 1 coding rule `r`: `r.encode (r.decode x ^^^ r.decode y)`.
Note that in `main.tex:413-432` the DNA XOR table is enclosed in
`\iffalse ... \fi`; under rule `R1`, `dnaXor .R1` matches that canonical table with `A` as
identity. -/
def dnaXor (r : DnaRule) (x y : DnaBase) : DnaBase :=
  r.encode (r.decode x ^^^ r.decode y)

/-- `dnaXor r` is commutative. -/
theorem dnaXor_comm (r : DnaRule) (x y : DnaBase) : dnaXor r x y = dnaXor r y x := by
  unfold dnaXor
  rw [BitVec.xor_comm]

/-- `dnaXor r` is associative. -/
theorem dnaXor_assoc (r : DnaRule) (x y z : DnaBase) :
    dnaXor r (dnaXor r x y) z = dnaXor r x (dnaXor r y z) := by
  simp only [dnaXor, DnaRule.decode_encode, xor_assoc]

/-- Left cancellation for `dnaXor r`. -/
@[simp]
theorem dnaXor_cancel_left (r : DnaRule) (x y : DnaBase) :
    dnaXor r x (dnaXor r x y) = y := by
  simp only [dnaXor, DnaRule.decode_encode, xor_cancel_left, DnaRule.encode_decode]

/-- Right cancellation for `dnaXor r`. -/
@[simp]
theorem dnaXor_cancel_right (r : DnaRule) (x y : DnaBase) :
    dnaXor r (dnaXor r x y) y = x := by
  simp only [dnaXor, DnaRule.decode_encode, xor_cancel_right, DnaRule.encode_decode]

/-- Self-XOR under rule `r` produces `r.encode 0#2` (the neutral element of `dnaXor r`). -/
@[simp]
theorem dnaXor_self (r : DnaRule) (x : DnaBase) :
    dnaXor r x x = r.encode 0#2 := by
  unfold dnaXor
  rw [BitVec.xor_self]

/-- Under rule `R1`, `A` is the neutral element and `dnaXor .R1` matches the standard Klein
four-group DNA XOR table. -/
theorem dnaXor_R1_values :
    dnaXor .R1 .A .A = .A ∧ dnaXor .R1 .A .C = .C ∧
    dnaXor .R1 .C .G = .T ∧ dnaXor .R1 .G .T = .C := by
  decide

/-- Single-pixel DNA diffusion stage (Steps 8, 10, 11, 12 of Section 4.2, `main.tex:730-739`):
encode plaintext byte under `rEnc`, encode mask byte under `rMask`, combine basewise via
`dnaXor rOp`, and decode under `rDec`. -/
def dnaPixelDiffuse (rEnc rMask rOp rDec : DnaRule) (mask p : BitVec 8) : BitVec 8 :=
  decodePixel rDec fun j =>
    dnaXor rOp (encodePixel rEnc p j) (encodePixel rMask mask j)

/-- Exact inverse of `dnaPixelDiffuse` for arbitrary rules `rEnc, rMask, rOp, rDec`. -/
def dnaPixelUndiffuse (rEnc rMask rOp rDec : DnaRule) (mask c : BitVec 8) : BitVec 8 :=
  decodePixel rEnc fun j =>
    dnaXor rOp (encodePixel rDec c j) (encodePixel rMask mask j)

/-- Undiffusing reverses DNA diffusion for any combination of Table 1 rules. -/
@[simp]
theorem dnaPixelUndiffuse_diffuse (rEnc rMask rOp rDec : DnaRule) (mask p : BitVec 8) :
    dnaPixelUndiffuse rEnc rMask rOp rDec mask
      (dnaPixelDiffuse rEnc rMask rOp rDec mask p) = p := by
  unfold dnaPixelUndiffuse dnaPixelDiffuse
  have h : (fun j => dnaXor rOp (encodePixel rDec (decodePixel rDec fun k =>
      dnaXor rOp (encodePixel rEnc p k) (encodePixel rMask mask k)) j)
      (encodePixel rMask mask j)) = encodePixel rEnc p := by
    funext j
    rw [encodePixel_decodePixel, dnaXor_cancel_right]
  rw [h, decodePixel_encodePixel]

/-- Diffusing reverses DNA undiffusion for any combination of Table 1 rules. -/
@[simp]
theorem dnaPixelDiffuse_undiffuse (rEnc rMask rOp rDec : DnaRule) (mask c : BitVec 8) :
    dnaPixelDiffuse rEnc rMask rOp rDec mask
      (dnaPixelUndiffuse rEnc rMask rOp rDec mask c) = c := by
  unfold dnaPixelDiffuse dnaPixelUndiffuse
  have h : (fun j => dnaXor rOp (encodePixel rEnc (decodePixel rEnc fun k =>
      dnaXor rOp (encodePixel rDec c k) (encodePixel rMask mask k)) j)
      (encodePixel rMask mask j)) = encodePixel rDec c := by
    funext j
    rw [encodePixel_decodePixel, dnaXor_cancel_right]
  rw [h, decodePixel_encodePixel]

/-- The single-pixel DNA diffusion stage (Steps 8–12) as a permutation of `BitVec 8`. -/
def dnaPixelDiffuseEquiv (rEnc rMask rOp rDec : DnaRule) (mask : BitVec 8) :
    Equiv.Perm (BitVec 8) where
  toFun := dnaPixelDiffuse rEnc rMask rOp rDec mask
  invFun := dnaPixelUndiffuse rEnc rMask rOp rDec mask
  left_inv := dnaPixelUndiffuse_diffuse rEnc rMask rOp rDec mask
  right_inv := dnaPixelDiffuse_undiffuse rEnc rMask rOp rDec mask

@[simp]
theorem dnaPixelDiffuseEquiv_apply (rEnc rMask rOp rDec : DnaRule) (mask p : BitVec 8) :
    dnaPixelDiffuseEquiv rEnc rMask rOp rDec mask p =
      dnaPixelDiffuse rEnc rMask rOp rDec mask p := by rfl

@[simp]
theorem dnaPixelDiffuseEquiv_symm_apply (rEnc rMask rOp rDec : DnaRule) (mask c : BitVec 8) :
    (dnaPixelDiffuseEquiv rEnc rMask rOp rDec mask).symm c =
      dnaPixelUndiffuse rEnc rMask rOp rDec mask c := by rfl

/-- Combining two DNA-encoded pixels via `dnaXor r` and decoding under the same rule `r`
yields their 8-bit bitwise XOR. -/
theorem decodePixel_dnaXor_encodePixel (r : DnaRule) (p q : BitVec 8) :
    decodePixel r (fun j => dnaXor r (encodePixel r p j) (encodePixel r q j)) = p ^^^ q := by
  apply (encodePixelEquiv r).injective
  change encodePixel r (decodePixel r _) = encodePixel r (p ^^^ q)
  rw [encodePixel_decodePixel]
  funext j
  change dnaXor r (r.encode (pixelToTwoBits p j)) (r.encode (pixelToTwoBits q j)) =
    r.encode (pixelToTwoBits (p ^^^ q) j)
  simp only [dnaXor, DnaRule.decode_encode, pixelToTwoBits_xor]

/-- When all four DNA stages share the same rule `r`, DNA diffusion reduces exactly to
8-bit bitwise XOR. -/
theorem dnaPixelDiffuse_sameRule (r : DnaRule) (mask p : BitVec 8) :
    dnaPixelDiffuse r r r r mask p = p ^^^ mask :=
  decodePixel_dnaXor_encodePixel r p mask

end Papers.arxiv_2211_03662
