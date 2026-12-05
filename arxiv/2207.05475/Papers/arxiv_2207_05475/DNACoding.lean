module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinod Patidar, Gurpreet Kaur, "A novel
   conservative chaos driven dynamic DNA coding for image encryption", arXiv:2207.05475,
   https://arxiv.org/abs/2207.05475, DOI: https://doi.org/10.3389/fams.2022.1100839. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Perm
public import PaperLib.InformationTheory.Coding.DNACode.Basic

import Mathlib.Tactic.FinCases

/-!
# DNA Encoding, Decoding, and Algebraic Operations (Section 2.1)

Formalizes Section 2.1 (Tables 2, 3, and 4) of Patidar and Kaur, *"A novel conservative chaos
driven dynamic DNA coding for image encryption"* (`arXiv:2207.05475`, `paper.md:74-119`) on the
canonical `InformationTheory.Coding.Nucleotide` and `InformationTheory.Coding.DNAWord` carriers
from `PaperLib.InformationTheory.Coding.DNACode.Basic`.

## Main definitions

* `Papers.arxiv_2207_05475.IsComplementaryCoding`: complementarity-preserving bijections
  between 2-bit blocks `BitVec 2` and `InformationTheory.Coding.Nucleotide`.
* `Papers.arxiv_2207_05475.dnaRuleEquiv`: the 8 DNA encoding/decoding rules of Table 2
  (0-indexed `r : Fin 8` corresponding to Rules 1–8).
* `Papers.arxiv_2207_05475.dnaAdd`, `Papers.arxiv_2207_05475.dnaSub`: nucleotide addition
  and subtraction transported from `BitVec 2` (`ℤ/4ℤ`) under each DNA coding rule.
* `Papers.arxiv_2207_05475.encodePixel`, `Papers.arxiv_2207_05475.decodePixel`: bijective
  8-bit grayscale pixel (`BitVec 8`) to 4-base DNA word (`DNAWord 4`) coding.
* `Papers.arxiv_2207_05475.dnaWordAdd`, `Papers.arxiv_2207_05475.dnaWordSub`: basewise
  addition and subtraction on 4-nucleotide pixel encodings.

## Main results

* `Papers.arxiv_2207_05475.card_bitPair_equiv_nucleotide`: there are $4! = 24$ bijections
  between 2-bit values and DNA bases (`paper.md:76`).
* `Papers.arxiv_2207_05475.card_complementaryCoding` and
  `Papers.arxiv_2207_05475.complementaryCodingEquiv`: exactly 8 bijections satisfy binary and
  Watson–Crick complementarity, coinciding bijectively with Table 2 (`paper.md:76-89`).
* `Papers.arxiv_2207_05475.dnaAdd_sub_cancel`, `Papers.arxiv_2207_05475.dnaSub_add_cancel`,
  `Papers.arxiv_2207_05475.dnaWordAdd_sub_cancel`,
  `Papers.arxiv_2207_05475.dnaWordSub_add_cancel`: abelian group and cancellation laws for all
  8 DNA rules.
* `Papers.arxiv_2207_05475.rule4_dnaAdd_table`, `Papers.arxiv_2207_05475.rule4_dnaSub_table`:
  complete 16-entry verification of Tables 3 and 4 (Rule 4, `paper.md:92-116`).
-/

public section

namespace Papers.arxiv_2207_05475

open InformationTheory.Coding

/-! ### Complementarity-preserving DNA coding rules (Table 2) -/

/-- A bijection `e : BitVec 2 ≃ Nucleotide` is complementary if binary bitwise complement
(`00 ↔ 11`, `01 ↔ 10`) corresponds to Watson–Crick DNA complement (`A ↔ T`, `C ↔ G`),
matching Section 2.1 (`paper.md:76`). -/
def IsComplementaryCoding (e : BitVec 2 ≃ Nucleotide) : Prop :=
  ∀ b : BitVec 2, e (~~~ b) = (e b).compl

instance instDecidablePredIsComplementaryCoding : DecidablePred IsComplementaryCoding :=
  fun e ↦ inferInstanceAs (Decidable (∀ b : BitVec 2, e (~~~ b) = (e b).compl))

/-- Forward map of Table 2 (`paper.md:80-89`): 0-indexed `r : Fin 8` encodes Rules 1–8. -/
def dnaRuleToFun (r : Fin 8) (b : BitVec 2) : Nucleotide :=
  match r.val, b.toNat with
  | 0, 0 => .A | 0, 1 => .G | 0, 2 => .C | 0, _ => .T
  | 1, 0 => .A | 1, 1 => .C | 1, 2 => .G | 1, _ => .T
  | 2, 0 => .T | 2, 1 => .G | 2, 2 => .C | 2, _ => .A
  | 3, 0 => .T | 3, 1 => .C | 3, 2 => .G | 3, _ => .A
  | 4, 0 => .C | 4, 1 => .A | 4, 2 => .T | 4, _ => .G
  | 5, 0 => .C | 5, 1 => .T | 5, 2 => .A | 5, _ => .G
  | 6, 0 => .G | 6, 1 => .A | 6, 2 => .T | 6, _ => .C
  | _, 0 => .G | _, 1 => .T | _, 2 => .A | _, _ => .C

/-- Inverse map of Table 2 (`paper.md:80-89`): decodes a nucleotide under Rule `r + 1`. -/
def dnaRuleInvFun (r : Fin 8) (n : Nucleotide) : BitVec 2 :=
  match r.val, n with
  | 0, .A => 0#2 | 0, .G => 1#2 | 0, .C => 2#2 | 0, .T => 3#2
  | 1, .A => 0#2 | 1, .C => 1#2 | 1, .G => 2#2 | 1, .T => 3#2
  | 2, .T => 0#2 | 2, .G => 1#2 | 2, .C => 2#2 | 2, .A => 3#2
  | 3, .T => 0#2 | 3, .C => 1#2 | 3, .G => 2#2 | 3, .A => 3#2
  | 4, .C => 0#2 | 4, .A => 1#2 | 4, .T => 2#2 | 4, .G => 3#2
  | 5, .C => 0#2 | 5, .T => 1#2 | 5, .A => 2#2 | 5, .G => 3#2
  | 6, .G => 0#2 | 6, .A => 1#2 | 6, .T => 2#2 | 6, .C => 3#2
  | _, .G => 0#2 | _, .T => 1#2 | _, .A => 2#2 | _, .C => 3#2

private lemma dnaRuleInvFun_dnaRuleToFun (r : Fin 8) (b : BitVec 2) :
    dnaRuleInvFun r (dnaRuleToFun r b) = b := by
  fin_cases r <;> fin_cases b <;> rfl

private lemma dnaRuleToFun_dnaRuleInvFun (r : Fin 8) (n : Nucleotide) :
    dnaRuleToFun r (dnaRuleInvFun r n) = n := by
  fin_cases r <;> cases n <;> rfl

/-- The 8 DNA encoding/decoding bijections of Table 2 (`paper.md:80-89`), where `r : Fin 8`
indexes Rules 1 through 8 via `r.val + 1`. -/
def dnaRuleEquiv (r : Fin 8) : BitVec 2 ≃ Nucleotide where
  toFun := dnaRuleToFun r
  invFun := dnaRuleInvFun r
  left_inv := dnaRuleInvFun_dnaRuleToFun r
  right_inv := dnaRuleToFun_dnaRuleInvFun r

/-- Every DNA rule in Table 2 preserves binary and Watson–Crick complementarity. -/
theorem dnaRuleEquiv_isComplementary (r : Fin 8) :
    IsComplementaryCoding (dnaRuleEquiv r) := by
  intro b
  fin_cases r <;> fin_cases b <;> rfl

/-- The 8 DNA coding rules in Table 2 are pairwise distinct. -/
theorem dnaRuleEquiv_injective : Function.Injective dnaRuleEquiv := by
  intro r₁ r₂ h
  have h0 : dnaRuleToFun r₁ 0#2 = dnaRuleToFun r₂ 0#2 := congrArg (· 0#2) h
  have h1 : dnaRuleToFun r₁ 1#2 = dnaRuleToFun r₂ 1#2 := congrArg (· 1#2) h
  fin_cases r₁ <;> fin_cases r₂ <;>
    first | rfl | exact absurd h0 (by decide) | exact absurd h1 (by decide)

private lemma dnaRuleEquiv_eq_of_zero_one {e : BitVec 2 ≃ Nucleotide}
    (he : IsComplementaryCoding e) (r : Fin 8)
    (h0 : dnaRuleEquiv r 0#2 = e 0#2) (h1 : dnaRuleEquiv r 1#2 = e 1#2) :
    dnaRuleEquiv r = e := by
  ext b
  have h0c : dnaRuleEquiv r 3#2 = e 3#2 := by
    have hr := dnaRuleEquiv_isComplementary r 0#2
    have he0 := he 0#2
    change dnaRuleEquiv r 3#2 = (dnaRuleEquiv r 0#2).compl at hr
    change e 3#2 = (e 0#2).compl at he0
    rw [hr, he0, h0]
  have h1c : dnaRuleEquiv r 2#2 = e 2#2 := by
    have hr := dnaRuleEquiv_isComplementary r 1#2
    have he1 := he 1#2
    change dnaRuleEquiv r 2#2 = (dnaRuleEquiv r 1#2).compl at hr
    change e 2#2 = (e 1#2).compl at he1
    rw [hr, he1, h1]
  fin_cases b
  · exact h0
  · exact h1
  · exact h1c
  · exact h0c

/-- Every complementarity-preserving bijection `BitVec 2 ≃ Nucleotide` appears in Table 2. -/
theorem exists_dnaRuleEquiv_of_isComplementary {e : BitVec 2 ≃ Nucleotide}
    (he : IsComplementaryCoding e) : ∃ r : Fin 8, dnaRuleEquiv r = e := by
  have h3 : e 3#2 = (e 0#2).compl := by simpa using he 0#2
  have h01 : e 0#2 ≠ e 1#2 := fun h ↦ absurd (e.injective h) (by decide)
  have h13 : e 1#2 ≠ (e 0#2).compl := fun h ↦ by
    have h' : e 1#2 = e 3#2 := h.trans h3.symm
    exact absurd (e.injective h') (by decide)
  cases h0 : e 0#2 <;> cases h1 : e 1#2
  · exact absurd (h0.trans h1.symm) h01
  · exact ⟨1, dnaRuleEquiv_eq_of_zero_one he 1 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact absurd (by simp [h0, h1]) h13
  · exact ⟨0, dnaRuleEquiv_eq_of_zero_one he 0 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact ⟨4, dnaRuleEquiv_eq_of_zero_one he 4 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact absurd (h0.trans h1.symm) h01
  · exact ⟨5, dnaRuleEquiv_eq_of_zero_one he 5 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact absurd (by simp [h0, h1]) h13
  · exact absurd (by simp [h0, h1]) h13
  · exact ⟨3, dnaRuleEquiv_eq_of_zero_one he 3 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact absurd (h0.trans h1.symm) h01
  · exact ⟨2, dnaRuleEquiv_eq_of_zero_one he 2 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact ⟨6, dnaRuleEquiv_eq_of_zero_one he 6 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact absurd (by simp [h0, h1]) h13
  · exact ⟨7, dnaRuleEquiv_eq_of_zero_one he 7 (by simp [dnaRuleEquiv, dnaRuleToFun, h0])
      (by simp [dnaRuleEquiv, dnaRuleToFun, h1])⟩
  · exact absurd (h0.trans h1.symm) h01

/-- Canonical bijection between `Fin 8` (Table 2) and the set of all complementarity-preserving
bijections `BitVec 2 ≃ Nucleotide` (`paper.md:76-89`). -/
noncomputable def complementaryCodingEquiv :
    Fin 8 ≃ { e : BitVec 2 ≃ Nucleotide // IsComplementaryCoding e } :=
  Equiv.ofBijective (fun r ↦ ⟨dnaRuleEquiv r, dnaRuleEquiv_isComplementary r⟩)
    ⟨fun _ _ h ↦ dnaRuleEquiv_injective (congrArg Subtype.val h),
     fun ⟨_, he⟩ ↦ let ⟨r, hr⟩ := exists_dnaRuleEquiv_of_isComplementary he; ⟨r, Subtype.ext hr⟩⟩

/-- There are $4! = 24$ total bijections between 2-bit binary blocks and DNA bases
(`paper.md:76`). -/
theorem card_bitPair_equiv_nucleotide : Fintype.card (BitVec 2 ≃ Nucleotide) = 24 := by
  have heq : BitVec 2 ≃ Nucleotide := dnaRuleEquiv 0
  have hperm : (BitVec 2 ≃ Nucleotide) ≃ Equiv.Perm Nucleotide :=
    Equiv.equivCongr heq (Equiv.refl Nucleotide)
  rw [Fintype.card_congr hperm, Fintype.card_perm, Nucleotide.card_eq]
  decide

/-- Out of the 24 bijections `BitVec 2 ≃ Nucleotide`, exactly 8 respect binary and Watson–Crick
complementarity (`paper.md:76`). -/
theorem card_complementaryCoding :
    Fintype.card { e : BitVec 2 ≃ Nucleotide // IsComplementaryCoding e } = 8 := by
  rw [Fintype.card_congr complementaryCodingEquiv.symm, Fintype.card_fin]

/-! ### DNA base addition and subtraction (Tables 3 and 4) -/

/-- DNA base addition corresponding to encoding rule `r` (`paper.md:90-103`), transported from
modulo-4 addition on `BitVec 2`. -/
def dnaAdd (r : Fin 8) (x y : Nucleotide) : Nucleotide :=
  dnaRuleEquiv r ((dnaRuleEquiv r).symm x + (dnaRuleEquiv r).symm y)

/-- DNA base subtraction corresponding to encoding rule `r` (`paper.md:90-116`), transported
from modulo-4 subtraction on `BitVec 2`. -/
def dnaSub (r : Fin 8) (x y : Nucleotide) : Nucleotide :=
  dnaRuleEquiv r ((dnaRuleEquiv r).symm x - (dnaRuleEquiv r).symm y)

/-- The additive identity base under DNA rule `r` (the encoding of `00`). -/
def dnaZero (r : Fin 8) : Nucleotide :=
  dnaRuleEquiv r 0#2

/-- DNA addition is commutative for every rule `r`. -/
theorem dnaAdd_comm (r : Fin 8) (x y : Nucleotide) : dnaAdd r x y = dnaAdd r y x := by
  simp [dnaAdd, add_comm]

/-- DNA addition is associative for every rule `r`. -/
theorem dnaAdd_assoc (r : Fin 8) (x y z : Nucleotide) :
    dnaAdd r (dnaAdd r x y) z = dnaAdd r x (dnaAdd r y z) := by
  simp [dnaAdd, add_assoc]

/-- Right additive identity for DNA addition under rule `r`. -/
@[simp]
theorem dnaAdd_zero (r : Fin 8) (x : Nucleotide) : dnaAdd r x (dnaZero r) = x := by
  simp [dnaAdd, dnaZero]

/-- Left additive identity for DNA addition under rule `r`. -/
@[simp]
theorem zero_dnaAdd (r : Fin 8) (x : Nucleotide) : dnaAdd r (dnaZero r) x = x := by
  simp [dnaAdd, dnaZero]

/-- DNA subtraction cancels DNA addition on the right: `(x +_r y) -_r y = x`. -/
@[simp]
theorem dnaSub_add_cancel (r : Fin 8) (x y : Nucleotide) :
    dnaSub r (dnaAdd r x y) y = x := by
  simp [dnaAdd, dnaSub]

/-- DNA addition cancels DNA subtraction on the right: `(x -_r y) +_r y = x`. -/
@[simp]
theorem dnaAdd_sub_cancel (r : Fin 8) (x y : Nucleotide) :
    dnaAdd r (dnaSub r x y) y = x := by
  simp [dnaAdd, dnaSub]

/-- Subtracting a nucleotide from itself yields the identity base `dnaZero r`. -/
@[simp]
theorem dnaSub_self (r : Fin 8) (x : Nucleotide) : dnaSub r x x = dnaZero r := by
  simp [dnaSub, dnaZero]

/-- Right cancellation for DNA addition under every rule `r`. -/
theorem dnaAdd_right_cancel (r : Fin 8) {x y z : Nucleotide}
    (h : dnaAdd r x z = dnaAdd r y z) : x = y := by
  have h1 := congrArg (fun u ↦ dnaSub r u z) h
  simpa using h1

/-- Left cancellation for DNA addition under every rule `r`. -/
theorem dnaAdd_left_cancel (r : Fin 8) {x y z : Nucleotide}
    (h : dnaAdd r x y = dnaAdd r x z) : y = z := by
  rw [dnaAdd_comm r x y, dnaAdd_comm r x z] at h
  exact dnaAdd_right_cancel r h

/-- Complete 16-entry verification of Table 3 (`paper.md:92-103`): DNA addition for Rule 4
(`r = 3`, where `T ↔ 00, C ↔ 01, G ↔ 10, A ↔ 11`). -/
theorem rule4_dnaAdd_table :
    dnaAdd 3 .A .A = .G ∧ dnaAdd 3 .A .T = .A ∧ dnaAdd 3 .A .C = .T ∧ dnaAdd 3 .A .G = .C ∧
    dnaAdd 3 .T .A = .A ∧ dnaAdd 3 .T .T = .T ∧ dnaAdd 3 .T .C = .C ∧ dnaAdd 3 .T .G = .G ∧
    dnaAdd 3 .C .A = .T ∧ dnaAdd 3 .C .T = .C ∧ dnaAdd 3 .C .C = .G ∧ dnaAdd 3 .C .G = .A ∧
    dnaAdd 3 .G .A = .C ∧ dnaAdd 3 .G .T = .G ∧ dnaAdd 3 .G .C = .A ∧ dnaAdd 3 .G .G = .T := by
  decide

/-- Complete 16-entry verification of Table 4 (`paper.md:105-116`): DNA subtraction for Rule 4
(`r = 3`, where `T ↔ 00, C ↔ 01, G ↔ 10, A ↔ 11`). -/
theorem rule4_dnaSub_table :
    dnaSub 3 .A .A = .T ∧ dnaSub 3 .A .T = .A ∧ dnaSub 3 .A .C = .G ∧ dnaSub 3 .A .G = .C ∧
    dnaSub 3 .T .A = .C ∧ dnaSub 3 .T .T = .T ∧ dnaSub 3 .T .C = .A ∧ dnaSub 3 .T .G = .G ∧
    dnaSub 3 .C .A = .G ∧ dnaSub 3 .C .T = .C ∧ dnaSub 3 .C .C = .T ∧ dnaSub 3 .C .G = .A ∧
    dnaSub 3 .G .A = .A ∧ dnaSub 3 .G .T = .G ∧ dnaSub 3 .G .C = .C ∧ dnaSub 3 .G .G = .T := by
  decide

/-! ### 8-bit pixel DNA encoding, decoding, and word operations -/

/-- Splits an 8-bit grayscale pixel (`BitVec 8`) into four 2-bit blocks from most-significant
(`i = 0`, bits 7–6) to least-significant (`i = 3`, bits 1–0). -/
def pixelToBitPairs : BitVec 8 ≃ (Fin 4 → BitVec 2) where
  toFun p i :=
    match i with
    | ⟨0, _⟩ => BitVec.ofNat 2 (p.toNat / 64)
    | ⟨1, _⟩ => BitVec.ofNat 2 (p.toNat / 16)
    | ⟨2, _⟩ => BitVec.ofNat 2 (p.toNat / 4)
    | ⟨3, _⟩ => BitVec.ofNat 2 p.toNat
  invFun f :=
    BitVec.ofNat 8 ((f 0).toNat * 64 + (f 1).toNat * 16 + (f 2).toNat * 4 + (f 3).toNat)
  left_inv p := by
    apply BitVec.eq_of_toNat_eq
    have hp : p.toNat < 256 := p.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  right_inv f := by
    funext i
    apply BitVec.eq_of_toNat_eq
    have h0 : (f 0).toNat < 4 := (f 0).isLt
    have h1 : (f 1).toNat < 4 := (f 1).isLt
    have h2 : (f 2).toNat < 4 := (f 2).isLt
    have h3 : (f 3).toNat < 4 := (f 3).isLt
    fin_cases i
    · change (BitVec.ofNat 2 ((BitVec.ofNat 8 _).toNat / 64)).toNat = (f 0).toNat
      simp only [BitVec.toNat_ofNat]; omega
    · change (BitVec.ofNat 2 ((BitVec.ofNat 8 _).toNat / 16)).toNat = (f 1).toNat
      simp only [BitVec.toNat_ofNat]; omega
    · change (BitVec.ofNat 2 ((BitVec.ofNat 8 _).toNat / 4)).toNat = (f 2).toNat
      simp only [BitVec.toNat_ofNat]; omega
    · change (BitVec.ofNat 2 (BitVec.ofNat 8 _).toNat).toNat = (f 3).toNat
      simp only [BitVec.toNat_ofNat]; omega

/-- Encodes an 8-bit grayscale pixel (`BitVec 8`) as a 4-base DNA word (`DNAWord 4`) under
DNA rule `r` (`paper.md:76`). -/
def encodePixel (r : Fin 8) : BitVec 8 ≃ DNAWord 4 :=
  pixelToBitPairs.trans (Equiv.piCongrRight fun _ ↦ dnaRuleEquiv r)

/-- Coordinate formula for `encodePixel r p`. -/
theorem encodePixel_apply (r : Fin 8) (p : BitVec 8) (j : Fin 4) :
    encodePixel r p j = dnaRuleEquiv r (pixelToBitPairs p j) := by
  rfl

/-- Decodes a 4-base DNA word (`DNAWord 4`) back to an 8-bit pixel under DNA rule `r`
(`paper.md:76`). -/
def decodePixel (r : Fin 8) : DNAWord 4 ≃ BitVec 8 :=
  (encodePixel r).symm

/-- Decoding an encoded pixel under the same rule recovers the pixel. -/
@[simp]
theorem decodePixel_encodePixel (r : Fin 8) (p : BitVec 8) :
    decodePixel r (encodePixel r p) = p :=
  (encodePixel r).symm_apply_apply p

/-- Encoding a decoded DNA word under the same rule recovers the word. -/
@[simp]
theorem encodePixel_decodePixel (r : Fin 8) (w : DNAWord 4) :
    encodePixel r (decodePixel r w) = w :=
  (encodePixel r).apply_symm_apply w

/-- Basewise DNA addition on 4-nucleotide pixel words under rule `r`. -/
def dnaWordAdd (r : Fin 8) (u v : DNAWord 4) : DNAWord 4 :=
  fun i ↦ dnaAdd r (u i) (v i)

/-- Basewise DNA subtraction on 4-nucleotide pixel words under rule `r`. -/
def dnaWordSub (r : Fin 8) (u v : DNAWord 4) : DNAWord 4 :=
  fun i ↦ dnaSub r (u i) (v i)

/-- Word-level DNA addition is commutative. -/
theorem dnaWordAdd_comm (r : Fin 8) (u v : DNAWord 4) :
    dnaWordAdd r u v = dnaWordAdd r v u := by
  funext i; exact dnaAdd_comm r (u i) (v i)

/-- Word-level DNA addition is associative. -/
theorem dnaWordAdd_assoc (r : Fin 8) (u v w : DNAWord 4) :
    dnaWordAdd r (dnaWordAdd r u v) w = dnaWordAdd r u (dnaWordAdd r v w) := by
  funext i; exact dnaAdd_assoc r (u i) (v i) (w i)

/-- Word-level DNA subtraction cancels DNA addition on the right. -/
@[simp]
theorem dnaWordSub_add_cancel (r : Fin 8) (u v : DNAWord 4) :
    dnaWordSub r (dnaWordAdd r u v) v = u := by
  funext i; exact dnaSub_add_cancel r (u i) (v i)

/-- Word-level DNA addition cancels DNA subtraction on the right. -/
@[simp]
theorem dnaWordAdd_sub_cancel (r : Fin 8) (u v : DNAWord 4) :
    dnaWordAdd r (dnaWordSub r u v) v = u := by
  funext i; exact dnaAdd_sub_cancel r (u i) (v i)

/-- Left cancellation for word-level DNA addition. -/
theorem dnaWordAdd_left_cancel (r : Fin 8) {u v w : DNAWord 4}
    (h : dnaWordAdd r u v = dnaWordAdd r u w) : v = w := by
  funext i; exact dnaAdd_left_cancel r (congrFun h i)

/-- Right cancellation for word-level DNA addition. -/
theorem dnaWordAdd_right_cancel (r : Fin 8) {u v w : DNAWord 4}
    (h : dnaWordAdd r u w = dnaWordAdd r v w) : u = v := by
  funext i; exact dnaAdd_right_cancel r (congrFun h i)

end Papers.arxiv_2207_05475
