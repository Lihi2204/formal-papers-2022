module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, Bhumika Mittal, Haran Mouli,
   Eric Tang, "On the existence of balanced generalized de Bruijn sequences", arXiv:2201.11863,
   https://arxiv.org/abs/2201.11863, DOI: https://doi.org/10.1016/j.disc.2023.113487. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11863.Defs

/-!
# Motivation: The 52-Card Balanced Generalized de Bruijn Card Trick

This module formalizes the motivating 52-card mathematical card trick from Section 3 of Baker,
Mittal, Mouli, and Tang (`template.tex`, `arXiv:2201.11863v1`):

1. **Playing-card domain**: `CardColor`, `Suit`, `CardRank`, and `@[ext] structure PlayingCard`,
   together with color/bit projections (`Suit.color`, `CardColor.bit`, `PlayingCard.color`,
   `PlayingCard.colorBit`), finite equivalences to `Fin 2`, `Fin 4`, `Fin 13`, and `Fin 52`, and
   `PlayingCard.card_eq : Fintype.card PlayingCard = 52`.
2. **Concrete `(52, 5, 2)` sequence**: `motivationSeq` and `motivationCycle`, proved balanced
   (`motivationCycle_isBalancedSeq`) and a generalized de Bruijn sequence with parameters
   `(52, 5, 2)` (`motivationCycle_isGenDeBruijnSeq`).
3. **32-entry crib table**: `motivationCribTable`, mapping every 5-bit binary pattern to 1 or 2
   cards (`motivationCribTable_length_one_or_two`) whose first color bit matches the pattern's
   initial bit (`motivationCribTable_colorBit`), whose suits are distinct
   (`motivationCribTable_nodup_suit`), and which partition the 52-card deck
   (`motivationCribTable_covers_deck`).
4. **Published deck erratum and disproofs**: `publishedMotivationDeck` verbatim from the source,
   proved to have length 52, no duplicates, and color bits matching `motivationSeq`, yet failing
   both crib-table membership at indices `26` (`4♦`, window `01111`) and `38` (`4♥`, window
   `01101`) (`publishedMotivationDeck_not_matching_cribTable`) and first-card suit disambiguation
   at `(23, 38)` (`Q♥`, `4♥`) and `(26, 41)` (`4♦`, `J♦`)
   (`publishedMotivationDeck_not_suit_disambiguated`).
5. **Repaired deck and trick correctness**: `repairedMotivationDeck` (transposing `4♦` and `4♥`
   between indices `26` and `38`), matching `motivationSeq` bit-for-bit and every crib-table row
   (`repairedMotivationDeck_mem_cribTable`), and proving that the 5-bit color window together with
   the first spectator's suit uniquely identifies the cut index and all 5 dealt cards
   (`repairedMotivationDeck_cribTable_disambiguate`,
   `repairedMotivationDeck_uniquely_identifies_five_cards`).

## Main declarations

* `CardColor`, `CardColor.bit`, `Suit`, `Suit.color`, `CardRank`, `PlayingCard`,
  `PlayingCard.card_eq`, `PlayingCard.color`, `PlayingCard.colorBit`.
* `motivationSeq`, `motivationCycle`, `motivationSeq_length`, `motivationCycle_isBalancedSeq`,
  `motivationCycle_isGenDeBruijnSeq`.
* `motivationCribTable`, `motivationCribTable_length_one_or_two`, `motivationCribTable_colorBit`,
  `motivationCribTable_nodup_suit`, `motivationCribTable_covers_deck`.
* `publishedMotivationDeck`, `publishedMotivationDeck_length`, `publishedMotivationDeck_nodup`,
  `publishedMotivationDeck_colorBits`, `publishedMotivationDeck_not_matching_cribTable`,
  `publishedMotivationDeck_not_suit_disambiguated`.
* `repairedMotivationDeck`, `repairedMotivationDeck_length`, `repairedMotivationDeck_nodup`,
  `repairedMotivationDeck_colorBits`, `repairedMotivationDeck_eq_swap`,
  `repairedMotivationDeck_mem_cribTable`, `repairedMotivationDeck_cribTable_disambiguate`,
  `repairedMotivationDeck_uniquely_identifies_five_cards`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2201.11863v1`), Section 3
(, lines 242–290):

* `(52, 5, 2)` balanced generalized de Bruijn sequence (line 260): `motivationSeq`,
  `motivationCycle`, `motivationSeq_length`, `motivationCycle_isBalancedSeq`,
  `motivationCycle_isGenDeBruijnSeq`.
* 32-entry 5-bit crib table (lines 268–275): `motivationCribTable`,
  `motivationCribTable_length_one_or_two`, `motivationCribTable_colorBit`,
  `motivationCribTable_nodup_suit`, `motivationCribTable_covers_deck`.
* Published 52-card cyclic deck (lines 284–285): `publishedMotivationDeck`,
  `publishedMotivationDeck_length`, `publishedMotivationDeck_nodup`,
  `publishedMotivationDeck_colorBits`.
* Magic-trick correctness (lines 250–289): `repairedMotivationDeck`,
  `repairedMotivationDeck_mem_cribTable`, `repairedMotivationDeck_cribTable_disambiguate`,
  `repairedMotivationDeck_uniquely_identifies_five_cards`.

## Formalization Notes

In `template.tex` (`arXiv:2201.11863v1`, lines 273–285), the cards
`4♦` and `4♥` are transposed in the published 52-card cyclic deck (lines 284–285) relative to the
32-entry crib table (lines 268–275):

* The crib table specifies `01101: Q♥, 4♦` (line 273) and `01111: 4♥, J♦` (line 275).
* In the published 52-card cyclic deck (lines 284–285), `4♦` appears at 0-based index `26`
  (whose 5-bit cyclic color window is `01111`), while `4♥` appears at 0-based index `38` (whose
  5-bit cyclic color window is `01101`).
* Consequently, under the published deck, window `01101` occurs at indices `{23 = Q♥, 38 = 4♥}`
  (both Hearts) and window `01111` occurs at indices `{26 = 4♦, 41 = J♦}` (both Diamonds), so the
  performer's single suit question ("it's not a heart, is it?") fails to distinguish the two
  occurrences (`publishedMotivationDeck_not_matching_cribTable`,
  `publishedMotivationDeck_not_suit_disambiguated`).
* Transposing indices `26` (`4♦` ↦ `4♥`) and `38` (`4♥` ↦ `4♦`) yields
  `repairedMotivationDeck`, which preserves `motivationSeq` bit-for-bit, matches all 32 crib-table
  entries across all 52 cut positions, and makes `(5-bit color window, first card's suit)`
  injective across all 52 positions.
-/

@[expose] public section

namespace Papers.arxiv_2201_11863

/-! ### Standard 52-card playing deck types -/

section PlayingCardDomain

/-- Color of a standard playing card (`red` or `black`). -/
inductive CardColor : Type
  | red
  | black
  deriving DecidableEq, Repr

namespace CardColor

/-- Binary encoding of card color matching the trick convention (`red ↦ 0`, `black ↦ 1`). -/
def bit : CardColor → Fin 2
  | red => 0
  | black => 1

/-- Definitional unfolding of `CardColor.bit`. -/
theorem bit_def (c : CardColor) :
    c.bit = match c with | red => 0 | black => 1 := rfl

/-- Red cards encode to bit `0`. -/
@[simp, grind =]
theorem bit_red : CardColor.red.bit = 0 := rfl

/-- Black cards encode to bit `1`. -/
@[simp, grind =]
theorem bit_black : CardColor.black.bit = 1 := rfl

/-- Equivalence between `CardColor` and `Fin 2`. -/
def equivFin2 : CardColor ≃ Fin 2 where
  toFun := bit
  invFun b := if b = 0 then red else black
  left_inv c := by cases c <;> rfl
  right_inv b := by fin_cases b <;> rfl

/-- Forward action of `CardColor.equivFin2`. -/
@[simp, grind =]
theorem equivFin2_apply (c : CardColor) : equivFin2 c = c.bit := rfl

/-- Inverse action of `CardColor.equivFin2` at `0`. -/
@[simp, grind =]
theorem equivFin2_symm_zero : equivFin2.symm 0 = red := rfl

/-- Inverse action of `CardColor.equivFin2` at `1`. -/
@[simp, grind =]
theorem equivFin2_symm_one : equivFin2.symm 1 = black := rfl

/-- Finite type instance on `CardColor`. -/
instance instFintype : Fintype CardColor := Fintype.ofEquiv (Fin 2) equivFin2.symm

/-- There are `2` card colors. -/
@[simp]
theorem card_eq : Fintype.card CardColor = 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

end CardColor

/-- One of the four suits of a standard 52-card playing deck. -/
inductive Suit : Type
  | hearts
  | diamonds
  | clubs
  | spades
  deriving DecidableEq, Repr

namespace Suit

/-- Color of a suit (`hearts`, `diamonds` are `red`; `clubs`, `spades` are `black`). -/
def color : Suit → CardColor
  | hearts => .red
  | diamonds => .red
  | clubs => .black
  | spades => .black

/-- Definitional unfolding of `Suit.color`. -/
theorem color_def (s : Suit) :
    s.color = match s with
      | hearts => .red | diamonds => .red | clubs => .black | spades => .black := rfl

/-- Hearts are red. -/
@[simp, grind =]
theorem color_hearts : Suit.hearts.color = .red := rfl

/-- Diamonds are red. -/
@[simp, grind =]
theorem color_diamonds : Suit.diamonds.color = .red := rfl

/-- Clubs are black. -/
@[simp, grind =]
theorem color_clubs : Suit.clubs.color = .black := rfl

/-- Spades are black. -/
@[simp, grind =]
theorem color_spades : Suit.spades.color = .black := rfl

/-- Equivalence between `Suit` and `Fin 4`. -/
def equivFin4 : Suit ≃ Fin 4 where
  toFun
    | hearts => 0
    | diamonds => 1
    | clubs => 2
    | spades => 3
  invFun n := match n.1 with
    | 0 => hearts
    | 1 => diamonds
    | 2 => clubs
    | _ => spades
  left_inv s := by cases s <;> rfl
  right_inv n := by fin_cases n <;> rfl

/-- Evaluation of `Suit.equivFin4` on `hearts`. -/
@[simp, grind =] theorem equivFin4_hearts : equivFin4 .hearts = 0 := rfl

/-- Evaluation of `Suit.equivFin4` on `diamonds`. -/
@[simp, grind =] theorem equivFin4_diamonds : equivFin4 .diamonds = 1 := rfl

/-- Evaluation of `Suit.equivFin4` on `clubs`. -/
@[simp, grind =] theorem equivFin4_clubs : equivFin4 .clubs = 2 := rfl

/-- Evaluation of `Suit.equivFin4` on `spades`. -/
@[simp, grind =] theorem equivFin4_spades : equivFin4 .spades = 3 := rfl

/-- Evaluation of `Suit.equivFin4.symm` on `0`. -/
@[simp, grind =] theorem equivFin4_symm_zero : equivFin4.symm 0 = .hearts := rfl

/-- Evaluation of `Suit.equivFin4.symm` on `1`. -/
@[simp, grind =] theorem equivFin4_symm_one : equivFin4.symm 1 = .diamonds := rfl

/-- Evaluation of `Suit.equivFin4.symm` on `2`. -/
@[simp, grind =] theorem equivFin4_symm_two : equivFin4.symm 2 = .clubs := rfl

/-- Evaluation of `Suit.equivFin4.symm` on `3`. -/
@[simp, grind =] theorem equivFin4_symm_three : equivFin4.symm 3 = .spades := rfl

/-- Finite type instance on `Suit`. -/
instance instFintype : Fintype Suit := Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- There are `4` suits. -/
@[simp]
theorem card_eq : Fintype.card Suit = 4 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

end Suit

/-- One of the thirteen ranks of a standard 52-card playing deck. -/
inductive CardRank : Type
  | ace | two | three | four | five | six | seven
  | eight | nine | ten | jack | queen | king
  deriving DecidableEq, Repr

namespace CardRank

/-- Equivalence between `CardRank` and `Fin 13`. -/
def equivFin13 : CardRank ≃ Fin 13 where
  toFun
    | ace => 0 | two => 1 | three => 2 | four => 3 | five => 4
    | six => 5 | seven => 6 | eight => 7 | nine => 8 | ten => 9
    | jack => 10 | queen => 11 | king => 12
  invFun n := match n.1 with
    | 0 => ace | 1 => two | 2 => three | 3 => four | 4 => five
    | 5 => six | 6 => seven | 7 => eight | 8 => nine | 9 => ten
    | 10 => jack | 11 => queen | _ => king
  left_inv r := by cases r <;> rfl
  right_inv n := by fin_cases n <;> rfl

/-- Definitional unfolding of `CardRank.equivFin13`. -/
theorem equivFin13_def (r : CardRank) :
    equivFin13 r = match r with
      | ace => 0 | two => 1 | three => 2 | four => 3 | five => 4
      | six => 5 | seven => 6 | eight => 7 | nine => 8 | ten => 9
      | jack => 10 | queen => 11 | king => 12 := rfl

/-- Finite type instance on `CardRank`. -/
instance instFintype : Fintype CardRank := Fintype.ofEquiv (Fin 13) equivFin13.symm

/-- There are `13` card ranks. -/
@[simp]
theorem card_eq : Fintype.card CardRank = 13 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

end CardRank

/-- A playing card in a standard 52-card deck, determined by its rank and suit. -/
@[ext]
structure PlayingCard : Type where
  /-- Rank of the playing card (`ace` through `king`). -/
  rank : CardRank
  /-- Suit of the playing card (`hearts`, `diamonds`, `clubs`, or `spades`). -/
  suit : Suit
  deriving DecidableEq, Repr

namespace PlayingCard

/-- Equivalence between `PlayingCard` and `CardRank × Suit`. -/
def equivProd : PlayingCard ≃ CardRank × Suit where
  toFun c := (c.rank, c.suit)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward action of `PlayingCard.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (c : PlayingCard) : equivProd c = (c.rank, c.suit) := rfl

/-- Inverse action of `PlayingCard.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : CardRank × Suit) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Canonical equivalence between `PlayingCard` and `Fin 52`. -/
def equivFin52 : PlayingCard ≃ Fin 52 where
  toFun c := ⟨(CardRank.equivFin13 c.rank).1 * 4 + (Suit.equivFin4 c.suit).1, by omega⟩
  invFun n :=
    ⟨CardRank.equivFin13.symm ⟨n.1 / 4, by omega⟩, Suit.equivFin4.symm ⟨n.1 % 4, by omega⟩⟩
  left_inv c := by
    ext
    · have hlt : (Suit.equivFin4 c.suit).1 < 4 := (Suit.equivFin4 c.suit).2
      have hdiv : ((CardRank.equivFin13 c.rank).1 * 4 + (Suit.equivFin4 c.suit).1) / 4 =
          (CardRank.equivFin13 c.rank).1 := by omega
      simp [hdiv]
    · have hlt : (Suit.equivFin4 c.suit).1 < 4 := (Suit.equivFin4 c.suit).2
      have hmod : ((CardRank.equivFin13 c.rank).1 * 4 + (Suit.equivFin4 c.suit).1) % 4 =
          (Suit.equivFin4 c.suit).1 := by omega
      simp [hmod]
  right_inv n := by
    ext
    simp only [Equiv.apply_symm_apply]
    omega

/-- Definitional unfolding of `PlayingCard.equivFin52`. -/
theorem equivFin52_def (c : PlayingCard) :
    equivFin52 c = ⟨(CardRank.equivFin13 c.rank).1 * 4 + (Suit.equivFin4 c.suit).1, by omega⟩ :=
  rfl

/-- Finite type instance on `PlayingCard`. -/
instance instFintype : Fintype PlayingCard := Fintype.ofEquiv (Fin 52) equivFin52.symm

/-- A standard deck has `52` playing cards. -/
@[simp]
theorem card_eq : Fintype.card PlayingCard = 52 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

/-- Color of a playing card (`red` for hearts/diamonds, `black` for clubs/spades). -/
def color (c : PlayingCard) : CardColor := c.suit.color

/-- Definitional unfolding of `PlayingCard.color`. -/
theorem color_def (c : PlayingCard) : c.color = c.suit.color := rfl

/-- Reduction of `PlayingCard.color` to `c.suit.color`. -/
@[simp, grind =]
theorem color_eq (c : PlayingCard) : c.color = c.suit.color := rfl

/-- Binary color bit of a playing card (`0` for red, `1` for black). -/
def colorBit (c : PlayingCard) : Fin 2 := c.color.bit

/-- Definitional unfolding of `PlayingCard.colorBit`. -/
theorem colorBit_def (c : PlayingCard) : c.colorBit = c.color.bit := rfl

/-- Reduction of `PlayingCard.colorBit` to `c.suit.color.bit`. -/
@[simp, grind =]
theorem colorBit_eq (c : PlayingCard) : c.colorBit = c.suit.color.bit := rfl

end PlayingCard

end PlayingCardDomain

/-! ### Concrete `(52, 5, 2)` balanced generalized de Bruijn sequence -/

section MotivationSequence

/-- The 52-bit binary sequence from Section 3 of Baker–Mittal–Mouli–Tang. -/
def motivationSeq : List (Fin 2) :=
  [ 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1,
    0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1 ]

/-- Definitional unfolding of `motivationSeq`. -/
theorem motivationSeq_def :
    motivationSeq =
      [ 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1,
        0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1 ] := rfl

/-- `motivationSeq` has length `52`. -/
@[simp]
theorem motivationSeq_length : motivationSeq.length = 52 := rfl

/-- The 52-bit cyclic sequence `motivationCycle : Cycle (Fin 2)`. -/
def motivationCycle : Cycle (Fin 2) := ↑motivationSeq

/-- Definitional unfolding of `motivationCycle`. -/
theorem motivationCycle_def : motivationCycle = ↑motivationSeq := rfl

private def vertex5EquivFin32 : DeBruijnVertex (Fin 2) 5 ≃ Fin 32 where
  toFun w :=
    have hw : w.val.length = 5 := w.length_val
    ⟨16 * (w.val[0]'(by omega)).1 + 8 * (w.val[1]'(by omega)).1 +
      4 * (w.val[2]'(by omega)).1 + 2 * (w.val[3]'(by omega)).1 + (w.val[4]'(by omega)).1,
      by omega⟩
  invFun n :=
    DeBruijnVertex.mk
      [⟨(n.1 / 16) % 2, by omega⟩, ⟨(n.1 / 8) % 2, by omega⟩,
       ⟨(n.1 / 4) % 2, by omega⟩, ⟨(n.1 / 2) % 2, by omega⟩, ⟨n.1 % 2, by omega⟩] rfl
  left_inv w := by
    apply DeBruijnVertex.ext
    have hw : w.val.length = 5 := w.length_val
    rcases hv : w.val with - | ⟨b₀, - | ⟨b₁, - | ⟨b₂, - | ⟨b₃, - | ⟨b₄, - | rest⟩⟩⟩⟩⟩
    · simp [hv] at hw
    · simp [hv] at hw
    · simp [hv] at hw
    · simp [hv] at hw
    · simp [hv] at hw
    · simp only [DeBruijnVertex.val_mk, hv, List.getElem_cons_zero, List.getElem_cons_succ]
      have hb₀ : (16 * b₀.1 + 8 * b₁.1 + 4 * b₂.1 + 2 * b₃.1 + b₄.1) / 16 % 2 = b₀.1 := by omega
      have hb₁ : (16 * b₀.1 + 8 * b₁.1 + 4 * b₂.1 + 2 * b₃.1 + b₄.1) / 8 % 2 = b₁.1 := by omega
      have hb₂ : (16 * b₀.1 + 8 * b₁.1 + 4 * b₂.1 + 2 * b₃.1 + b₄.1) / 4 % 2 = b₂.1 := by omega
      have hb₃ : (16 * b₀.1 + 8 * b₁.1 + 4 * b₂.1 + 2 * b₃.1 + b₄.1) / 2 % 2 = b₃.1 := by omega
      have hb₄ : (16 * b₀.1 + 8 * b₁.1 + 4 * b₂.1 + 2 * b₃.1 + b₄.1) % 2 = b₄.1 := by omega
      simp only [List.cons.injEq, Fin.ext_iff]
      exact ⟨hb₀, hb₁, hb₂, hb₃, hb₄, trivial⟩
    · simp [hv] at hw
  right_inv n := by
    ext
    simp only [DeBruijnVertex.val_mk, List.getElem_cons_zero, List.getElem_cons_succ]
    omega

private theorem vertex5EquivFin32_head (w : DeBruijnVertex (Fin 2) 5) :
    w.val[0]'(by rw [w.length_val]; omega) = ⟨(vertex5EquivFin32 w).1 / 16, by omega⟩ := by
  ext
  change (w.val[0]'(by rw [w.length_val]; omega)).1 =
    (16 * (w.val[0]'(by rw [w.length_val]; omega)).1 +
      8 * (w.val[1]'(by rw [w.length_val]; omega)).1 +
      4 * (w.val[2]'(by rw [w.length_val]; omega)).1 +
      2 * (w.val[3]'(by rw [w.length_val]; omega)).1 +
      (w.val[4]'(by rw [w.length_val]; omega)).1) / 16
  omega

private def motivationWindowCodes : List (Fin 32) :=
  [ 0, 1, 3, 7, 14, 29, 26, 21, 10, 20, 9, 18, 4, 8, 17, 2, 5, 11, 22, 12, 25, 19, 6, 13, 27, 23,
    15, 31, 30, 28, 24, 16, 0, 1, 2, 5, 11, 22, 13, 27, 23, 15, 31, 30, 29, 26, 20, 9, 18, 4, 8,
    16 ]

private theorem map_cyclicVertexList_motivationSeq :
    (motivationSeq.cyclicVertexList 5).map vertex5EquivFin32 = motivationWindowCodes := by
  have hidx : ∀ k : Fin 52,
      vertex5EquivFin32 (DeBruijnVertex.mk (motivationSeq.cyclicFactor k.1 5)
        (List.length_cyclicFactor motivationSeq (by rw [motivationSeq_length]; decide) k.1 5)) =
      motivationWindowCodes[k.1]'(by simp [motivationWindowCodes]) := by
    decide
  apply List.ext_getElem (by simp [motivationSeq_length, motivationWindowCodes])
  intro i h₁ _
  have hi : i < 52 := by simpa [motivationSeq_length] using h₁
  rw [List.getElem_map, List.getElem_cyclicVertexList (by rw [motivationSeq_length]; decide) 5 i
    (by simpa [motivationSeq_length] using hi)]
  exact hidx ⟨i, hi⟩

/-- `motivationCycle` is balanced (`26` zeros and `26` ones). -/
theorem motivationCycle_isBalancedSeq : Cycle.IsBalancedSeq motivationCycle := by
  rw [motivationCycle_def, Cycle.isBalancedSeq_iff, Cycle.zeroCount_coe, Cycle.oneCount_coe]
  decide

/-- `motivationCycle` is a generalized de Bruijn sequence with parameters `(52, 5, 2)`. -/
theorem motivationCycle_isGenDeBruijnSeq : Cycle.IsGenDeBruijnSeq 52 5 2 motivationCycle := by
  rw [motivationCycle_def, Cycle.isGenDeBruijnSeq_iff, _root_.Cycle.length_coe,
    motivationSeq_length]
  refine ⟨rfl, fun w ↦ ?_⟩
  rw [_root_.Cycle.cyclicSubwords_coe]
  have hcount : ((motivationSeq.cyclicVertexList 5 : Multiset (DeBruijnVertex (Fin 2) 5))).count w =
      motivationWindowCodes.count (vertex5EquivFin32 w) := by
    rw [← Multiset.count_map_eq_count' vertex5EquivFin32 _ vertex5EquivFin32.injective,
      Multiset.map_coe, map_cyclicVertexList_motivationSeq, Multiset.coe_count]
  have hle : ∀ c : Fin 32, motivationWindowCodes.count c ≤ 2 := by decide
  rw [hcount]
  exact hle (vertex5EquivFin32 w)

end MotivationSequence

/-! ### 32-entry 5-bit crib table -/

section MotivationCribTable

/-- The 32-entry 5-bit crib table from Section 3 of Baker–Mittal–Mouli–Tang, mapping each 5-bit
color window to its one or two corresponding cards. -/
def motivationCribTable (w : DeBruijnVertex (Fin 2) 5) : List PlayingCard :=
  match w.val with
  | [0, 0, 0, 0, 0] => [⟨.ace, .hearts⟩, ⟨.ace, .diamonds⟩]
  | [0, 0, 0, 0, 1] => [⟨.seven, .hearts⟩, ⟨.seven, .diamonds⟩]
  | [0, 0, 0, 1, 0] => [⟨.six, .hearts⟩, ⟨.six, .diamonds⟩]
  | [0, 0, 0, 1, 1] => [⟨.three, .diamonds⟩]
  | [0, 0, 1, 0, 0] => [⟨.five, .diamonds⟩, ⟨.ten, .hearts⟩]
  | [0, 0, 1, 0, 1] => [⟨.eight, .diamonds⟩, ⟨.eight, .hearts⟩]
  | [0, 0, 1, 1, 0] => [⟨.three, .hearts⟩]
  | [0, 0, 1, 1, 1] => [⟨.queen, .diamonds⟩]
  | [0, 1, 0, 0, 0] => [⟨.ten, .diamonds⟩, ⟨.king, .hearts⟩]
  | [0, 1, 0, 0, 1] => [⟨.king, .diamonds⟩, ⟨.five, .hearts⟩]
  | [0, 1, 0, 1, 0] => [⟨.two, .hearts⟩]
  | [0, 1, 0, 1, 1] => [⟨.nine, .hearts⟩, ⟨.nine, .diamonds⟩]
  | [0, 1, 1, 0, 0] => [⟨.jack, .hearts⟩]
  | [0, 1, 1, 0, 1] => [⟨.queen, .hearts⟩, ⟨.four, .diamonds⟩]
  | [0, 1, 1, 1, 0] => [⟨.two, .diamonds⟩]
  | [0, 1, 1, 1, 1] => [⟨.four, .hearts⟩, ⟨.jack, .diamonds⟩]
  | [1, 0, 0, 0, 0] => [⟨.four, .clubs⟩, ⟨.four, .spades⟩]
  | [1, 0, 0, 0, 1] => [⟨.six, .clubs⟩]
  | [1, 0, 0, 1, 0] => [⟨.three, .clubs⟩, ⟨.ace, .spades⟩]
  | [1, 0, 0, 1, 1] => [⟨.five, .clubs⟩]
  | [1, 0, 1, 0, 0] => [⟨.seven, .clubs⟩, ⟨.three, .spades⟩]
  | [1, 0, 1, 0, 1] => [⟨.ten, .spades⟩]
  | [1, 0, 1, 1, 0] => [⟨.queen, .clubs⟩, ⟨.queen, .spades⟩]
  | [1, 0, 1, 1, 1] => [⟨.six, .spades⟩, ⟨.two, .clubs⟩]
  | [1, 1, 0, 0, 0] => [⟨.seven, .spades⟩]
  | [1, 1, 0, 0, 1] => [⟨.jack, .spades⟩]
  | [1, 1, 0, 1, 0] => [⟨.eight, .spades⟩, ⟨.jack, .clubs⟩]
  | [1, 1, 0, 1, 1] => [⟨.ace, .clubs⟩, ⟨.two, .spades⟩]
  | [1, 1, 1, 0, 0] => [⟨.ten, .clubs⟩]
  | [1, 1, 1, 0, 1] => [⟨.king, .spades⟩, ⟨.eight, .clubs⟩]
  | [1, 1, 1, 1, 0] => [⟨.nine, .spades⟩, ⟨.king, .clubs⟩]
  | [1, 1, 1, 1, 1] => [⟨.five, .spades⟩, ⟨.nine, .clubs⟩]
  | _ => []

/-- Definitional unfolding of `motivationCribTable`. -/
theorem motivationCribTable_def (w : DeBruijnVertex (Fin 2) 5) :
    motivationCribTable w =
      match w.val with
      | [0, 0, 0, 0, 0] => [⟨.ace, .hearts⟩, ⟨.ace, .diamonds⟩]
      | [0, 0, 0, 0, 1] => [⟨.seven, .hearts⟩, ⟨.seven, .diamonds⟩]
      | [0, 0, 0, 1, 0] => [⟨.six, .hearts⟩, ⟨.six, .diamonds⟩]
      | [0, 0, 0, 1, 1] => [⟨.three, .diamonds⟩]
      | [0, 0, 1, 0, 0] => [⟨.five, .diamonds⟩, ⟨.ten, .hearts⟩]
      | [0, 0, 1, 0, 1] => [⟨.eight, .diamonds⟩, ⟨.eight, .hearts⟩]
      | [0, 0, 1, 1, 0] => [⟨.three, .hearts⟩]
      | [0, 0, 1, 1, 1] => [⟨.queen, .diamonds⟩]
      | [0, 1, 0, 0, 0] => [⟨.ten, .diamonds⟩, ⟨.king, .hearts⟩]
      | [0, 1, 0, 0, 1] => [⟨.king, .diamonds⟩, ⟨.five, .hearts⟩]
      | [0, 1, 0, 1, 0] => [⟨.two, .hearts⟩]
      | [0, 1, 0, 1, 1] => [⟨.nine, .hearts⟩, ⟨.nine, .diamonds⟩]
      | [0, 1, 1, 0, 0] => [⟨.jack, .hearts⟩]
      | [0, 1, 1, 0, 1] => [⟨.queen, .hearts⟩, ⟨.four, .diamonds⟩]
      | [0, 1, 1, 1, 0] => [⟨.two, .diamonds⟩]
      | [0, 1, 1, 1, 1] => [⟨.four, .hearts⟩, ⟨.jack, .diamonds⟩]
      | [1, 0, 0, 0, 0] => [⟨.four, .clubs⟩, ⟨.four, .spades⟩]
      | [1, 0, 0, 0, 1] => [⟨.six, .clubs⟩]
      | [1, 0, 0, 1, 0] => [⟨.three, .clubs⟩, ⟨.ace, .spades⟩]
      | [1, 0, 0, 1, 1] => [⟨.five, .clubs⟩]
      | [1, 0, 1, 0, 0] => [⟨.seven, .clubs⟩, ⟨.three, .spades⟩]
      | [1, 0, 1, 0, 1] => [⟨.ten, .spades⟩]
      | [1, 0, 1, 1, 0] => [⟨.queen, .clubs⟩, ⟨.queen, .spades⟩]
      | [1, 0, 1, 1, 1] => [⟨.six, .spades⟩, ⟨.two, .clubs⟩]
      | [1, 1, 0, 0, 0] => [⟨.seven, .spades⟩]
      | [1, 1, 0, 0, 1] => [⟨.jack, .spades⟩]
      | [1, 1, 0, 1, 0] => [⟨.eight, .spades⟩, ⟨.jack, .clubs⟩]
      | [1, 1, 0, 1, 1] => [⟨.ace, .clubs⟩, ⟨.two, .spades⟩]
      | [1, 1, 1, 0, 0] => [⟨.ten, .clubs⟩]
      | [1, 1, 1, 0, 1] => [⟨.king, .spades⟩, ⟨.eight, .clubs⟩]
      | [1, 1, 1, 1, 0] => [⟨.nine, .spades⟩, ⟨.king, .clubs⟩]
      | [1, 1, 1, 1, 1] => [⟨.five, .spades⟩, ⟨.nine, .clubs⟩]
      | _ => [] := rfl

private theorem motivationCribTable_symm_eq (w : DeBruijnVertex (Fin 2) 5) :
    motivationCribTable (vertex5EquivFin32.symm (vertex5EquivFin32 w)) = motivationCribTable w := by
  rw [vertex5EquivFin32.symm_apply_apply]

/-- Every entry of `motivationCribTable` contains either `1` or `2` cards. -/
theorem motivationCribTable_length_one_or_two (w : DeBruijnVertex (Fin 2) 5) :
    (motivationCribTable w).length = 1 ∨ (motivationCribTable w).length = 2 := by
  have h : ∀ k : Fin 32,
      (motivationCribTable (vertex5EquivFin32.symm k)).length = 1 ∨
      (motivationCribTable (vertex5EquivFin32.symm k)).length = 2 := by decide
  rw [← motivationCribTable_symm_eq w]
  exact h (vertex5EquivFin32 w)

/-- Every card in `motivationCribTable w` has color bit equal to the first bit `w.val[0]` of `w`.
-/
theorem motivationCribTable_colorBit (w : DeBruijnVertex (Fin 2) 5) {c : PlayingCard}
    (hc : c ∈ motivationCribTable w) :
    c.colorBit = w.val[0]'(by rw [w.length_val]; decide) := by
  have h : ∀ k : Fin 32, ∀ c ∈ motivationCribTable (vertex5EquivFin32.symm k),
      c.colorBit = ⟨k.1 / 16, by omega⟩ := by decide
  rw [vertex5EquivFin32_head w]
  exact h (vertex5EquivFin32 w) c (motivationCribTable_symm_eq w ▸ hc)

/-- Within each entry of `motivationCribTable`, the cards have distinct suits. -/
theorem motivationCribTable_nodup_suit (w : DeBruijnVertex (Fin 2) 5) :
    ((motivationCribTable w).map PlayingCard.suit).Nodup := by
  have h : ∀ k : Fin 32,
      ((motivationCribTable (vertex5EquivFin32.symm k)).map PlayingCard.suit).Nodup := by decide
  rw [← motivationCribTable_symm_eq w]
  exact h (vertex5EquivFin32 w)

/-- All 52 distinct playing cards are partitioned across the 32 entries of `motivationCribTable`.
-/
theorem motivationCribTable_covers_deck (c : PlayingCard) :
    ∃! w : DeBruijnVertex (Fin 2) 5, c ∈ motivationCribTable w := by
  let f : Fin 32 → List (Fin 52) :=
    fun k ↦ (motivationCribTable (vertex5EquivFin32.symm k)).map PlayingCard.equivFin52
  let allCrib : List (Fin 52) := (List.finRange 32).flatMap f
  have hcnt : ∀ n : Fin 52, allCrib.count n = 1 := by decide
  have hmem_all : PlayingCard.equivFin52 c ∈ allCrib :=
    List.count_pos_iff.mp (by rw [hcnt]; exact Nat.zero_lt_one)
  obtain ⟨k₀, -, hk₀⟩ := List.mem_flatMap.mp hmem_all
  obtain ⟨c₀, hc₀, heq₀⟩ := List.mem_map.mp hk₀
  have hc₀_eq : c₀ = c := PlayingCard.equivFin52.injective heq₀
  have hnd : allCrib.Nodup := List.nodup_iff_count_le_one.mpr fun n ↦ (hcnt n).le
  have hpair : (List.finRange 32).Pairwise (fun a b ↦ List.Disjoint (f a) (f b)) :=
    (List.nodup_flatMap.mp hnd).2
  refine ⟨vertex5EquivFin32.symm k₀, hc₀_eq ▸ hc₀, fun w hw ↦ ?_⟩
  have hmem_w : PlayingCard.equivFin52 c ∈ f (vertex5EquivFin32 w) :=
    List.mem_map.mpr ⟨c, motivationCribTable_symm_eq w ▸ hw, rfl⟩
  have hmem_k₀ : PlayingCard.equivFin52 c ∈ f k₀ := hc₀_eq ▸ hk₀
  by_contra hne
  have hne_k : vertex5EquivFin32 w ≠ k₀ := fun h ↦
    hne ((vertex5EquivFin32.symm_apply_apply w).symm.trans (congrArg vertex5EquivFin32.symm h))
  exact (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ h.symm⟩ hpair _
    (List.mem_finRange _) _ (List.mem_finRange _) hne_k) hmem_w hmem_k₀

end MotivationCribTable

/-! ### Published 52-card cyclic deck and erratum disproofs -/

section PublishedDeck

/-- The 52-card cyclic deck published verbatim in `template.tex`
(lines 284–285). -/
def publishedMotivationDeck : List PlayingCard :=
  [ ⟨.ace, .hearts⟩, ⟨.seven, .hearts⟩, ⟨.three, .diamonds⟩, ⟨.queen, .diamonds⟩,
    ⟨.two, .diamonds⟩, ⟨.king, .spades⟩, ⟨.eight, .spades⟩, ⟨.ten, .spades⟩,
    ⟨.two, .hearts⟩, ⟨.seven, .clubs⟩, ⟨.king, .diamonds⟩, ⟨.three, .clubs⟩,
    ⟨.five, .diamonds⟩, ⟨.ten, .diamonds⟩, ⟨.six, .clubs⟩, ⟨.six, .hearts⟩,
    ⟨.eight, .diamonds⟩, ⟨.nine, .hearts⟩, ⟨.queen, .clubs⟩, ⟨.jack, .hearts⟩,
    ⟨.jack, .spades⟩, ⟨.five, .clubs⟩, ⟨.three, .hearts⟩, ⟨.queen, .hearts⟩,
    ⟨.ace, .clubs⟩, ⟨.two, .clubs⟩, ⟨.four, .diamonds⟩, ⟨.five, .spades⟩,
    ⟨.nine, .spades⟩, ⟨.ten, .clubs⟩, ⟨.seven, .spades⟩, ⟨.four, .clubs⟩,
    ⟨.ace, .diamonds⟩, ⟨.seven, .diamonds⟩, ⟨.six, .diamonds⟩, ⟨.eight, .hearts⟩,
    ⟨.nine, .diamonds⟩, ⟨.queen, .spades⟩, ⟨.four, .hearts⟩, ⟨.two, .spades⟩,
    ⟨.six, .spades⟩, ⟨.jack, .diamonds⟩, ⟨.nine, .clubs⟩, ⟨.king, .clubs⟩,
    ⟨.eight, .clubs⟩, ⟨.jack, .clubs⟩, ⟨.three, .spades⟩, ⟨.five, .hearts⟩,
    ⟨.ace, .spades⟩, ⟨.ten, .hearts⟩, ⟨.king, .hearts⟩, ⟨.four, .spades⟩ ]

/-- Definitional unfolding of `publishedMotivationDeck`. -/
theorem publishedMotivationDeck_def :
    publishedMotivationDeck =
      [ ⟨.ace, .hearts⟩, ⟨.seven, .hearts⟩, ⟨.three, .diamonds⟩, ⟨.queen, .diamonds⟩,
        ⟨.two, .diamonds⟩, ⟨.king, .spades⟩, ⟨.eight, .spades⟩, ⟨.ten, .spades⟩,
        ⟨.two, .hearts⟩, ⟨.seven, .clubs⟩, ⟨.king, .diamonds⟩, ⟨.three, .clubs⟩,
        ⟨.five, .diamonds⟩, ⟨.ten, .diamonds⟩, ⟨.six, .clubs⟩, ⟨.six, .hearts⟩,
        ⟨.eight, .diamonds⟩, ⟨.nine, .hearts⟩, ⟨.queen, .clubs⟩, ⟨.jack, .hearts⟩,
        ⟨.jack, .spades⟩, ⟨.five, .clubs⟩, ⟨.three, .hearts⟩, ⟨.queen, .hearts⟩,
        ⟨.ace, .clubs⟩, ⟨.two, .clubs⟩, ⟨.four, .diamonds⟩, ⟨.five, .spades⟩,
        ⟨.nine, .spades⟩, ⟨.ten, .clubs⟩, ⟨.seven, .spades⟩, ⟨.four, .clubs⟩,
        ⟨.ace, .diamonds⟩, ⟨.seven, .diamonds⟩, ⟨.six, .diamonds⟩, ⟨.eight, .hearts⟩,
        ⟨.nine, .diamonds⟩, ⟨.queen, .spades⟩, ⟨.four, .hearts⟩, ⟨.two, .spades⟩,
        ⟨.six, .spades⟩, ⟨.jack, .diamonds⟩, ⟨.nine, .clubs⟩, ⟨.king, .clubs⟩,
        ⟨.eight, .clubs⟩, ⟨.jack, .clubs⟩, ⟨.three, .spades⟩, ⟨.five, .hearts⟩,
        ⟨.ace, .spades⟩, ⟨.ten, .hearts⟩, ⟨.king, .hearts⟩, ⟨.four, .spades⟩ ] := rfl

/-- `publishedMotivationDeck` has length `52`. -/
@[simp]
theorem publishedMotivationDeck_length : publishedMotivationDeck.length = 52 := rfl

private theorem nodup_of_count_fin52 (L : List PlayingCard)
    (hcnt : ∀ n : Fin 52, (L.map PlayingCard.equivFin52).count n = 1) : L.Nodup := by
  have hnd : (L.map PlayingCard.equivFin52).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro n
    exact (hcnt n).le
  exact List.Nodup.of_map PlayingCard.equivFin52 hnd

/-- `publishedMotivationDeck` contains no duplicate cards. -/
theorem publishedMotivationDeck_nodup : publishedMotivationDeck.Nodup :=
  nodup_of_count_fin52 publishedMotivationDeck (by decide)

/-- The color-bit sequence of `publishedMotivationDeck` coincides with `motivationSeq`. -/
theorem publishedMotivationDeck_colorBits :
    publishedMotivationDeck.map PlayingCard.colorBit = motivationSeq := by
  decide

/-- Disproof of crib-table matching for `publishedMotivationDeck`: index `26` (`4♦`, window
`01111`) and index `38` (`4♥`, window `01101`) are absent from their respective crib-table
entries. -/
theorem publishedMotivationDeck_not_matching_cribTable :
    let w26 : DeBruijnVertex (Fin 2) 5 :=
      DeBruijnVertex.mk (motivationSeq.cyclicFactor 26 5)
        (List.length_cyclicFactor motivationSeq (by rw [motivationSeq_length]; decide) 26 5)
    let w38 : DeBruijnVertex (Fin 2) 5 :=
      DeBruijnVertex.mk (motivationSeq.cyclicFactor 38 5)
        (List.length_cyclicFactor motivationSeq (by rw [motivationSeq_length]; decide) 38 5)
    publishedMotivationDeck[26]'(by rw [publishedMotivationDeck_length]; decide) =
        ⟨.four, .diamonds⟩ ∧
      w26.val = [0, 1, 1, 1, 1] ∧
      publishedMotivationDeck[26]'(by rw [publishedMotivationDeck_length]; decide) ∉
        motivationCribTable w26 ∧
      publishedMotivationDeck[38]'(by rw [publishedMotivationDeck_length]; decide) =
        ⟨.four, .hearts⟩ ∧
      w38.val = [0, 1, 1, 0, 1] ∧
      publishedMotivationDeck[38]'(by rw [publishedMotivationDeck_length]; decide) ∉
        motivationCribTable w38 ∧
      ¬ ∀ i : Fin 52,
        publishedMotivationDeck[i.1]'(by rw [publishedMotivationDeck_length]; exact i.2) ∈
          motivationCribTable (DeBruijnVertex.mk (motivationSeq.cyclicFactor i.1 5)
            (List.length_cyclicFactor motivationSeq
              (by rw [motivationSeq_length]; decide) i.1 5)) := by
  have h26_card :
      publishedMotivationDeck[26]'(by rw [publishedMotivationDeck_length]; decide) =
        ⟨.four, .diamonds⟩ := rfl
  have h26_win : motivationSeq.cyclicFactor 26 5 = [0, 1, 1, 1, 1] := by decide
  have h26_not :
      publishedMotivationDeck[26]'(by rw [publishedMotivationDeck_length]; decide) ∉
        motivationCribTable (DeBruijnVertex.mk (motivationSeq.cyclicFactor 26 5)
          (List.length_cyclicFactor motivationSeq
            (by rw [motivationSeq_length]; decide) 26 5)) := by
    decide
  have h38_card :
      publishedMotivationDeck[38]'(by rw [publishedMotivationDeck_length]; decide) =
        ⟨.four, .hearts⟩ := rfl
  have h38_win : motivationSeq.cyclicFactor 38 5 = [0, 1, 1, 0, 1] := by decide
  have h38_not :
      publishedMotivationDeck[38]'(by rw [publishedMotivationDeck_length]; decide) ∉
        motivationCribTable (DeBruijnVertex.mk (motivationSeq.cyclicFactor 38 5)
          (List.length_cyclicFactor motivationSeq
            (by rw [motivationSeq_length]; decide) 38 5)) := by
    decide
  refine ⟨h26_card, h26_win, h26_not, h38_card, h38_win, h38_not, ?_⟩
  intro h
  exact h26_not (h ⟨26, by decide⟩)

/-- Disproof of suit disambiguation for `publishedMotivationDeck`: indices `23` (`Q♥`) and `38`
(`4♥`) share both the 5-bit window `01101` and suit `hearts`, while indices `26` (`4♦`) and `41`
(`J♦`) share both the 5-bit window `01111` and suit `diamonds`. -/
theorem publishedMotivationDeck_not_suit_disambiguated :
    let i₁ : Fin 52 := ⟨23, by decide⟩
    let j₁ : Fin 52 := ⟨38, by decide⟩
    let i₂ : Fin 52 := ⟨26, by decide⟩
    let j₂ : Fin 52 := ⟨41, by decide⟩
    i₁ ≠ j₁ ∧
      publishedMotivationDeck[i₁.1]'(by rw [publishedMotivationDeck_length]; exact i₁.2) =
        ⟨.queen, .hearts⟩ ∧
      publishedMotivationDeck[j₁.1]'(by rw [publishedMotivationDeck_length]; exact j₁.2) =
        ⟨.four, .hearts⟩ ∧
      motivationSeq.cyclicFactor i₁.1 5 = motivationSeq.cyclicFactor j₁.1 5 ∧
      (publishedMotivationDeck[i₁.1]'(by rw [publishedMotivationDeck_length]; exact i₁.2)).suit =
        .hearts ∧
      (publishedMotivationDeck[j₁.1]'(by rw [publishedMotivationDeck_length]; exact j₁.2)).suit =
        .hearts ∧
      i₂ ≠ j₂ ∧
      publishedMotivationDeck[i₂.1]'(by rw [publishedMotivationDeck_length]; exact i₂.2) =
        ⟨.four, .diamonds⟩ ∧
      publishedMotivationDeck[j₂.1]'(by rw [publishedMotivationDeck_length]; exact j₂.2) =
        ⟨.jack, .diamonds⟩ ∧
      motivationSeq.cyclicFactor i₂.1 5 = motivationSeq.cyclicFactor j₂.1 5 ∧
      (publishedMotivationDeck[i₂.1]'(by rw [publishedMotivationDeck_length]; exact i₂.2)).suit =
        .diamonds ∧
      (publishedMotivationDeck[j₂.1]'(by rw [publishedMotivationDeck_length]; exact j₂.2)).suit =
        .diamonds ∧
      ¬ (∀ i j : Fin 52,
          motivationSeq.cyclicFactor i.1 5 = motivationSeq.cyclicFactor j.1 5 →
          (publishedMotivationDeck[i.1]'(by
              rw [publishedMotivationDeck_length]; exact i.2)).suit =
            (publishedMotivationDeck[j.1]'(by
              rw [publishedMotivationDeck_length]; exact j.2)).suit →
          i = j) := by
  have h1_win : motivationSeq.cyclicFactor 23 5 = motivationSeq.cyclicFactor 38 5 := by decide
  have h2_win : motivationSeq.cyclicFactor 26 5 = motivationSeq.cyclicFactor 41 5 := by decide
  refine ⟨by decide, rfl, rfl, h1_win, rfl, rfl, by decide, rfl, rfl, h2_win, rfl, rfl, ?_⟩
  intro h
  have heq : (⟨23, by decide⟩ : Fin 52) = ⟨38, by decide⟩ :=
    h ⟨23, by decide⟩ ⟨38, by decide⟩ h1_win rfl
  simp at heq

end PublishedDeck

/-! ### Repaired 52-card cyclic deck and trick correctness -/

section RepairedDeck

/-- The corrected 52-card cyclic deck obtained by swapping `4♦` (index `26`) and `4♥`
(index `38`) in `publishedMotivationDeck` so every cut position matches `motivationCribTable`. -/
def repairedMotivationDeck : List PlayingCard :=
  [ ⟨.ace, .hearts⟩, ⟨.seven, .hearts⟩, ⟨.three, .diamonds⟩, ⟨.queen, .diamonds⟩,
    ⟨.two, .diamonds⟩, ⟨.king, .spades⟩, ⟨.eight, .spades⟩, ⟨.ten, .spades⟩,
    ⟨.two, .hearts⟩, ⟨.seven, .clubs⟩, ⟨.king, .diamonds⟩, ⟨.three, .clubs⟩,
    ⟨.five, .diamonds⟩, ⟨.ten, .diamonds⟩, ⟨.six, .clubs⟩, ⟨.six, .hearts⟩,
    ⟨.eight, .diamonds⟩, ⟨.nine, .hearts⟩, ⟨.queen, .clubs⟩, ⟨.jack, .hearts⟩,
    ⟨.jack, .spades⟩, ⟨.five, .clubs⟩, ⟨.three, .hearts⟩, ⟨.queen, .hearts⟩,
    ⟨.ace, .clubs⟩, ⟨.two, .clubs⟩, ⟨.four, .hearts⟩, ⟨.five, .spades⟩,
    ⟨.nine, .spades⟩, ⟨.ten, .clubs⟩, ⟨.seven, .spades⟩, ⟨.four, .clubs⟩,
    ⟨.ace, .diamonds⟩, ⟨.seven, .diamonds⟩, ⟨.six, .diamonds⟩, ⟨.eight, .hearts⟩,
    ⟨.nine, .diamonds⟩, ⟨.queen, .spades⟩, ⟨.four, .diamonds⟩, ⟨.two, .spades⟩,
    ⟨.six, .spades⟩, ⟨.jack, .diamonds⟩, ⟨.nine, .clubs⟩, ⟨.king, .clubs⟩,
    ⟨.eight, .clubs⟩, ⟨.jack, .clubs⟩, ⟨.three, .spades⟩, ⟨.five, .hearts⟩,
    ⟨.ace, .spades⟩, ⟨.ten, .hearts⟩, ⟨.king, .hearts⟩, ⟨.four, .spades⟩ ]

/-- Definitional unfolding of `repairedMotivationDeck`. -/
theorem repairedMotivationDeck_def :
    repairedMotivationDeck =
      [ ⟨.ace, .hearts⟩, ⟨.seven, .hearts⟩, ⟨.three, .diamonds⟩, ⟨.queen, .diamonds⟩,
        ⟨.two, .diamonds⟩, ⟨.king, .spades⟩, ⟨.eight, .spades⟩, ⟨.ten, .spades⟩,
        ⟨.two, .hearts⟩, ⟨.seven, .clubs⟩, ⟨.king, .diamonds⟩, ⟨.three, .clubs⟩,
        ⟨.five, .diamonds⟩, ⟨.ten, .diamonds⟩, ⟨.six, .clubs⟩, ⟨.six, .hearts⟩,
        ⟨.eight, .diamonds⟩, ⟨.nine, .hearts⟩, ⟨.queen, .clubs⟩, ⟨.jack, .hearts⟩,
        ⟨.jack, .spades⟩, ⟨.five, .clubs⟩, ⟨.three, .hearts⟩, ⟨.queen, .hearts⟩,
        ⟨.ace, .clubs⟩, ⟨.two, .clubs⟩, ⟨.four, .hearts⟩, ⟨.five, .spades⟩,
        ⟨.nine, .spades⟩, ⟨.ten, .clubs⟩, ⟨.seven, .spades⟩, ⟨.four, .clubs⟩,
        ⟨.ace, .diamonds⟩, ⟨.seven, .diamonds⟩, ⟨.six, .diamonds⟩, ⟨.eight, .hearts⟩,
        ⟨.nine, .diamonds⟩, ⟨.queen, .spades⟩, ⟨.four, .diamonds⟩, ⟨.two, .spades⟩,
        ⟨.six, .spades⟩, ⟨.jack, .diamonds⟩, ⟨.nine, .clubs⟩, ⟨.king, .clubs⟩,
        ⟨.eight, .clubs⟩, ⟨.jack, .clubs⟩, ⟨.three, .spades⟩, ⟨.five, .hearts⟩,
        ⟨.ace, .spades⟩, ⟨.ten, .hearts⟩, ⟨.king, .hearts⟩, ⟨.four, .spades⟩ ] := rfl

/-- `repairedMotivationDeck` differs from `publishedMotivationDeck` solely by transposing `4♦`
and `4♥` at indices `26` and `38`. -/
theorem repairedMotivationDeck_eq_swap :
    repairedMotivationDeck =
      (publishedMotivationDeck.set 26 ⟨.four, .hearts⟩).set 38 ⟨.four, .diamonds⟩ := rfl

/-- `repairedMotivationDeck` has length `52`. -/
@[simp]
theorem repairedMotivationDeck_length : repairedMotivationDeck.length = 52 := rfl

/-- `repairedMotivationDeck` contains no duplicate cards. -/
theorem repairedMotivationDeck_nodup : repairedMotivationDeck.Nodup :=
  nodup_of_count_fin52 repairedMotivationDeck (by decide)

/-- The color-bit sequence of `repairedMotivationDeck` coincides with `motivationSeq`. -/
theorem repairedMotivationDeck_colorBits :
    repairedMotivationDeck.map PlayingCard.colorBit = motivationSeq := by
  decide

/-- Every card in `repairedMotivationDeck` belongs to the crib-table entry indexed by its
5-bit cyclic color window. -/
theorem repairedMotivationDeck_mem_cribTable (i : Fin 52) :
    repairedMotivationDeck[i.1]'(by rw [repairedMotivationDeck_length]; exact i.2) ∈
      motivationCribTable (DeBruijnVertex.mk (motivationSeq.cyclicFactor i.1 5)
        (List.length_cyclicFactor motivationSeq
          (by rw [motivationSeq_length]; decide) i.1 5)) := by
  revert i
  decide

/-- Given a 5-bit pattern `w` and the first spectator's suit `s`, any two cards in
`motivationCribTable w` of suit `s` are equal. -/
theorem repairedMotivationDeck_cribTable_disambiguate (w : DeBruijnVertex (Fin 2) 5) (s : Suit)
    {c₁ c₂ : PlayingCard} (hc₁ : c₁ ∈ motivationCribTable w) (hc₂ : c₂ ∈ motivationCribTable w)
    (hs₁ : c₁.suit = s) (hs₂ : c₂.suit = s) : c₁ = c₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
  have hnd := motivationCribTable_nodup_suit w
  have heq_suit :
      ((motivationCribTable w).map PlayingCard.suit)[i]'(by simpa using hi) =
        ((motivationCribTable w).map PlayingCard.suit)[j]'(by simpa using hj) := by
    simpa only [List.getElem_map] using hs₁.trans hs₂.symm
  have hij : i = j := congrArg Fin.val ((List.Nodup.get_inj_iff hnd).mp heq_suit)
  subst hij
  rfl

/-- Under `repairedMotivationDeck`, the 5-bit cyclic color window together with the first
spectator's suit uniquely determines the cut index `i : Fin 52` and hence all 5 dealt cards
`(i + t) % 52`. -/
theorem repairedMotivationDeck_uniquely_identifies_five_cards {i j : Fin 52}
    (hw : motivationSeq.cyclicFactor i.1 5 = motivationSeq.cyclicFactor j.1 5)
    (hs :
      (repairedMotivationDeck[i.1]'(by rw [repairedMotivationDeck_length]; exact i.2)).suit =
        (repairedMotivationDeck[j.1]'(by rw [repairedMotivationDeck_length]; exact j.2)).suit) :
    i = j ∧ ∀ t : Fin 5,
      repairedMotivationDeck[(i.1 + t.1) % 52]'(by
        rw [repairedMotivationDeck_length]; exact Nat.mod_lt _ (by decide)) =
      repairedMotivationDeck[(j.1 + t.1) % 52]'(by
        rw [repairedMotivationDeck_length]; exact Nat.mod_lt _ (by decide)) := by
  let wi : DeBruijnVertex (Fin 2) 5 :=
    DeBruijnVertex.mk (motivationSeq.cyclicFactor i.1 5)
      (List.length_cyclicFactor motivationSeq (by rw [motivationSeq_length]; decide) i.1 5)
  let wj : DeBruijnVertex (Fin 2) 5 :=
    DeBruijnVertex.mk (motivationSeq.cyclicFactor j.1 5)
      (List.length_cyclicFactor motivationSeq (by rw [motivationSeq_length]; decide) j.1 5)
  have hwij : wi = wj := DeBruijnVertex.ext hw
  have hci :
      repairedMotivationDeck[i.1]'(by rw [repairedMotivationDeck_length]; exact i.2) ∈
        motivationCribTable wi :=
    repairedMotivationDeck_mem_cribTable i
  have hcj :
      repairedMotivationDeck[j.1]'(by rw [repairedMotivationDeck_length]; exact j.2) ∈
        motivationCribTable wi := by
    simpa only [hwij] using repairedMotivationDeck_mem_cribTable j
  have hcard :
      repairedMotivationDeck[i.1]'(by rw [repairedMotivationDeck_length]; exact i.2) =
        repairedMotivationDeck[j.1]'(by rw [repairedMotivationDeck_length]; exact j.2) :=
    repairedMotivationDeck_cribTable_disambiguate wi
      (repairedMotivationDeck[i.1]'(by rw [repairedMotivationDeck_length]; exact i.2)).suit
      hci hcj rfl hs.symm
  have hij_nat : i.1 = j.1 :=
    congrArg Fin.val ((List.Nodup.get_inj_iff repairedMotivationDeck_nodup).mp hcard)
  have hij : i = j := Fin.ext hij_nat
  refine ⟨hij, fun t ↦ ?_⟩
  subst hij
  rfl

end RepairedDeck

end Papers.arxiv_2201_11863
