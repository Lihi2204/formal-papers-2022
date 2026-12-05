module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Frank Drewes, "Optimal
   Strategies for Static Black-Peg AB Game With Two and Three Pegs", arXiv:2210.04652 (v1),
   https://arxiv.org/abs/2210.04652v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2210_04652.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three-Peg Strategy Construction and Feasibility

This file formalizes the strategy constructions, structural observations, column-removal
sub-strategy analysis, counterexamples, and the general feasibility theorem for the Static
Black-Peg AB Game with `p = 3` pegs under standard Lean axioms.

For `p = 3` and `c = 3`, no feasible `4`-strategy exists; we formalize the `4`-question (`5`-step)
strategy `strategyThreePegsThreeColors` and prove both its feasibility and its optimality
(`optimalStrategyNum 3 3 = 5`) by decomposing `Codeword 3 3` into its alternating and odd cosets.

For every `c ≥ 4`, writing `c = 6 * s + t` with `s = (c - 4) / 6` and
`t = 4 + (c - 4) % 6 ∈ {4, 5, 6, 7, 8, 9}`, the canonical strategy `strategyThreePegs c` consists
of the base strategy `baseThreePegs4`–`baseThreePegs9` embedded into `Fin c` followed by `s`
color-shifted copies of the `9`-question `6`-color block `iterBlockThreePegs`. It has length
`⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1`, hence is a `⌊(3 * (c : ℚ) - 1) / 2⌋₊`-strategy, and is feasible
for all `c ≥ 4`.

## Main declarations

* `Papers.arxiv_2210_04652.strategyThreePegsThreeColors`,
  `Papers.arxiv_2210_04652.isFeasible_strategyThreePegsThreeColors`,
  `Papers.arxiv_2210_04652.isOptimal_strategyThreePegsThreeColors`,
  `Papers.arxiv_2210_04652.optimalStrategyNum_three_three`: optimal `5`-strategy for `p = 3`,
  `c = 3` and proof that no feasible `4`-strategy exists.
* `Papers.arxiv_2210_04652.baseThreePegs4`–`Papers.arxiv_2210_04652.baseThreePegs9`: explicit
  feasible base strategies for `p = 3` and `4 ≤ c ≤ 9`.
* `Papers.arxiv_2210_04652.iterBlockThreePegs`,
  `Papers.arxiv_2210_04652.isFeasible_iterBlockThreePegs`,
  `Papers.arxiv_2210_04652.not_isOptimal_iterBlockThreePegs`: the `9`-question `6`-color
  iterated block strategy, its feasibility, and its non-optimality.
* `Papers.arxiv_2210_04652.strategyThreePegs`,
  `Papers.arxiv_2210_04652.nodup_strategyThreePegs`,
  `Papers.arxiv_2210_04652.length_strategyThreePegs`,
  `Papers.arxiv_2210_04652.isKPlusOneStrategy_strategyThreePegs`: general `3`-peg strategy for
  all `c ≥ 4`, length formula, and `+ 6` block recursion.
* `Papers.arxiv_2210_04652.strategyNum_even_add_two`,
  `Papers.arxiv_2210_04652.strategyNum_odd_add_one`: comparison with the `⌊3c / 2⌋ + 1` strategy
  count for Static Black-Peg Mastermind for even and odd `c`.
* `Papers.arxiv_2210_04652.iterBlockThreePegs_typed_questions`,
  `Papers.arxiv_2210_04652.iterBlockThreePegs_exists_neighboring`,
  `Papers.arxiv_2210_04652.iterBlockThreePegs_not_doubleNeighboring`,
  `Papers.arxiv_2210_04652.missingColors_iterBlockThreePegs`,
  `Papers.arxiv_2210_04652.iterSubBlock`: structural properties of the `9`-question block.
* `Papers.arxiv_2210_04652.dropPegCodeword`, `Papers.arxiv_2210_04652.dropPegStrategy`:
  column-removal projection to `2`-peg strategies and feasibility on all six base tables.
* `Papers.arxiv_2210_04652.exampleFourColors`, `Papers.arxiv_2210_04652.exampleTenColors`,
  `Papers.arxiv_2210_04652.not_isFeasible_exampleTenColors`: feasible `4`-color strategy whose
  first-two-column projection is infeasible and yields an infeasible `10`-color extension.
* `Papers.arxiv_2210_04652.isFeasible_strategyThreePegs`: feasibility of `strategyThreePegs c`
  for all `c ≥ 4`.

## Source correspondence

* Section 4.1 (`\label{ssec-three-pegs-strat}`, lines 1159–1194, Table 3 `\label{tab31}`):
  `strategyThreePegsThreeColors`, `not_exists_isFeasible_threePegs_threeColors_kThree`,
  `isOptimal_strategyThreePegsThreeColors`, `optimalStrategyNum_three_three`.
* Section 4.1, Table 4 (`\label{tab3}`, `\label{tab3a}`–`\label{tab3f}`, lines 1196–1409):
  `baseThreePegs4`–`baseThreePegs9`, `strategyThreePegs_four`–`strategyThreePegs_nine`.
* Section 4.1, Table 5 (`\label{tab36}`, lines 1419–1458): `iterBlockThreePegs`,
  `isFeasible_iterBlockThreePegs`, `not_isOptimal_iterBlockThreePegs`.
* Section 4.1, lines 1460–1888, Table 6 (`\label{tab31015}`, `\label{tabb3a}`–`\label{tabb3f}`),
  and feasibility part of Theorem 2: `strategyThreePegs`,
  `strategyThreePegs_add_six`, `strategyThreePegs_ten`–`strategyThreePegs_fifteen`,
  `length_strategyThreePegs`, `isKPlusOneStrategy_strategyThreePegs`,
  `isFeasible_strategyThreePegs`.
* Section 4.1, Remark 3 (lines 1890–1905): `strategyNum_even_add_two`, `strategyNum_odd_add_one`,
  `length_strategyThreePegs_even_add_two`, `length_strategyThreePegs_odd_add_one`.
* Section 4.2, Observation 2 (`\label{obs2}`, lines 1913–1933):
  `iterBlockThreePegs_typed_questions`, `iterBlockThreePegs_exists_neighboring`,
  `iterBlockThreePegs_not_doubleNeighboring`, `missingColors_iterBlockThreePegs`,
  `iterBlockThreePegs_eq_append_subBlocks`, `iterSubBlock_structure`,
  `iterSubBlock_neighboring`, `iterSubBlock_not_neighboring_outside`.
* Section 4.2, Observation 3 (`\label{obs3}`, lines 1935–1939):
  `card_missingColors_baseThreePegs4`–`card_missingColors_baseThreePegs9`.
* Section 4.2, lines 2043–2169 and Table 7:
  `dropPegCodeword`, `dropPegStrategy`,
  `isFeasible_dropPegStrategy_baseThreePegs4`–`isFeasible_dropPegStrategy_baseThreePegs9`,
  `exampleFourColors`, `isFeasible_exampleFourColors`,
  `not_isFeasible_dropPegStrategy_two_exampleFourColors`, `exampleTenColors`,
  `not_isFeasible_exampleTenColors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04652

/-! ### Bounded List Quantifier and Coordinate Decoder Helpers -/

private lemma forall_mem_of_all {α : Type*} {L : List α} {P : α → Prop} [DecidablePred P]
    (h : (L.all fun x ↦ decide (P x)) = true) : ∀ x ∈ L, P x :=
  fun x hx ↦ of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma forall₂_mem_of_all {α β : Type*} {L₁ : List α} {L₂ : List β}
    {P : α → β → Prop} [∀ a b, Decidable (P a b)]
    (h : (L₁.all fun x ↦ L₂.all fun y ↦ decide (P x y)) = true) :
    ∀ x ∈ L₁, ∀ y ∈ L₂, P x y :=
  fun x hx y hy ↦ of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy)

private def strategyCoords2 {c : ℕ} (S : Strategy 2 c) : List (ℕ × ℕ) :=
  S.map fun q ↦ ((q 0 : ℕ), (q 1 : ℕ))

private def evalCoords2 (qs : List (ℕ × ℕ)) (a b : ℕ) : List ℕ :=
  qs.map fun q ↦ (if q.1 = a then 1 else 0) + (if q.2 = b then 1 else 0)

private lemma answerProfile_eq_evalCoords2 {c : ℕ} (S : Strategy 2 c) (s : Codeword 2 c) :
    answerProfile S s = evalCoords2 (strategyCoords2 S) (s 0) (s 1) := by
  induction S with
  | nil => rfl
  | cons q tl ih =>
    rw [answerProfile_cons, ih]
    simp [strategyCoords2, evalCoords2, blackPegs_two, Fin.ext_iff]

private def matchesCoords2 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → Bool
  | [], [], _, _ => true
  | q :: qs, r :: rs, a, b =>
    (((if q.1 == a then 1 else 0) + (if q.2 == b then 1 else 0)) == r) &&
      matchesCoords2 qs rs a b
  | _, _, _, _ => false

private def findPairAux (c : ℕ) (qs : List (ℕ × ℕ)) (ans : List ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | a :: as =>
    match (List.range c).findSome? fun b ↦
      if a == b then none
      else if matchesCoords2 qs ans a b then some (a, b) else none with
    | some pr => pr
    | none => findPairAux c qs ans as

private def decodeCoords2 (c : ℕ) (qs : List (ℕ × ℕ)) (ans : List ℕ) : ℕ × ℕ :=
  findPairAux c qs ans (List.range c)

private lemma isFeasible_of_decodeCoords2 {c : ℕ} (S : Strategy 2 c)
    (hdec : ∀ a : Fin c, ∀ b : Fin c, a ≠ b →
      decodeCoords2 c (strategyCoords2 S) (evalCoords2 (strategyCoords2 S) a b) =
        ((a : ℕ), (b : ℕ))) :
    IsFeasible S := by
  rw [isFeasible_def]
  intro s₁ s₂ heq
  rw [answerProfile_eq_evalCoords2, answerProfile_eq_evalCoords2] at heq
  have h1 := hdec (s₁ 0) (s₁ 1) (s₁.injective.ne (by decide))
  have h2 := hdec (s₂ 0) (s₂ 1) (s₂.injective.ne (by decide))
  rw [heq] at h1
  rcases Prod.mk.inj (h1.symm.trans h2) with ⟨ha, hb⟩
  exact codeword2_ext (Fin.ext ha) (Fin.ext hb)

private def strategyCoords3 {c : ℕ} (S : Strategy 3 c) : List (ℕ × ℕ × ℕ) :=
  S.map fun q ↦ ((q 0 : ℕ), (q 1 : ℕ), (q 2 : ℕ))

private def evalCoords3 (qs : List (ℕ × ℕ × ℕ)) (a b d : ℕ) : List ℕ :=
  qs.map fun q ↦
    (if q.1 == a then 1 else 0) + (if q.2.1 == b then 1 else 0) + (if q.2.2 == d then 1 else 0)

private lemma answerProfile_eq_evalCoords3 {c : ℕ} (S : Strategy 3 c) (s : Codeword 3 c) :
    answerProfile S s = evalCoords3 (strategyCoords3 S) (s 0) (s 1) (s 2) := by
  induction S with
  | nil => rfl
  | cons q tl ih =>
    rw [answerProfile_cons, ih]
    simp [strategyCoords3, evalCoords3, blackPegs_three, beq_iff_eq, Fin.ext_iff]

private def matchesCoords3 : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], _, _, _ => true
  | q :: qs, r :: rs, a, b, d =>
    (((if q.1 == a then 1 else 0) + (if q.2.1 == b then 1 else 0) +
      (if q.2.2 == d then 1 else 0)) == r) && matchesCoords3 qs rs a b d
  | _, _, _, _, _ => false

private def findD (qs : List (ℕ × ℕ × ℕ)) (ans : List ℕ) (a b : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => none
  | d + 1 =>
    if a != d && b != d && matchesCoords3 qs ans a b d then some (a, b, d)
    else findD qs ans a b d

private def abCompatible : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → Bool
  | [], [], _, _ => true
  | q :: qs, r :: rs, a, b =>
    let ab := (if q.1 == a then 1 else 0) + (if q.2.1 == b then 1 else 0)
    Nat.ble ab r && Nat.ble r (ab + 1) && abCompatible qs rs a b
  | _, _, _, _ => false

private def findBD (c : ℕ) (qs : List (ℕ × ℕ × ℕ)) (ans : List ℕ) (a : ℕ) :
    ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => none
  | b + 1 =>
    if a == b || !(abCompatible qs ans a b) then findBD c qs ans a b
    else match findD qs ans a b c with
      | some tr => some tr
      | none => findBD c qs ans a b

private def decodeCoords3 (c : ℕ) (qs : List (ℕ × ℕ × ℕ)) (ans : List ℕ) : ℕ × ℕ × ℕ :=
  let rec go : ℕ → ℕ × ℕ × ℕ
    | 0 => (0, 0, 0)
    | a + 1 =>
      match findBD c qs ans a c with
      | some tr => tr
      | none => go a
  go c

private def checkRow3 (c : ℕ) (qs : List (ℕ × ℕ × ℕ)) (a : ℕ) : Bool :=
  (List.range c).all fun b ↦
    (List.range c).all fun d ↦
      (a == b) || (a == d) || (b == d) ||
        (decodeCoords3 c qs (evalCoords3 qs a b d) == (a, b, d))

private lemma isFeasible_of_checkRow3 {c : ℕ} (S : Strategy 3 c)
    (qs : List (ℕ × ℕ × ℕ)) (hqs : strategyCoords3 S = qs)
    (hrows : ∀ a : Fin c, checkRow3 c qs a.1 = true) :
    IsFeasible S := by
  have hdec : ∀ a b d : Fin c, a ≠ b → a ≠ d → b ≠ d →
      decodeCoords3 c qs (evalCoords3 qs a b d) = ((a : ℕ), (b : ℕ), (d : ℕ)) := by
    intro a b d hab had hbd
    have hb := List.all_eq_true.mp (hrows a) b.1 (List.mem_range.mpr b.isLt)
    have hd := List.all_eq_true.mp hb d.1 (List.mem_range.mpr d.isLt)
    have hab' : (a.1 == b.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hab)
    have had' : (a.1 == d.1) = false := beq_false_of_ne (Fin.val_ne_of_ne had)
    have hbd' : (b.1 == d.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hbd)
    simp only [hab', had', hbd', Bool.false_or, beq_iff_eq] at hd
    exact hd
  rw [isFeasible_def]
  intro s₁ s₂ heq
  rw [answerProfile_eq_evalCoords3, answerProfile_eq_evalCoords3, hqs] at heq
  have h1 := hdec (s₁ 0) (s₁ 1) (s₁ 2)
    (s₁.injective.ne (by decide)) (s₁.injective.ne (by decide)) (s₁.injective.ne (by decide))
  have h2 := hdec (s₂ 0) (s₂ 1) (s₂ 2)
    (s₂.injective.ne (by decide)) (s₂.injective.ne (by decide)) (s₂.injective.ne (by decide))
  rw [heq] at h1
  rcases Prod.mk.inj (h1.symm.trans h2) with ⟨ha, hbd⟩
  rcases Prod.mk.inj hbd with ⟨hb, hd⟩
  exact codeword3_ext (Fin.ext ha) (Fin.ext hb) (Fin.ext hd)

/-! ### Three Pegs and Three Colors (`p = 3, c = 3, k = 4`) -/

/-- Explicit `4`-question (`5`-step) strategy for `p = 3` pegs and `c = 3` colors:
`[(0 | 1 | 2), (0 | 2 | 1), (1 | 0 | 2), (1 | 2 | 0)]`. -/
@[expose] def strategyThreePegsThreeColors : Strategy 3 3 :=
  [codeword3 0 1 2 (by decide) (by decide) (by decide),
   codeword3 0 2 1 (by decide) (by decide) (by decide),
   codeword3 1 0 2 (by decide) (by decide) (by decide),
   codeword3 1 2 0 (by decide) (by decide) (by decide)]

@[simp] lemma length_strategyThreePegsThreeColors : strategyThreePegsThreeColors.length = 4 := rfl

lemma isKPlusOneStrategy_strategyThreePegsThreeColors :
    IsKPlusOneStrategy 4 strategyThreePegsThreeColors := rfl

lemma nodup_strategyThreePegsThreeColors : strategyThreePegsThreeColors.Nodup := by decide

/-- The `4`-question strategy `strategyThreePegsThreeColors` is feasible for `p = 3, c = 3`. -/
theorem isFeasible_strategyThreePegsThreeColors : IsFeasible strategyThreePegsThreeColors := by
  apply isFeasible_of_checkRow3 _ [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0)] rfl
  intro a
  fin_cases a <;> decide

private def evenCosetList : Strategy 3 3 :=
  [codeword3 0 1 2 (by decide) (by decide) (by decide),
   codeword3 1 2 0 (by decide) (by decide) (by decide),
   codeword3 2 0 1 (by decide) (by decide) (by decide)]

private def oddCosetList : Strategy 3 3 :=
  [codeword3 0 2 1 (by decide) (by decide) (by decide),
   codeword3 1 0 2 (by decide) (by decide) (by decide),
   codeword3 2 1 0 (by decide) (by decide) (by decide)]

private def evenCosetThree : Finset (Codeword 3 3) := evenCosetList.toFinset

private def oddCosetThree : Finset (Codeword 3 3) := oddCosetList.toFinset

private lemma mem_evenCosetThree_or_oddCosetThree (q : Codeword 3 3) :
    q ∈ evenCosetThree ∨ q ∈ oddCosetThree := by
  rw [evenCosetThree, oddCosetThree, List.mem_toFinset, List.mem_toFinset]
  have h01 : q 0 ≠ q 1 := q.injective.ne (by decide)
  have h02 : q 0 ≠ q 2 := q.injective.ne (by decide)
  have h12 : q 1 ≠ q 2 := q.injective.ne (by decide)
  suffices codeword3 (q 0) (q 1) (q 2) h01 h02 h12 ∈ evenCosetList ∨
      codeword3 (q 0) (q 1) (q 2) h01 h02 h12 ∈ oddCosetList by
    have hq : codeword3 (q 0) (q 1) (q 2) h01 h02 h12 = q := codeword3_ext rfl rfl rfl
    rwa [hq] at this
  revert h01 h02 h12
  generalize q 0 = a, q 1 = b, q 2 = d
  revert a b d
  decide

private lemma disjoint_evenCosetThree_oddCosetThree :
    Disjoint evenCosetThree oddCosetThree := by decide

private lemma blackPegs_evenCosetThree_oddCosetThree {q s : Codeword 3 3}
    (hq : q ∈ evenCosetThree) (hs : s ∈ oddCosetThree) :
    blackPegs q s = 1 :=
  forall₂_mem_of_all (L₁ := evenCosetList) (L₂ := oddCosetList)
    (P := fun q s ↦ blackPegs q s = 1) (by decide)
    q (List.mem_toFinset.mp hq) s (List.mem_toFinset.mp hs)

private lemma blackPegs_evenCosetThree_self {q s : Codeword 3 3}
    (hq : q ∈ evenCosetThree) (hs : s ∈ evenCosetThree) (hne : q ≠ s) :
    blackPegs q s = 0 :=
  forall₂_mem_of_all (L₁ := evenCosetList) (L₂ := evenCosetList)
    (P := fun q s ↦ q ≠ s → blackPegs q s = 0) (by decide)
    q (List.mem_toFinset.mp hq) s (List.mem_toFinset.mp hs) hne

private lemma blackPegs_oddCosetThree_self {q s : Codeword 3 3}
    (hq : q ∈ oddCosetThree) (hs : s ∈ oddCosetThree) (hne : q ≠ s) :
    blackPegs q s = 0 :=
  forall₂_mem_of_all (L₁ := oddCosetList) (L₂ := oddCosetList)
    (P := fun q s ↦ q ≠ s → blackPegs q s = 0) (by decide)
    q (List.mem_toFinset.mp hq) s (List.mem_toFinset.mp hs) hne

private lemma two_le_inter_coset_of_isFeasible {S : Strategy 3 3} (hS : IsFeasible S)
    {C D : Finset (Codeword 3 3)} (hcard : C.card = 3)
    (hpart : ∀ q : Codeword 3 3, q ∈ C ∨ q ∈ D)
    (hself : ∀ q ∈ C, ∀ s ∈ C, q ≠ s → blackPegs q s = 0)
    (hcross : ∀ q ∈ D, ∀ s ∈ C, blackPegs q s = 1) :
    2 ≤ (S.toFinset ∩ C).card := by
  by_contra hlt
  have hle1 : (S.toFinset ∩ C).card ≤ 1 := by omega
  have hsdiff : 1 < (C \ (S.toFinset ∩ C)).card := by
    have hsub : S.toFinset ∩ C ⊆ C := Finset.inter_subset_right
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hsdiff
  simp only [Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset, not_and] at hs₁ hs₂
  have hs₁not : s₁ ∉ S := fun hm ↦ hs₁.2 hm hs₁.1
  have hs₂not : s₂ ∉ S := fun hm ↦ hs₂.2 hm hs₂.1
  refine not_isFeasible_of_ne_of_blackPegs_eq hne ?_ hS
  intro q hq
  rcases hpart q with hqC | hqD
  · rw [hself q hqC s₁ hs₁.1 (fun heq ↦ hs₁not (heq ▸ hq)),
      hself q hqC s₂ hs₂.1 (fun heq ↦ hs₂not (heq ▸ hq))]
  · rw [hcross q hqD s₁ hs₁.1, hcross q hqD s₂ hs₂.1]

/-- Every feasible strategy for `p = 3` pegs and `c = 3` colors has at least `4` main questions. -/
theorem length_ge_four_of_isFeasible_threePegs_threeColors {S : Strategy 3 3}
    (hS : IsFeasible S) : 4 ≤ S.length := by
  have heven : 2 ≤ (S.toFinset ∩ evenCosetThree).card :=
    two_le_inter_coset_of_isFeasible hS (by decide) mem_evenCosetThree_or_oddCosetThree
      (fun _ hq _ hs hne ↦ blackPegs_evenCosetThree_self hq hs hne)
      (fun q hq s hs ↦ by rw [blackPegs_comm]; exact blackPegs_evenCosetThree_oddCosetThree hs hq)
  have hodd : 2 ≤ (S.toFinset ∩ oddCosetThree).card :=
    two_le_inter_coset_of_isFeasible hS (by decide)
      (fun q ↦ (mem_evenCosetThree_or_oddCosetThree q).symm)
      (fun _ hq _ hs hne ↦ blackPegs_oddCosetThree_self hq hs hne)
      (fun _ hq _ hs ↦ blackPegs_evenCosetThree_oddCosetThree hq hs)
  have hdisj : Disjoint (S.toFinset ∩ evenCosetThree) (S.toFinset ∩ oddCosetThree) :=
    disjoint_evenCosetThree_oddCosetThree.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (S.toFinset ∩ evenCosetThree) ∪ (S.toFinset ∩ oddCosetThree) ⊆ S.toFinset :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le
    ((Finset.card_le_card hunion).trans (List.toFinset_card_le S))
  omega

/-- For `p = 3` pegs and `c = 3` colors, no feasible `4`-strategy (`3` main questions) exists. -/
theorem not_exists_isFeasible_threePegs_threeColors_kThree :
    ¬ ∃ S : Strategy 3 3, IsFeasible S ∧ IsKPlusOneStrategy 3 S := by
  rintro ⟨S, hS, hk⟩
  have hge := length_ge_four_of_isFeasible_threePegs_threeColors hS
  rw [isKPlusOneStrategy_iff] at hk
  omega

/-- The `4`-question strategy `strategyThreePegsThreeColors` is optimal for `p = 3, c = 3`. -/
theorem isOptimal_strategyThreePegsThreeColors : IsOptimal strategyThreePegsThreeColors :=
  isOptimal_iff.mpr ⟨isFeasible_strategyThreePegsThreeColors,
    fun _ hS' ↦ length_ge_four_of_isFeasible_threePegs_threeColors hS'⟩

/-- The optimal strategy number for `p = 3` pegs and `c = 3` colors is `s(3, 3) = 5`. -/
theorem optimalStrategyNum_three_three : optimalStrategyNum 3 3 = 5 := by
  rw [optimalStrategyNum_eq_of_isOptimal isOptimal_strategyThreePegsThreeColors,
    length_strategyThreePegsThreeColors]

/-! ### Base Strategies (`4 ≤ c ≤ 9`) and the `9`-Question Iterated Block -/

/-- Base `4`-question (`5`-step) strategy for `p = 3` pegs and `c = 4` colors. -/
@[expose] def baseThreePegs4 : Strategy 3 4 :=
  [codeword3 0 1 2 (by decide) (by decide) (by decide),
   codeword3 0 2 3 (by decide) (by decide) (by decide),
   codeword3 2 1 3 (by decide) (by decide) (by decide),
   codeword3 1 3 0 (by decide) (by decide) (by decide)]

/-- Base `6`-question (`7`-step) strategy for `p = 3` pegs and `c = 5` colors. -/
@[expose] def baseThreePegs5 : Strategy 3 5 :=
  [codeword3 0 2 3 (by decide) (by decide) (by decide),
   codeword3 1 2 3 (by decide) (by decide) (by decide),
   codeword3 2 0 4 (by decide) (by decide) (by decide),
   codeword3 3 1 4 (by decide) (by decide) (by decide),
   codeword3 2 4 0 (by decide) (by decide) (by decide),
   codeword3 3 4 2 (by decide) (by decide) (by decide)]

/-- Base `7`-question (`8`-step) strategy for `p = 3` pegs and `c = 6` colors. -/
@[expose] def baseThreePegs6 : Strategy 3 6 :=
  [codeword3 0 1 2 (by decide) (by decide) (by decide),
   codeword3 0 2 1 (by decide) (by decide) (by decide),
   codeword3 1 0 2 (by decide) (by decide) (by decide),
   codeword3 1 3 0 (by decide) (by decide) (by decide),
   codeword3 2 4 1 (by decide) (by decide) (by decide),
   codeword3 4 3 5 (by decide) (by decide) (by decide),
   codeword3 5 4 3 (by decide) (by decide) (by decide)]

/-- Base `9`-question (`10`-step) strategy for `p = 3` pegs and `c = 7` colors. -/
@[expose] def baseThreePegs7 : Strategy 3 7 :=
  [codeword3 0 1 6 (by decide) (by decide) (by decide),
   codeword3 3 0 6 (by decide) (by decide) (by decide),
   codeword3 1 6 4 (by decide) (by decide) (by decide),
   codeword3 4 6 3 (by decide) (by decide) (by decide),
   codeword3 6 2 1 (by decide) (by decide) (by decide),
   codeword3 6 3 2 (by decide) (by decide) (by decide),
   codeword3 5 4 0 (by decide) (by decide) (by decide),
   codeword3 2 5 0 (by decide) (by decide) (by decide),
   codeword3 2 4 5 (by decide) (by decide) (by decide)]

/-- Base `10`-question (`11`-step) strategy for `p = 3` pegs and `c = 8` colors. -/
@[expose] def baseThreePegs8 : Strategy 3 8 :=
  [codeword3 5 4 3 (by decide) (by decide) (by decide),
   codeword3 2 0 4 (by decide) (by decide) (by decide),
   codeword3 6 5 3 (by decide) (by decide) (by decide),
   codeword3 7 1 5 (by decide) (by decide) (by decide),
   codeword3 1 3 5 (by decide) (by decide) (by decide),
   codeword3 1 6 4 (by decide) (by decide) (by decide),
   codeword3 3 0 2 (by decide) (by decide) (by decide),
   codeword3 7 4 1 (by decide) (by decide) (by decide),
   codeword3 0 5 6 (by decide) (by decide) (by decide),
   codeword3 3 2 7 (by decide) (by decide) (by decide)]

/-- Base `12`-question (`13`-step) strategy for `p = 3` pegs and `c = 9` colors. -/
@[expose] def baseThreePegs9 : Strategy 3 9 :=
  [codeword3 2 0 3 (by decide) (by decide) (by decide),
   codeword3 1 0 2 (by decide) (by decide) (by decide),
   codeword3 3 1 2 (by decide) (by decide) (by decide),
   codeword3 0 1 3 (by decide) (by decide) (by decide),
   codeword3 4 6 7 (by decide) (by decide) (by decide),
   codeword3 4 5 6 (by decide) (by decide) (by decide),
   codeword3 5 7 6 (by decide) (by decide) (by decide),
   codeword3 6 4 7 (by decide) (by decide) (by decide),
   codeword3 6 2 0 (by decide) (by decide) (by decide),
   codeword3 6 2 4 (by decide) (by decide) (by decide),
   codeword3 7 8 1 (by decide) (by decide) (by decide),
   codeword3 7 3 8 (by decide) (by decide) (by decide)]

@[simp] lemma length_baseThreePegs4 : baseThreePegs4.length = 4 := rfl
@[simp] lemma length_baseThreePegs5 : baseThreePegs5.length = 6 := rfl
@[simp] lemma length_baseThreePegs6 : baseThreePegs6.length = 7 := rfl
@[simp] lemma length_baseThreePegs7 : baseThreePegs7.length = 9 := rfl
@[simp] lemma length_baseThreePegs8 : baseThreePegs8.length = 10 := rfl
@[simp] lemma length_baseThreePegs9 : baseThreePegs9.length = 12 := rfl

lemma nodup_baseThreePegs4 : baseThreePegs4.Nodup := by decide
lemma nodup_baseThreePegs5 : baseThreePegs5.Nodup := by decide
lemma nodup_baseThreePegs6 : baseThreePegs6.Nodup := by decide
lemma nodup_baseThreePegs7 : baseThreePegs7.Nodup := by decide
lemma nodup_baseThreePegs8 : baseThreePegs8.Nodup := by decide
lemma nodup_baseThreePegs9 : baseThreePegs9.Nodup := by decide

/-- Feasibility of the base `4`-color strategy `baseThreePegs4`. -/
theorem isFeasible_baseThreePegs4 : IsFeasible baseThreePegs4 := by
  apply isFeasible_of_checkRow3 _ [(0, 1, 2), (0, 2, 3), (2, 1, 3), (1, 3, 0)] rfl
  intro a; fin_cases a <;> decide

/-- Feasibility of the base `5`-color strategy `baseThreePegs5`. -/
theorem isFeasible_baseThreePegs5 : IsFeasible baseThreePegs5 := by
  apply isFeasible_of_checkRow3 _
    [(0, 2, 3), (1, 2, 3), (2, 0, 4), (3, 1, 4), (2, 4, 0), (3, 4, 2)] rfl
  intro a; fin_cases a <;> decide

/-- Feasibility of the base `6`-color strategy `baseThreePegs6`. -/
theorem isFeasible_baseThreePegs6 : IsFeasible baseThreePegs6 := by
  apply isFeasible_of_checkRow3 _
    [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 3, 0), (2, 4, 1), (4, 3, 5), (5, 4, 3)] rfl
  intro a; fin_cases a <;> decide

/-- Feasibility of the base `7`-color strategy `baseThreePegs7`. -/
theorem isFeasible_baseThreePegs7 : IsFeasible baseThreePegs7 := by
  apply isFeasible_of_checkRow3 _
    [(0, 1, 6), (3, 0, 6), (1, 6, 4), (4, 6, 3), (6, 2, 1), (6, 3, 2), (5, 4, 0), (2, 5, 0),
     (2, 4, 5)] rfl
  intro a; fin_cases a <;> decide

private def coordsBase8 : List (ℕ × ℕ × ℕ) :=
  [(5, 4, 3), (2, 0, 4), (6, 5, 3), (7, 1, 5), (1, 3, 5), (1, 6, 4), (3, 0, 2), (7, 4, 1),
   (0, 5, 6), (3, 2, 7)]

private lemma checkRow3_base8_low :
    checkRow3 8 coordsBase8 0 = true ∧ checkRow3 8 coordsBase8 1 = true ∧
      checkRow3 8 coordsBase8 2 = true ∧ checkRow3 8 coordsBase8 3 = true :=
  ⟨by decide, by decide, by decide, by decide⟩

private lemma checkRow3_base8_high :
    checkRow3 8 coordsBase8 4 = true ∧ checkRow3 8 coordsBase8 5 = true ∧
      checkRow3 8 coordsBase8 6 = true ∧ checkRow3 8 coordsBase8 7 = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Feasibility of the base `8`-color strategy `baseThreePegs8`. -/
theorem isFeasible_baseThreePegs8 : IsFeasible baseThreePegs8 := by
  apply isFeasible_of_checkRow3 _ coordsBase8 rfl
  have hlow := checkRow3_base8_low
  have hhigh := checkRow3_base8_high
  intro a; fin_cases a <;> simp_all

private def coordsBase9 : List (ℕ × ℕ × ℕ) :=
  [(2, 0, 3), (1, 0, 2), (3, 1, 2), (0, 1, 3), (4, 6, 7), (4, 5, 6), (5, 7, 6), (6, 4, 7),
   (6, 2, 0), (6, 2, 4), (7, 8, 1), (7, 3, 8)]

private lemma checkRow3_base9_0 :
    checkRow3 9 coordsBase9 0 = true ∧ checkRow3 9 coordsBase9 1 = true ∧
      checkRow3 9 coordsBase9 2 = true :=
  ⟨by decide, by decide, by decide⟩

private lemma checkRow3_base9_1 :
    checkRow3 9 coordsBase9 3 = true ∧ checkRow3 9 coordsBase9 4 = true ∧
      checkRow3 9 coordsBase9 5 = true :=
  ⟨by decide, by decide, by decide⟩

private lemma checkRow3_base9_2 :
    checkRow3 9 coordsBase9 6 = true ∧ checkRow3 9 coordsBase9 7 = true ∧
      checkRow3 9 coordsBase9 8 = true :=
  ⟨by decide, by decide, by decide⟩

/-- Feasibility of the base `9`-color strategy `baseThreePegs9`. -/
theorem isFeasible_baseThreePegs9 : IsFeasible baseThreePegs9 := by
  apply isFeasible_of_checkRow3 _ coordsBase9 rfl
  have h0 := checkRow3_base9_0
  have h1 := checkRow3_base9_1
  have h2 := checkRow3_base9_2
  intro a; fin_cases a <;> simp_all

/-- The `9`-question (`10`-step) strategy block on `6` colors appended iteratively in
`strategyThreePegs`. -/
@[expose] def iterBlockThreePegs : Strategy 3 6 :=
  [codeword3 0 4 5 (by decide) (by decide) (by decide),
   codeword3 3 0 5 (by decide) (by decide) (by decide),
   codeword3 3 4 0 (by decide) (by decide) (by decide),
   codeword3 1 5 3 (by decide) (by decide) (by decide),
   codeword3 4 1 3 (by decide) (by decide) (by decide),
   codeword3 4 5 1 (by decide) (by decide) (by decide),
   codeword3 2 3 4 (by decide) (by decide) (by decide),
   codeword3 5 2 4 (by decide) (by decide) (by decide),
   codeword3 5 3 2 (by decide) (by decide) (by decide)]

@[simp] lemma length_iterBlockThreePegs : iterBlockThreePegs.length = 9 := rfl

lemma nodup_iterBlockThreePegs : iterBlockThreePegs.Nodup := by decide

/-- The `9`-question `6`-color block strategy `iterBlockThreePegs` is feasible. -/
theorem isFeasible_iterBlockThreePegs : IsFeasible iterBlockThreePegs := by
  apply isFeasible_of_checkRow3 _
    [(0, 4, 5), (3, 0, 5), (3, 4, 0), (1, 5, 3), (4, 1, 3), (4, 5, 1), (2, 3, 4), (5, 2, 4),
     (5, 3, 2)] rfl
  intro a; fin_cases a <;> decide

/-- The `9`-question `6`-color block strategy `iterBlockThreePegs` is not optimal, since
`baseThreePegs6` is feasible with `7 < 9` questions. -/
theorem not_isOptimal_iterBlockThreePegs : ¬ IsOptimal iterBlockThreePegs := by
  intro hopt
  have hle := hopt.length_le isFeasible_baseThreePegs6
  simp at hle

/-! ### General `⌊(3c - 1) / 2⌋`-Strategy Construction, Length, and Mastermind Comparison -/

/-- Base question prefix of `strategyThreePegs c`, embedding the base table for
`t = 4 + (c - 4) % 6` into `Fin c` when `4 ≤ c`. -/
@[expose] def basePartThreePegs (c : ℕ) : Strategy 3 c :=
  if hc : 4 ≤ c then
    match hrem : (c - 4) % 6 with
    | 0 => baseThreePegs4.map (castLECodeword (by omega))
    | 1 => baseThreePegs5.map (castLECodeword (by omega))
    | 2 => baseThreePegs6.map (castLECodeword (by omega))
    | 3 => baseThreePegs7.map (castLECodeword (by omega))
    | 4 => baseThreePegs8.map (castLECodeword (by omega))
    | 5 => baseThreePegs9.map (castLECodeword (by omega))
    | _ + 6 => []
  else []

private lemma basePartThreePegs_of_mod {c : ℕ} (hc : 4 ≤ c) :
    (∃ _ : (c - 4) % 6 = 0,
      basePartThreePegs c = baseThreePegs4.map (castLECodeword (by omega))) ∨
    (∃ _ : (c - 4) % 6 = 1,
      basePartThreePegs c = baseThreePegs5.map (castLECodeword (by omega))) ∨
    (∃ _ : (c - 4) % 6 = 2,
      basePartThreePegs c = baseThreePegs6.map (castLECodeword (by omega))) ∨
    (∃ _ : (c - 4) % 6 = 3,
      basePartThreePegs c = baseThreePegs7.map (castLECodeword (by omega))) ∨
    (∃ _ : (c - 4) % 6 = 4,
      basePartThreePegs c = baseThreePegs8.map (castLECodeword (by omega))) ∨
    (∃ _ : (c - 4) % 6 = 5,
      basePartThreePegs c = baseThreePegs9.map (castLECodeword (by omega))) := by
  simp only [basePartThreePegs, hc, ↓reduceDIte]
  split
  · rename_i h; exact Or.inl ⟨h, rfl⟩
  · rename_i h; exact Or.inr (Or.inl ⟨h, rfl⟩)
  · rename_i h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  · rename_i h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
  · rename_i h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
  · rename_i h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
  · rename_i n h; have := Nat.mod_lt (c - 4) (by omega : 0 < 6); omega

/-- Iterated question suffix of `strategyThreePegs c`, appending `(c - 4) / 6` color-shifted
copies of `iterBlockThreePegs` starting at color `4 + (c - 4) % 6`. -/
@[expose] def iterPartThreePegs (c : ℕ) : Strategy 3 c :=
  (List.finRange ((c - 4) / 6)).flatMap fun l ↦
    iterBlockThreePegs.map
      (shiftCodeword (4 + (c - 4) % 6 + 6 * l.1) c (by have := l.isLt; omega))

/-- The canonical `⌊(3c - 1) / 2⌋`-strategy for `p = 3` pegs and `c ≥ 4` colors, combining
`basePartThreePegs c` with `(c - 4) / 6` shifted copies of `iterBlockThreePegs`. -/
@[expose] def strategyThreePegs (c : ℕ) : Strategy 3 c :=
  basePartThreePegs c ++ iterPartThreePegs c

lemma strategyThreePegs_def (c : ℕ) :
    strategyThreePegs c = basePartThreePegs c ++ iterPartThreePegs c := rfl

private lemma map_castLECodeword_self {p c : ℕ} (h : c ≤ c) (S : Strategy p c) :
    S.map (castLECodeword h) = S := by
  have hid : (castLECodeword h : Codeword p c → Codeword p c) = id := by funext q; ext i; rfl
  simp [hid]

@[simp] lemma strategyThreePegs_four : strategyThreePegs 4 = baseThreePegs4 := by
  simpa [strategyThreePegs, basePartThreePegs, iterPartThreePegs] using
    map_castLECodeword_self (le_refl 4) baseThreePegs4

@[simp] lemma strategyThreePegs_five : strategyThreePegs 5 = baseThreePegs5 := by
  simpa [strategyThreePegs, basePartThreePegs, iterPartThreePegs] using
    map_castLECodeword_self (le_refl 5) baseThreePegs5

@[simp] lemma strategyThreePegs_six : strategyThreePegs 6 = baseThreePegs6 := by
  simpa [strategyThreePegs, basePartThreePegs, iterPartThreePegs] using
    map_castLECodeword_self (le_refl 6) baseThreePegs6

@[simp] lemma strategyThreePegs_seven : strategyThreePegs 7 = baseThreePegs7 := by
  simpa [strategyThreePegs, basePartThreePegs, iterPartThreePegs] using
    map_castLECodeword_self (le_refl 7) baseThreePegs7

@[simp] lemma strategyThreePegs_eight : strategyThreePegs 8 = baseThreePegs8 := by
  simpa [strategyThreePegs, basePartThreePegs, iterPartThreePegs] using
    map_castLECodeword_self (le_refl 8) baseThreePegs8

@[simp] lemma strategyThreePegs_nine : strategyThreePegs 9 = baseThreePegs9 := by
  simpa [strategyThreePegs, basePartThreePegs, iterPartThreePegs] using
    map_castLECodeword_self (le_refl 9) baseThreePegs9

private lemma castLECodeword_comp {p c₁ c₂ c₃ : ℕ} (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃)
    (q : Codeword p c₁) :
    castLECodeword h₂ (castLECodeword h₁ q) = castLECodeword (h₁.trans h₂) q := by
  ext i; rfl

private lemma castLECodeword_shiftCodeword {p c sh c₁ c₂ : ℕ} (h₁ : c + sh ≤ c₁) (h₂ : c₁ ≤ c₂)
    (q : Codeword p c) :
    castLECodeword h₂ (shiftCodeword sh c₁ h₁ q) =
      shiftCodeword sh c₂ (h₁.trans h₂) q := by
  ext i; rfl

private lemma iterPartThreePegs_eq_range (m : ℕ) :
    iterPartThreePegs m =
      (List.range ((m - 4) / 6)).flatMap fun k ↦
        if hk : 6 + (4 + (m - 4) % 6 + 6 * k) ≤ m then
          iterBlockThreePegs.map (shiftCodeword (4 + (m - 4) % 6 + 6 * k) m hk)
        else [] := by
  rw [iterPartThreePegs, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun l _ ↦ ?_
  have hk : 6 + (4 + (m - 4) % 6 + 6 * l.1) ≤ m := by have := l.isLt; omega
  simp [hk]

/-- Increasing the color count from `c` (`c ≥ 4`) to `c + 6` embeds `strategyThreePegs c` into
`Fin (c + 6)` and appends one copy of `iterBlockThreePegs` shifted by `c`. -/
theorem strategyThreePegs_add_six {c : ℕ} (hc : 4 ≤ c) :
    strategyThreePegs (c + 6) =
      (strategyThreePegs c).map (castLECodeword (by omega)) ++
        iterBlockThreePegs.map (shiftCodeword c (c + 6) (by omega)) := by
  have hc6 : 4 ≤ c + 6 := by omega
  have hmod : (c + 6 - 4) % 6 = (c - 4) % 6 := by
    have : c + 6 - 4 = (c - 4) + 6 := by omega
    rw [this, Nat.add_mod_right]
  have hdiv : (c + 6 - 4) / 6 = (c - 4) / 6 + 1 := by
    have : c + 6 - 4 = (c - 4) + 6 := by omega
    rw [this, Nat.add_div_right _ (by omega)]
  have hbase : basePartThreePegs (c + 6) =
      (basePartThreePegs c).map (castLECodeword (by omega)) := by
    rcases basePartThreePegs_of_mod hc with
      ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ <;>
    · rcases basePartThreePegs_of_mod hc6 with
        ⟨hr6, hb6⟩ | ⟨hr6, hb6⟩ | ⟨hr6, hb6⟩ | ⟨hr6, hb6⟩ | ⟨hr6, hb6⟩ | ⟨hr6, hb6⟩ <;>
      first | omega | (rw [hb, hb6]; simp [List.map_map, Function.comp_def, castLECodeword_comp])
  have hiter : iterPartThreePegs (c + 6) =
      (iterPartThreePegs c).map (castLECodeword (by omega)) ++
        iterBlockThreePegs.map (shiftCodeword c (c + 6) (by omega)) := by
    let g : ℕ → ℕ → Strategy 3 (c + 6) := fun rem k ↦
      if hk : 6 + (4 + rem + 6 * k) ≤ c + 6 then
        iterBlockThreePegs.map (shiftCodeword (4 + rem + 6 * k) (c + 6) hk)
      else []
    have hlhs : iterPartThreePegs (c + 6) =
        (List.range ((c - 4) / 6 + 1)).flatMap (g ((c - 4) % 6)) := by
      rw [iterPartThreePegs_eq_range (c + 6), hdiv]
      exact congrArg (List.flatMap · _) (funext fun k ↦ congrFun (congrArg g hmod) k)
    rw [hlhs, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    congr 1
    · rw [iterPartThreePegs_eq_range c, List.map_flatMap]
      refine List.flatMap_congr fun k hk_mem ↦ ?_
      have hk_lt : k < (c - 4) / 6 := List.mem_range.mp hk_mem
      have hk1 : 6 + (4 + (c - 4) % 6 + 6 * k) ≤ c := by omega
      have hk2 : 6 + (4 + (c - 4) % 6 + 6 * k) ≤ c + 6 := by omega
      simp [g, hk1, hk2, List.map_map, Function.comp_def, castLECodeword_shiftCodeword]
    · have hsh : 4 + (c - 4) % 6 + 6 * ((c - 4) / 6) = c := by omega
      have hk : 6 + c ≤ c + 6 := by omega
      simp [g, hsh, hk]
  rw [strategyThreePegs, strategyThreePegs, List.map_append, hbase, hiter, List.append_assoc]

/-- Explicit decomposition of `strategyThreePegs 10` into `baseThreePegs4` and a shifted block. -/
theorem strategyThreePegs_ten :
    strategyThreePegs 10 =
      baseThreePegs4.map (castLECodeword (by decide)) ++
        iterBlockThreePegs.map (shiftCodeword 4 10 (by decide)) := by
  simpa using strategyThreePegs_add_six (c := 4) (by decide)

/-- Explicit decomposition of `strategyThreePegs 11` into `baseThreePegs5` and a shifted block. -/
theorem strategyThreePegs_eleven :
    strategyThreePegs 11 =
      baseThreePegs5.map (castLECodeword (by decide)) ++
        iterBlockThreePegs.map (shiftCodeword 5 11 (by decide)) := by
  simpa using strategyThreePegs_add_six (c := 5) (by decide)

/-- Explicit decomposition of `strategyThreePegs 12` into `baseThreePegs6` and a shifted block. -/
theorem strategyThreePegs_twelve :
    strategyThreePegs 12 =
      baseThreePegs6.map (castLECodeword (by decide)) ++
        iterBlockThreePegs.map (shiftCodeword 6 12 (by decide)) := by
  simpa using strategyThreePegs_add_six (c := 6) (by decide)

/-- Explicit decomposition of `strategyThreePegs 13` into `baseThreePegs7` and a shifted block. -/
theorem strategyThreePegs_thirteen :
    strategyThreePegs 13 =
      baseThreePegs7.map (castLECodeword (by decide)) ++
        iterBlockThreePegs.map (shiftCodeword 7 13 (by decide)) := by
  simpa using strategyThreePegs_add_six (c := 7) (by decide)

/-- Explicit decomposition of `strategyThreePegs 14` into `baseThreePegs8` and a shifted block. -/
theorem strategyThreePegs_fourteen :
    strategyThreePegs 14 =
      baseThreePegs8.map (castLECodeword (by decide)) ++
        iterBlockThreePegs.map (shiftCodeword 8 14 (by decide)) := by
  simpa using strategyThreePegs_add_six (c := 8) (by decide)

/-- Explicit decomposition of `strategyThreePegs 15` into `baseThreePegs9` and a shifted block. -/
theorem strategyThreePegs_fifteen :
    strategyThreePegs 15 =
      baseThreePegs9.map (castLECodeword (by decide)) ++
        iterBlockThreePegs.map (shiftCodeword 9 15 (by decide)) := by
  simpa using strategyThreePegs_add_six (c := 9) (by decide)

private lemma basePartThreePegs_color_lt {c : ℕ} (hc : 4 ≤ c) {q : Codeword 3 c}
    (hq : q ∈ basePartThreePegs c) (i : Fin 3) :
    (q i : ℕ) < 4 + (c - 4) % 6 := by
  rcases basePartThreePegs_of_mod hc with
    ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ <;>
  · rw [hb] at hq
    obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hq
    have hq₀ := (q₀ i).isLt
    rw [castLECodeword_val]
    omega

private lemma nodup_basePartThreePegs {c : ℕ} (hc : 4 ≤ c) : (basePartThreePegs c).Nodup := by
  rcases basePartThreePegs_of_mod hc with
    ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
  · rw [hb]; exact nodup_baseThreePegs4.map (castLECodeword_injective _)
  · rw [hb]; exact nodup_baseThreePegs5.map (castLECodeword_injective _)
  · rw [hb]; exact nodup_baseThreePegs6.map (castLECodeword_injective _)
  · rw [hb]; exact nodup_baseThreePegs7.map (castLECodeword_injective _)
  · rw [hb]; exact nodup_baseThreePegs8.map (castLECodeword_injective _)
  · rw [hb]; exact nodup_baseThreePegs9.map (castLECodeword_injective _)

private lemma nodup_iterPartThreePegs (c : ℕ) : (iterPartThreePegs c).Nodup := by
  rw [iterPartThreePegs, List.nodup_flatMap]
  refine ⟨fun l _ ↦ nodup_iterBlockThreePegs.map (shiftCodeword_injective _ _ _), ?_⟩
  refine (List.nodup_finRange _).pairwise_of_forall_ne fun l₁ _ l₂ _ hne ↦ ?_
  intro q hq₁ hq₂
  obtain ⟨q₁, _, rfl⟩ := List.mem_map.mp hq₁
  obtain ⟨q₂, _, heq⟩ := List.mem_map.mp hq₂
  have hval := congrArg (fun w : Codeword 3 c ↦ (w 0 : ℕ)) heq
  rw [shiftCodeword_val, shiftCodeword_val] at hval
  have h1 := (q₁ 0).isLt
  have h2 := (q₂ 0).isLt
  have hne_val : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne hne
  omega

/-- All questions in `strategyThreePegs c` are pairwise distinct for `c ≥ 4`. -/
theorem nodup_strategyThreePegs {c : ℕ} (hc : 4 ≤ c) : (strategyThreePegs c).Nodup := by
  rw [strategyThreePegs, List.nodup_append]
  refine ⟨nodup_basePartThreePegs hc, nodup_iterPartThreePegs c, ?_⟩
  intro q₁ hq₁ q₂ hq₂ heq
  subst heq
  have hlt := basePartThreePegs_color_lt hc hq₁ 0
  rw [iterPartThreePegs, List.mem_flatMap] at hq₂
  obtain ⟨l, _, hql⟩ := hq₂
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hql
  rw [shiftCodeword_val] at hlt
  omega

/-- Rational floor identity `⌊(3c - 1) / 2⌋₊ = (3 * c - 1) / 2` for `c ≥ 1`. -/
lemma floor_three_mul_sub_one_div_two {c : ℕ} (hc : 1 ≤ c) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ = (3 * c - 1) / 2 := by
  set q := (3 * c - 1) / 2
  have hnonneg : (0 : ℚ) ≤ (3 * (c : ℚ) - 1) / 2 := by
    have hc' : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    linarith
  rw [Nat.floor_eq_iff hnonneg]
  have hle : 2 * q ≤ 3 * c - 1 := by omega
  have hlt : 3 * c - 1 < 2 * (q + 1) := by omega
  have hsub : ((3 * c - 1 : ℕ) : ℚ) = 3 * (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hleQ : ((2 * q : ℕ) : ℚ) ≤ ((3 * c - 1 : ℕ) : ℚ) := by exact_mod_cast hle
  have hltQ : ((3 * c - 1 : ℕ) : ℚ) < ((2 * (q + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
  rw [hsub] at hleQ hltQ
  push_cast at hleQ hltQ
  constructor <;> linarith

/-- Rational floor identity `⌊3c / 2⌋₊ = (3 * c) / 2` for every `c : ℕ`. -/
lemma floor_three_mul_div_two (c : ℕ) : ⌊(3 * (c : ℚ)) / 2⌋₊ = (3 * c) / 2 := by
  set q := (3 * c) / 2
  have hnonneg : (0 : ℚ) ≤ (3 * (c : ℚ)) / 2 := by positivity
  rw [Nat.floor_eq_iff hnonneg]
  have hle : 2 * q ≤ 3 * c := by omega
  have hlt : 3 * c < 2 * (q + 1) := by omega
  have hleQ : ((2 * q : ℕ) : ℚ) ≤ ((3 * c : ℕ) : ℚ) := by exact_mod_cast hle
  have hltQ : ((3 * c : ℕ) : ℚ) < ((2 * (q + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
  push_cast at hleQ hltQ
  constructor <;> linarith

/-- For every `c ≥ 4`, `strategyThreePegs c` consists of `⌊(3c - 1) / 2⌋₊ - 1` main questions. -/
theorem length_strategyThreePegs {c : ℕ} (hc : 4 ≤ c) :
    (strategyThreePegs c).length = ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 := by
  rw [floor_three_mul_sub_one_div_two (by omega), strategyThreePegs, List.length_append]
  have hiter : (iterPartThreePegs c).length = 9 * ((c - 4) / 6) := by
    simp [iterPartThreePegs, List.length_flatMap, mul_comm]
  rw [hiter]
  rcases basePartThreePegs_of_mod hc with
    ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ <;>
  · rw [hb]; simp; omega

/-- For every `c ≥ 4`, `strategyThreePegs c` is a `⌊(3c - 1) / 2⌋₊`-strategy (having
`⌊(3c - 1) / 2⌋₊ - 1` main questions). -/
theorem isKPlusOneStrategy_strategyThreePegs {c : ℕ} (hc : 4 ≤ c) :
    IsKPlusOneStrategy (⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1) (strategyThreePegs c) :=
  length_strategyThreePegs hc

/-- For even `c ≥ 4`, the `3`-peg Static Black-Peg AB Game strategy number `⌊(3c - 1) / 2⌋₊` uses
two fewer questions than the `⌊3c / 2⌋₊ + 1` strategy for Static Black-Peg Mastermind. -/
theorem strategyNum_even_add_two {c : ℕ} (hc : 4 ≤ c) (heven : Even c) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ + 2 = ⌊(3 * (c : ℚ)) / 2⌋₊ + 1 := by
  rw [floor_three_mul_sub_one_div_two (by omega), floor_three_mul_div_two]
  obtain ⟨m, rfl⟩ := heven
  omega

/-- For odd `c ≥ 4`, the `3`-peg Static Black-Peg AB Game strategy number `⌊(3c - 1) / 2⌋₊` uses
one fewer question than the `⌊3c / 2⌋₊ + 1` strategy for Static Black-Peg Mastermind. -/
theorem strategyNum_odd_add_one {c : ℕ} (hc : 4 ≤ c) (hodd : Odd c) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ + 1 = ⌊(3 * (c : ℚ)) / 2⌋₊ + 1 := by
  rw [floor_three_mul_sub_one_div_two (by omega), floor_three_mul_div_two]
  obtain ⟨m, rfl⟩ := hodd
  omega

/-- Main-question count form of the Mastermind comparison for even `c ≥ 4`. -/
theorem length_strategyThreePegs_even_add_two {c : ℕ} (hc : 4 ≤ c) (heven : Even c) :
    (strategyThreePegs c).length + 2 = ⌊(3 * (c : ℚ)) / 2⌋₊ := by
  rw [length_strategyThreePegs hc, floor_three_mul_sub_one_div_two (by omega),
    floor_three_mul_div_two]
  obtain ⟨m, rfl⟩ := heven
  omega

/-- Main-question count form of the Mastermind comparison for odd `c ≥ 4`. -/
theorem length_strategyThreePegs_odd_add_one {c : ℕ} (hc : 4 ≤ c) (hodd : Odd c) :
    (strategyThreePegs c).length + 1 = ⌊(3 * (c : ℚ)) / 2⌋₊ := by
  rw [length_strategyThreePegs hc, floor_three_mul_sub_one_div_two (by omega),
    floor_three_mul_div_two]
  obtain ⟨m, rfl⟩ := hodd
  omega

/-! ### Structural Properties of `iterBlockThreePegs` and Base Missing-Color Bounds -/

/-- Every question in `iterBlockThreePegs` is an exact `(1, 2, 2)`-, `(2, 1, 2)`-, or
`(2, 2, 1)`-question. -/
theorem iterBlockThreePegs_typed_questions :
    ∀ q ∈ iterBlockThreePegs,
      IsExactQuestion iterBlockThreePegs ![1, 2, 2] q ∨
        IsExactQuestion iterBlockThreePegs ![2, 1, 2] q ∨
        IsExactQuestion iterBlockThreePegs ![2, 2, 1] q :=
  forall_mem_of_all (by decide)

/-- `iterBlockThreePegs` contains neighboring pairs of distinct questions. -/
theorem iterBlockThreePegs_exists_neighboring :
    ∃ q₁ ∈ iterBlockThreePegs, ∃ q₂ ∈ iterBlockThreePegs, q₁ ≠ q₂ ∧ AreNeighboring q₁ q₂ :=
  ⟨codeword3 0 4 5 (by decide) (by decide) (by decide), by decide,
   codeword3 3 0 5 (by decide) (by decide) (by decide), by decide, by decide, by decide⟩

/-- `iterBlockThreePegs` contains no double neighboring pairs of distinct questions. -/
theorem iterBlockThreePegs_not_doubleNeighboring :
    ∀ q₁ ∈ iterBlockThreePegs, ∀ q₂ ∈ iterBlockThreePegs,
      q₁ ≠ q₂ → ¬ AreDoubleNeighboring q₁ q₂ :=
  forall₂_mem_of_all (by decide)

/-- On every peg `i : Fin 3`, all `6` colors occur in `iterBlockThreePegs`. -/
@[simp] theorem missingColors_iterBlockThreePegs (i : Fin 3) :
    missingColors iterBlockThreePegs i = ∅ := by
  fin_cases i <;> decide

/-- The three `3`-question sub-blocks partitioning `iterBlockThreePegs`. -/
@[expose] def iterSubBlock : Fin 3 → Strategy 3 6
  | 0 =>
    [codeword3 0 4 5 (by decide) (by decide) (by decide),
     codeword3 3 0 5 (by decide) (by decide) (by decide),
     codeword3 3 4 0 (by decide) (by decide) (by decide)]
  | 1 =>
    [codeword3 1 5 3 (by decide) (by decide) (by decide),
     codeword3 4 1 3 (by decide) (by decide) (by decide),
     codeword3 4 5 1 (by decide) (by decide) (by decide)]
  | 2 =>
    [codeword3 2 3 4 (by decide) (by decide) (by decide),
     codeword3 5 2 4 (by decide) (by decide) (by decide),
     codeword3 5 3 2 (by decide) (by decide) (by decide)]

/-- `iterBlockThreePegs` is the concatenation of its three `3`-question sub-blocks. -/
lemma iterBlockThreePegs_eq_append_subBlocks :
    iterBlockThreePegs = iterSubBlock 0 ++ iterSubBlock 1 ++ iterSubBlock 2 := rfl

@[simp] lemma length_iterSubBlock (b : Fin 3) : (iterSubBlock b).length = 3 := by
  fin_cases b <;> rfl

/-- Each of the three sub-blocks of `iterBlockThreePegs` consists of one `(1, 2, 2)`-question, one
`(2, 1, 2)`-question, and one `(2, 2, 1)`-question of `iterBlockThreePegs`. -/
theorem iterSubBlock_structure (b : Fin 3) :
    ∃ q₁ q₂ q₃,
      iterSubBlock b = [q₁, q₂, q₃] ∧
        IsExactQuestion iterBlockThreePegs ![1, 2, 2] q₁ ∧
        IsExactQuestion iterBlockThreePegs ![2, 1, 2] q₂ ∧
        IsExactQuestion iterBlockThreePegs ![2, 2, 1] q₃ := by
  fin_cases b <;> exact ⟨_, _, _, rfl, by decide, by decide, by decide⟩

/-- Distinct questions within the same sub-block of `iterBlockThreePegs` are neighboring, but not
double neighboring. -/
theorem iterSubBlock_neighboring (b : Fin 3) :
    ∀ q₁ ∈ iterSubBlock b, ∀ q₂ ∈ iterSubBlock b,
      q₁ ≠ q₂ → AreNeighboring q₁ q₂ ∧ ¬ AreDoubleNeighboring q₁ q₂ := by
  fin_cases b <;> exact forall₂_mem_of_all (by decide)

/-- Questions in `iterSubBlock b` are not neighboring to any question of `iterBlockThreePegs`
outside `iterSubBlock b`. -/
theorem iterSubBlock_not_neighboring_outside (b : Fin 3) :
    ∀ q₁ ∈ iterSubBlock b, ∀ q₂ ∈ iterBlockThreePegs,
      q₂ ∉ iterSubBlock b → ¬ AreNeighboring q₁ q₂ := by
  fin_cases b <;> exact forall₂_mem_of_all (by decide)

/-- At most one color is missing on each peg of `baseThreePegs4`. -/
theorem card_missingColors_baseThreePegs4 (i : Fin 3) :
    (missingColors baseThreePegs4 i).card ≤ 1 := by
  fin_cases i <;> decide

/-- At most one color is missing on each peg of `baseThreePegs5`. -/
theorem card_missingColors_baseThreePegs5 (i : Fin 3) :
    (missingColors baseThreePegs5 i).card ≤ 1 := by
  fin_cases i <;> decide

/-- At most one color is missing on each peg of `baseThreePegs6`. -/
theorem card_missingColors_baseThreePegs6 (i : Fin 3) :
    (missingColors baseThreePegs6 i).card ≤ 1 := by
  fin_cases i <;> decide

/-- At most one color is missing on each peg of `baseThreePegs7`. -/
theorem card_missingColors_baseThreePegs7 (i : Fin 3) :
    (missingColors baseThreePegs7 i).card ≤ 1 := by
  fin_cases i <;> decide

/-- At most one color is missing on each peg of `baseThreePegs8`. -/
theorem card_missingColors_baseThreePegs8 (i : Fin 3) :
    (missingColors baseThreePegs8 i).card ≤ 1 := by
  fin_cases i <;> decide

/-- At most one color is missing on each peg of `baseThreePegs9`. -/
theorem card_missingColors_baseThreePegs9 (i : Fin 3) :
    (missingColors baseThreePegs9 i).card ≤ 1 := by
  fin_cases i <;> decide

/-! ### Column Removal (`dropPegStrategy`) and Counterexample Strategies -/

/-- Remove peg `j : Fin 3` from a `3`-peg codeword `q`, keeping the remaining two pegs in
increasing order via `j.succAbove`. -/
@[expose] def dropPegCodeword {c : ℕ} (j : Fin 3) (q : Codeword 3 c) : Codeword 2 c :=
  ⟨fun i ↦ q (j.succAbove i), fun _ _ h ↦ Fin.succAbove_right_injective (q.injective h)⟩

lemma dropPegCodeword_def {c : ℕ} (j : Fin 3) (q : Codeword 3 c) :
    dropPegCodeword j q =
      ⟨fun i ↦ q (j.succAbove i), fun _ _ h ↦ Fin.succAbove_right_injective (q.injective h)⟩ := rfl

@[simp] lemma dropPegCodeword_apply {c : ℕ} (j : Fin 3) (q : Codeword 3 c) (i : Fin 2) :
    dropPegCodeword j q i = q (j.succAbove i) := rfl

/-- Project a `3`-peg strategy to a `2`-peg sub-strategy by removing peg column `j : Fin 3`. -/
@[expose] def dropPegStrategy {c : ℕ} (j : Fin 3) (S : Strategy 3 c) : Strategy 2 c :=
  S.map (dropPegCodeword j)

lemma dropPegStrategy_def {c : ℕ} (j : Fin 3) (S : Strategy 3 c) :
    dropPegStrategy j S = S.map (dropPegCodeword j) := rfl

@[simp] lemma dropPegStrategy_nil {c : ℕ} (j : Fin 3) :
    dropPegStrategy j ([] : Strategy 3 c) = [] := rfl

@[simp] lemma dropPegStrategy_cons {c : ℕ} (j : Fin 3) (q : Codeword 3 c) (S : Strategy 3 c) :
    dropPegStrategy j (q :: S) = dropPegCodeword j q :: dropPegStrategy j S := rfl

@[simp] lemma dropPegStrategy_append {c : ℕ} (j : Fin 3) (S₁ S₂ : Strategy 3 c) :
    dropPegStrategy j (S₁ ++ S₂) = dropPegStrategy j S₁ ++ dropPegStrategy j S₂ :=
  List.map_append

@[simp] lemma length_dropPegStrategy {c : ℕ} (j : Fin 3) (S : Strategy 3 c) :
    (dropPegStrategy j S).length = S.length :=
  List.length_map _

/-- If `q` and `s` disagree on peg `j`, dropping peg `j` preserves `blackPegs`. -/
lemma blackPegs_dropPegCodeword_of_ne {c : ℕ} (j : Fin 3) {q s : Codeword 3 c}
    (hne : q j ≠ s j) :
    blackPegs (dropPegCodeword j q) (dropPegCodeword j s) = blackPegs q s := by
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · have h0 : (⟨0, hj⟩ : Fin 3) = 0 := rfl
    rw [h0] at hne ⊢
    rw [blackPegs_two, blackPegs_three]
    change (if q 1 = s 1 then 1 else 0) + (if q 2 = s 2 then 1 else 0) = _
    simp only [hne, ↓reduceIte, zero_add]
  · have h1 : (⟨1, hj⟩ : Fin 3) = 1 := rfl
    rw [h1] at hne ⊢
    rw [blackPegs_two, blackPegs_three]
    change (if q 0 = s 0 then 1 else 0) + (if q 2 = s 2 then 1 else 0) = _
    simp only [hne, ↓reduceIte, add_zero]
  · have h2 : (⟨2, hj⟩ : Fin 3) = 2 := rfl
    rw [h2] at hne ⊢
    rw [blackPegs_two, blackPegs_three]
    change (if q 0 = s 0 then 1 else 0) + (if q 1 = s 1 then 1 else 0) = _
    simp only [hne, ↓reduceIte, add_zero]
  · omega

/-- Removing any single peg column from `baseThreePegs4` yields a feasible `2`-peg strategy. -/
theorem isFeasible_dropPegStrategy_baseThreePegs4 (j : Fin 3) :
    IsFeasible (dropPegStrategy j baseThreePegs4) := by
  fin_cases j <;> (apply isFeasible_of_decodeCoords2; intro a; fin_cases a <;> decide)

/-- Removing any single peg column from `baseThreePegs5` yields a feasible `2`-peg strategy. -/
theorem isFeasible_dropPegStrategy_baseThreePegs5 (j : Fin 3) :
    IsFeasible (dropPegStrategy j baseThreePegs5) := by
  fin_cases j <;> (apply isFeasible_of_decodeCoords2; intro a; fin_cases a <;> decide)

/-- Removing any single peg column from `baseThreePegs6` yields a feasible `2`-peg strategy. -/
theorem isFeasible_dropPegStrategy_baseThreePegs6 (j : Fin 3) :
    IsFeasible (dropPegStrategy j baseThreePegs6) := by
  fin_cases j <;> (apply isFeasible_of_decodeCoords2; intro a; fin_cases a <;> decide)

/-- Removing any single peg column from `baseThreePegs7` yields a feasible `2`-peg strategy. -/
theorem isFeasible_dropPegStrategy_baseThreePegs7 (j : Fin 3) :
    IsFeasible (dropPegStrategy j baseThreePegs7) := by
  fin_cases j <;> (apply isFeasible_of_decodeCoords2; intro a; fin_cases a <;> decide)

/-- Removing any single peg column from `baseThreePegs8` yields a feasible `2`-peg strategy. -/
theorem isFeasible_dropPegStrategy_baseThreePegs8 (j : Fin 3) :
    IsFeasible (dropPegStrategy j baseThreePegs8) := by
  fin_cases j <;> (apply isFeasible_of_decodeCoords2; intro a; fin_cases a <;> decide)

/-- Removing any single peg column from `baseThreePegs9` yields a feasible `2`-peg strategy. -/
theorem isFeasible_dropPegStrategy_baseThreePegs9 (j : Fin 3) :
    IsFeasible (dropPegStrategy j baseThreePegs9) := by
  fin_cases j <;> (apply isFeasible_of_decodeCoords2; intro a; fin_cases a <;> decide)

/-- Example `4`-question strategy for `p = 3, c = 4` that is feasible on `3` pegs, but becomes
infeasible upon removing the third peg column:
`[(0 | 2 | 1), (0 | 2 | 3), (1 | 3 | 2), (3 | 0 | 2)]`. -/
@[expose] def exampleFourColors : Strategy 3 4 :=
  [codeword3 0 2 1 (by decide) (by decide) (by decide),
   codeword3 0 2 3 (by decide) (by decide) (by decide),
   codeword3 1 3 2 (by decide) (by decide) (by decide),
   codeword3 3 0 2 (by decide) (by decide) (by decide)]

@[simp] lemma length_exampleFourColors : exampleFourColors.length = 4 := rfl

/-- `exampleFourColors` is a feasible `5`-strategy for `p = 3, c = 4`. -/
theorem isFeasible_exampleFourColors : IsFeasible exampleFourColors := by
  apply isFeasible_of_checkRow3 _ [(0, 2, 1), (0, 2, 3), (1, 3, 2), (3, 0, 2)] rfl
  intro a; fin_cases a <;> decide

/-- Removing the third peg column (`j = 2`) from `exampleFourColors` yields an infeasible `2`-peg
sub-strategy: the secrets `(2 | 0)` and `(3 | 1)` receive identical answers `[0, 0, 0, 1]`. -/
theorem not_isFeasible_dropPegStrategy_two_exampleFourColors :
    ¬ IsFeasible (dropPegStrategy 2 exampleFourColors) := by
  refine not_isFeasible_of_ne_of_blackPegs_eq
    (s₁ := codeword2 2 0 (by decide)) (s₂ := codeword2 3 1 (by decide)) (by decide) ?_
  exact forall_mem_of_all (by decide)

/-- The `13`-question `10`-color strategy obtained by appending one shifted copy of
`iterBlockThreePegs` to `exampleFourColors`. -/
@[expose] def exampleTenColors : Strategy 3 10 :=
  exampleFourColors.map (castLECodeword (by decide)) ++
    iterBlockThreePegs.map (shiftCodeword 4 10 (by decide))

@[simp] lemma length_exampleTenColors : exampleTenColors.length = 13 := rfl

/-- `exampleTenColors` is not feasible: the distinct secrets `(0 | 3 | 4)` and `(1 | 2 | 4)`
receive the same answer profile `[1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]`. -/
theorem not_isFeasible_exampleTenColors : ¬ IsFeasible exampleTenColors := by
  refine not_isFeasible_of_ne_of_blackPegs_eq
    (s₁ := codeword3 0 3 4 (by decide) (by decide) (by decide))
    (s₂ := codeword3 1 2 4 (by decide) (by decide) (by decide)) (by decide) ?_
  exact forall_mem_of_all (by decide)

/-! ### Main Feasibility Proof for `strategyThreePegs` (`c ≥ 4`) -/

private def blockTrace {c : ℕ} (sh : ℕ) (w : Codeword 3 c) (i : Fin 3) : Option (Fin 6) :=
  if h : sh ≤ (w i : ℕ) ∧ (w i : ℕ) < sh + 6 then
    some ⟨(w i : ℕ) - sh, by omega⟩
  else
    none

private lemma blockTrace_eq_some_of_mem {c : ℕ} (sh : ℕ) (w : Codeword 3 c) (i : Fin 3)
    (h : sh ≤ (w i : ℕ) ∧ (w i : ℕ) < sh + 6) :
    blockTrace sh w i = some ⟨(w i : ℕ) - sh, by omega⟩ := by
  simp [blockTrace, h]

private def IsPartInj (u : Fin 3 → Option (Fin 6)) : Prop :=
  ∀ i j : Fin 3, ∀ x : Fin 6, u i = some x → u j = some x → i = j

private lemma isPartInj_blockTrace {c : ℕ} (sh : ℕ) (w : Codeword 3 c) :
    IsPartInj (blockTrace sh w) := by
  intro i j x hi hj
  simp only [blockTrace] at hi hj
  split_ifs at hi hj with h1 h2
  have hxi : (w i : ℕ) - sh = x.1 := congrArg Fin.val (Option.some.inj hi)
  have hxj : (w j : ℕ) - sh = x.1 := congrArg Fin.val (Option.some.inj hj)
  apply w.injective
  ext
  omega

private def tracePegs (q : Codeword 3 6) (u : Fin 3 → Option (Fin 6)) : ℕ :=
  (if u 0 = some (q 0) then 1 else 0) +
    (if u 1 = some (q 1) then 1 else 0) +
    (if u 2 = some (q 2) then 1 else 0)

private lemma shiftCodeword_eq_iff_blockTrace {c : ℕ} (sh : ℕ) (hsh : 6 + sh ≤ c)
    (q : Codeword 3 6) (w : Codeword 3 c) (i : Fin 3) :
    shiftCodeword sh c hsh q i = w i ↔ blockTrace sh w i = some (q i) := by
  rw [Fin.ext_iff, shiftCodeword_val]
  simp only [blockTrace]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [iff_false]
    have := (q i).isLt
    omega

private lemma blackPegs_shiftCodeword_eq_tracePegs {c : ℕ} (sh : ℕ) (hsh : 6 + sh ≤ c)
    (q : Codeword 3 6) (w : Codeword 3 c) :
    blackPegs (shiftCodeword sh c hsh q) w = tracePegs q (blockTrace sh w) := by
  rw [blackPegs_three, tracePegs]
  simp only [shiftCodeword_eq_iff_blockTrace]

private lemma pair_ind_le_one {u : Fin 3 → Option (Fin 6)} (i : Fin 3) {x y : Fin 6}
    (hxy : x ≠ y) :
    (if u i = some x then 1 else 0) + (if u i = some y then 1 else 0) ≤ 1 := by
  split_ifs with h1 h2
  · exact absurd (Option.some.inj (h1.symm.trans h2)) hxy
  · omega
  · omega
  · omega

private lemma triple_ind_le_one {u : Fin 3 → Option (Fin 6)} (hu : IsPartInj u) (a : Fin 6) :
    (if u 0 = some a then 1 else 0) + (if u 1 = some a then 1 else 0) +
      (if u 2 = some a then 1 else 0) ≤ 1 := by
  by_cases h0 : u 0 = some a
  · have h1 : u 1 ≠ some a := fun h ↦ absurd (hu 0 1 a h0 h) (by decide)
    have h2 : u 2 ≠ some a := fun h ↦ absurd (hu 0 2 a h0 h) (by decide)
    simp [h0, h1, h2]
  · by_cases h1 : u 1 = some a
    · have h2 : u 2 ≠ some a := fun h ↦ absurd (hu 1 2 a h1 h) (by decide)
      simp [h0, h1, h2]
    · simp only [h0, h1, ↓reduceIte, add_zero, zero_add]
      split_ifs <;> omega

private lemma subBlock_arith {α₀ β₁ δ₂ ξ₀ α₁ α₂ α₀' β₁' δ₂' ξ₀' α₁' α₂' : ℕ}
    (hu0 : α₀ + ξ₀ ≤ 1) (hu1 : β₁ + α₁ ≤ 1) (hu2 : δ₂ + α₂ ≤ 1) (hua : α₀ + α₁ + α₂ ≤ 1)
    (hv0 : α₀' + ξ₀' ≤ 1) (hv1 : β₁' + α₁' ≤ 1) (hv2 : δ₂' + α₂' ≤ 1)
    (hva : α₀' + α₁' + α₂' ≤ 1)
    (h1 : α₀ + β₁ + δ₂ = α₀' + β₁' + δ₂')
    (h2 : ξ₀ + α₁ + δ₂ = ξ₀' + α₁' + δ₂')
    (h3 : ξ₀ + β₁ + α₂ = ξ₀' + β₁' + α₂') :
    α₀ = α₀' ∧ α₁ = α₁' ∧ α₂ = α₂' ∧ ξ₀ = ξ₀' ∧ β₁ = β₁' ∧ δ₂ = δ₂' := by
  omega

private lemma iff_of_ite_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then 1 else 0) = (if Q then 1 else 0)) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

private lemma subBlock_indicators_unique {u v : Fin 3 → Option (Fin 6)}
    (hu : IsPartInj u) (hv : IsPartInj v)
    (a b d x : Fin 6) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxd : x ≠ d)
    (h1 : tracePegs (codeword3 a b d hab had hbd) u = tracePegs (codeword3 a b d hab had hbd) v)
    (h2 : tracePegs (codeword3 x a d hxa hxd had) u = tracePegs (codeword3 x a d hxa hxd had) v)
    (h3 : tracePegs (codeword3 x b a hxb hxa hab.symm) u =
      tracePegs (codeword3 x b a hxb hxa hab.symm) v) :
    (u 0 = some a ↔ v 0 = some a) ∧
      (u 1 = some a ↔ v 1 = some a) ∧
      (u 2 = some a ↔ v 2 = some a) ∧
      (u 0 = some x ↔ v 0 = some x) ∧
      (u 1 = some b ↔ v 1 = some b) ∧
      (u 2 = some d ↔ v 2 = some d) := by
  simp only [tracePegs, codeword3_zero, codeword3_one, codeword3_two] at h1 h2 h3
  have heq := subBlock_arith
    (pair_ind_le_one 0 hxa.symm) (pair_ind_le_one 1 hab.symm) (pair_ind_le_one 2 had.symm)
    (triple_ind_le_one hu a)
    (pair_ind_le_one 0 hxa.symm) (pair_ind_le_one 1 hab.symm) (pair_ind_le_one 2 had.symm)
    (triple_ind_le_one hv a) h1 h2 h3
  exact ⟨iff_of_ite_eq heq.1, iff_of_ite_eq heq.2.1, iff_of_ite_eq heq.2.2.1,
    iff_of_ite_eq heq.2.2.2.1, iff_of_ite_eq heq.2.2.2.2.1, iff_of_ite_eq heq.2.2.2.2.2⟩

private lemma eq_of_tracePegs_iterBlockThreePegs {u v : Fin 3 → Option (Fin 6)}
    (hu : IsPartInj u) (hv : IsPartInj v)
    (heq : ∀ q ∈ iterBlockThreePegs, tracePegs q u = tracePegs q v) :
    u = v := by
  have hb0 := subBlock_indicators_unique hu hv 0 4 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (heq _ (by decide)) (heq _ (by decide)) (heq _ (by decide))
  have hb1 := subBlock_indicators_unique hu hv 1 5 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (heq _ (by decide)) (heq _ (by decide)) (heq _ (by decide))
  have hb2 := subBlock_indicators_unique hu hv 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (heq _ (by decide)) (heq _ (by decide)) (heq _ (by decide))
  have hall : ∀ i : Fin 3, ∀ y : Fin 6, u i = some y ↔ v i = some y := by
    intro i y; fin_cases i <;> fin_cases y <;> simp_all
  funext i
  cases hui : u i with
  | none =>
    cases hvi : v i with
    | none => rfl
    | some y => nomatch hui.symm.trans ((hall i y).mpr hvi)
  | some y => exact ((hall i y).mp hui).symm

private lemma eq_of_high_peg_iterPartThreePegs {c : ℕ} (hc : 4 ≤ c) {s₁ s₂ : Codeword 3 c}
    (heq : ∀ q ∈ iterPartThreePegs c, blackPegs q s₁ = blackPegs q s₂) :
    ∀ i : Fin 3, (4 + (c - 4) % 6 ≤ (s₁ i : ℕ) ∨ 4 + (c - 4) % 6 ≤ (s₂ i : ℕ)) →
      s₁ i = s₂ i := by
  have one_side : ∀ {w₁ w₂ : Codeword 3 c},
      (∀ q ∈ iterPartThreePegs c, blackPegs q w₁ = blackPegs q w₂) →
      ∀ i : Fin 3, 4 + (c - 4) % 6 ≤ (w₁ i : ℕ) → w₁ i = w₂ i := by
    intro w₁ w₂ hiter i hge
    let t := 4 + (c - 4) % 6
    have hw₁lt : (w₁ i : ℕ) < c := (w₁ i).isLt
    let l : Fin ((c - 4) / 6) := ⟨((w₁ i : ℕ) - t) / 6, by omega⟩
    let sh := t + 6 * l.1
    have hsh : 6 + sh ≤ c := by have := l.isLt; omega
    have htr_eq : blockTrace sh w₁ = blockTrace sh w₂ := by
      apply eq_of_tracePegs_iterBlockThreePegs (isPartInj_blockTrace sh w₁)
        (isPartInj_blockTrace sh w₂)
      intro q hq
      rw [← blackPegs_shiftCodeword_eq_tracePegs sh hsh q w₁,
        ← blackPegs_shiftCodeword_eq_tracePegs sh hsh q w₂]
      apply hiter
      rw [iterPartThreePegs, List.mem_flatMap]
      exact ⟨l, List.mem_finRange l, List.mem_map_of_mem hq⟩
    have hi := congrFun htr_eq i
    have hbounds₁ : sh ≤ (w₁ i : ℕ) ∧ (w₁ i : ℕ) < sh + 6 := by dsimp only [sh, l, t]; omega
    rw [blockTrace_eq_some_of_mem sh w₁ i hbounds₁] at hi
    simp only [blockTrace] at hi
    split_ifs at hi with hbounds₂
    have hval := congrArg Fin.val (Option.some.inj hi)
    dsimp only at hval; ext; omega
  intro i hor
  rcases hor with h1 | h2
  · exact one_side heq i h1
  · exact (one_side (fun q hq ↦ (heq q hq).symm) i h2).symm

private def mkLowCodeword {p t c : ℕ} (s : Codeword p c) (hlow : ∀ i : Fin p, (s i : ℕ) < t) :
    Codeword p t :=
  ⟨fun i ↦ ⟨(s i : ℕ), hlow i⟩, fun i₁ i₂ h ↦ by
    dsimp only at h
    exact s.injective (Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))⟩

private lemma eq_of_one_low_peg {t c : ℕ} (ht : t ≤ c) {base : Strategy 3 t}
    (hmiss : ∀ i : Fin 3, (missingColors base i).card ≤ 1) {s₁ s₂ : Codeword 3 c}
    (heq_base : ∀ q ∈ base, blackPegs (castLECodeword ht q) s₁ =
      blackPegs (castLECodeword ht q) s₂)
    (h_ge : ∀ i : Fin 3, (t ≤ (s₁ i : ℕ) ∨ t ≤ (s₂ i : ℕ)) → s₁ i = s₂ i)
    (i₀ : Fin 3) (hlow₁ : (s₁ i₀ : ℕ) < t) (hlow₂ : (s₂ i₀ : ℕ) < t)
    (hhigh₁ : ∀ j : Fin 3, j ≠ i₀ → ¬ (s₁ j : ℕ) < t) :
    s₁ = s₂ := by
  have hhigh : ∀ j : Fin 3, j ≠ i₀ → t ≤ (s₁ j : ℕ) ∧ s₁ j = s₂ j := fun j hj ↦
    ⟨Nat.le_of_not_lt (hhigh₁ j hj), h_ge j (Or.inl (Nat.le_of_not_lt (hhigh₁ j hj)))⟩
  have single_peg_bp : ∀ q ∈ base,
      (if castLECodeword ht q i₀ = s₁ i₀ then 1 else 0) =
        (if castLECodeword ht q i₀ = s₂ i₀ then 1 else 0) := by
    intro q hq
    have hbp := heq_base q hq
    rw [blackPegs_three, blackPegs_three] at hbp
    have hne_high : ∀ j : Fin 3, j ≠ i₀ →
        castLECodeword ht q j ≠ s₁ j ∧ castLECodeword ht q j ≠ s₂ j := by
      intro j hj
      obtain ⟨htj, heqj⟩ := hhigh j hj
      have hqlt : (castLECodeword ht q j : ℕ) < t := by rw [castLECodeword_val]; exact (q j).isLt
      exact ⟨fun h ↦ by rw [h] at hqlt; omega, fun h ↦ by rw [h, ← heqj] at hqlt; omega⟩
    rcases i₀ with ⟨_ | _ | _ | n, hi₀⟩
    · have hz : (⟨0, hi₀⟩ : Fin 3) = 0 := rfl
      rw [hz] at hne_high ⊢
      obtain ⟨h1a, h1b⟩ := hne_high 1 (by decide); obtain ⟨h2a, h2b⟩ := hne_high 2 (by decide)
      simp only [h1a, h1b, h2a, h2b, ↓reduceIte, add_zero] at hbp; exact hbp
    · have ho : (⟨1, hi₀⟩ : Fin 3) = 1 := rfl
      rw [ho] at hne_high ⊢
      obtain ⟨h0a, h0b⟩ := hne_high 0 (by decide); obtain ⟨h2a, h2b⟩ := hne_high 2 (by decide)
      simp only [h0a, h0b, h2a, h2b, ↓reduceIte, zero_add, add_zero] at hbp; exact hbp
    · have htw : (⟨2, hi₀⟩ : Fin 3) = 2 := rfl
      rw [htw] at hne_high ⊢
      obtain ⟨h0a, h0b⟩ := hne_high 0 (by decide); obtain ⟨h1a, h1b⟩ := hne_high 1 (by decide)
      simp only [h0a, h0b, h1a, h1b, ↓reduceIte, zero_add] at hbp; exact hbp
    · omega
  have hi₀ : s₁ i₀ = s₂ i₀ := by
    by_contra hne_s
    let c₁ : Fin t := ⟨(s₁ i₀ : ℕ), hlow₁⟩
    let c₂ : Fin t := ⟨(s₂ i₀ : ℕ), hlow₂⟩
    have hne : c₁ ≠ c₂ := fun hc ↦ hne_s (Fin.ext (congrArg (Fin.val : Fin t → ℕ) hc))
    have hnot_both : ¬ (c₁ ∈ missingColors base i₀ ∧ c₂ ∈ missingColors base i₀) := by
      rintro ⟨hm₁, hm₂⟩
      have hsub : ({c₁, c₂} : Finset (Fin t)) ⊆ missingColors base i₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := (Finset.card_le_card hsub).trans (hmiss i₀)
      have hcard2 : ({c₁, c₂} : Finset (Fin t)).card = 2 := Finset.card_pair hne
      omega
    have match_of_not_mem : ∀ {col : Fin t}, col ∉ missingColors base i₀ →
        ∃ q ∈ base, q i₀ = col := by
      intro col hnot
      rwa [mem_missingColors_iff, ← ne_eq, ← Nat.pos_iff_ne_zero, pegColorCount_pos_iff] at hnot
    by_cases hm₁ : c₁ ∈ missingColors base i₀
    · obtain ⟨q, hq, hqc₂⟩ := match_of_not_mem (fun h ↦ hnot_both ⟨hm₁, h⟩)
      have hmatch₂ : castLECodeword ht q i₀ = s₂ i₀ := by ext; rw [castLECodeword_val, hqc₂]
      exact hne_s (((iff_of_ite_eq (single_peg_bp q hq)).mpr hmatch₂).symm.trans hmatch₂)
    · obtain ⟨q, hq, hqc₁⟩ := match_of_not_mem hm₁
      have hmatch₁ : castLECodeword ht q i₀ = s₁ i₀ := by ext; rw [castLECodeword_val, hqc₁]
      exact hne_s (hmatch₁.symm.trans ((iff_of_ite_eq (single_peg_bp q hq)).mp hmatch₁))
  ext j
  by_cases hj : j = i₀
  · subst hj; exact congrArg Fin.val hi₀
  · exact congrArg Fin.val (hhigh j hj).2

private lemma eq_of_two_low_pegs {t c : ℕ} (ht : t ≤ c) {base : Strategy 3 t}
    (hdrop : ∀ j : Fin 3, IsFeasible (dropPegStrategy j base)) {s₁ s₂ : Codeword 3 c}
    (heq_base : ∀ q ∈ base, blackPegs (castLECodeword ht q) s₁ =
      blackPegs (castLECodeword ht q) s₂)
    (j₀ : Fin 3) (hhigh₁ : t ≤ (s₁ j₀ : ℕ)) (hhigh_eq : s₁ j₀ = s₂ j₀)
    (hlow₁ : ∀ i : Fin 2, (s₁ (j₀.succAbove i) : ℕ) < t)
    (hlow₂ : ∀ i : Fin 2, (s₂ (j₀.succAbove i) : ℕ) < t) :
    s₁ = s₂ := by
  let w₁ : Codeword 2 t := mkLowCodeword (dropPegCodeword j₀ s₁) hlow₁
  let w₂ : Codeword 2 t := mkLowCodeword (dropPegCodeword j₀ s₂) hlow₂
  have hw_eq : w₁ = w₂ := by
    apply (hdrop j₀).eq_of_blackPegs_eq
    intro q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    have hnej₁ : castLECodeword ht q j₀ ≠ s₁ j₀ := by
      intro h; have hlt : (castLECodeword ht q j₀ : ℕ) < t := by
        rw [castLECodeword_val]; exact (q j₀).isLt
      rw [h] at hlt; omega
    have hnej₂ : castLECodeword ht q j₀ ≠ s₂ j₀ := hhigh_eq ▸ hnej₁
    have hcast_q : dropPegCodeword j₀ (castLECodeword ht q) =
        castLECodeword ht (dropPegCodeword j₀ q) := by ext i; rfl
    have hcast_w₁ : dropPegCodeword j₀ s₁ = castLECodeword ht w₁ := by ext i; rfl
    have hcast_w₂ : dropPegCodeword j₀ s₂ = castLECodeword ht w₂ := by ext i; rfl
    calc
      blackPegs (dropPegCodeword j₀ q) w₁ =
          blackPegs (castLECodeword ht (dropPegCodeword j₀ q)) (castLECodeword ht w₁) :=
        (blackPegs_castLECodeword ht _ _).symm
      _ = blackPegs (dropPegCodeword j₀ (castLECodeword ht q)) (dropPegCodeword j₀ s₁) := by
        rw [hcast_q, hcast_w₁]
      _ = blackPegs (castLECodeword ht q) s₁ := blackPegs_dropPegCodeword_of_ne j₀ hnej₁
      _ = blackPegs (castLECodeword ht q) s₂ := heq_base q hq
      _ = blackPegs (dropPegCodeword j₀ (castLECodeword ht q)) (dropPegCodeword j₀ s₂) :=
        (blackPegs_dropPegCodeword_of_ne j₀ hnej₂).symm
      _ = blackPegs (castLECodeword ht (dropPegCodeword j₀ q)) (castLECodeword ht w₂) := by
        rw [hcast_q, hcast_w₂]
      _ = blackPegs (dropPegCodeword j₀ q) w₂ := blackPegs_castLECodeword ht _ _
  have hsucc : ∀ i : Fin 2, s₁ (j₀.succAbove i) = s₂ (j₀.succAbove i) := fun i ↦
    Fin.ext (congrArg (fun w : Codeword 2 t ↦ (w i : ℕ)) hw_eq)
  fin_cases j₀
  · exact codeword3_ext hhigh_eq (hsucc 0) (hsucc 1)
  · exact codeword3_ext (hsucc 0) hhigh_eq (hsucc 1)
  · exact codeword3_ext (hsucc 0) (hsucc 1) hhigh_eq

private lemma eq_of_base_and_high_pegs {t c : ℕ} (ht : t ≤ c) {base : Strategy 3 t}
    (hbase : IsFeasible base) (hdrop : ∀ j : Fin 3, IsFeasible (dropPegStrategy j base))
    (hmiss : ∀ i : Fin 3, (missingColors base i).card ≤ 1) {s₁ s₂ : Codeword 3 c}
    (heq_base : ∀ q ∈ base, blackPegs (castLECodeword ht q) s₁ =
      blackPegs (castLECodeword ht q) s₂)
    (h_ge : ∀ i : Fin 3, (t ≤ (s₁ i : ℕ) ∨ t ≤ (s₂ i : ℕ)) → s₁ i = s₂ i) :
    s₁ = s₂ := by
  have low_iff : ∀ i : Fin 3, (s₂ i : ℕ) < t ↔ (s₁ i : ℕ) < t := by
    intro i; constructor <;> intro hlt <;> by_contra hge
    · have heq := h_ge i (Or.inl (Nat.le_of_not_lt hge)); rw [heq] at hge; exact hge hlt
    · have heq := h_ge i (Or.inr (Nat.le_of_not_lt hge)); rw [← heq] at hge; exact hge hlt
  by_cases h0 : (s₁ 0 : ℕ) < t <;> by_cases h1 : (s₁ 1 : ℕ) < t <;>
    by_cases h2 : (s₁ 2 : ℕ) < t
  · have hall₁ : ∀ i : Fin 3, (s₁ i : ℕ) < t := by intro i; fin_cases i <;> assumption
    let w₁ : Codeword 3 t := mkLowCodeword s₁ hall₁
    let w₂ : Codeword 3 t := mkLowCodeword s₂ fun i ↦ (low_iff i).mpr (hall₁ i)
    have hw₁ : castLECodeword ht w₁ = s₁ := by ext i; rfl
    have hw₂ : castLECodeword ht w₂ = s₂ := by ext i; rfl
    have hw_eq : w₁ = w₂ := hbase.eq_of_blackPegs_eq fun q hq ↦ by
      rw [← blackPegs_castLECodeword ht q w₁, ← blackPegs_castLECodeword ht q w₂, hw₁, hw₂]
      exact heq_base q hq
    rw [← hw₁, ← hw₂, hw_eq]
  · have hl : ∀ i : Fin 2, (s₁ ((2 : Fin 3).succAbove i) : ℕ) < t := by
      intro i; fin_cases i <;> [exact h0; exact h1]
    exact eq_of_two_low_pegs ht hdrop heq_base 2 (by omega) (h_ge 2 (Or.inl (by omega)))
      hl (fun i ↦ (low_iff _).mpr (hl i))
  · have hl : ∀ i : Fin 2, (s₁ ((1 : Fin 3).succAbove i) : ℕ) < t := by
      intro i; fin_cases i <;> [exact h0; exact h2]
    exact eq_of_two_low_pegs ht hdrop heq_base 1 (by omega) (h_ge 1 (Or.inl (by omega)))
      hl (fun i ↦ (low_iff _).mpr (hl i))
  · refine eq_of_one_low_peg ht hmiss heq_base h_ge 0 h0 ((low_iff 0).mpr h0) fun j hj ↦ ?_
    rcases j with ⟨_ | _ | _ | _, _⟩ <;> [exact (hj rfl).elim; exact h1; exact h2; omega]
  · have hl : ∀ i : Fin 2, (s₁ ((0 : Fin 3).succAbove i) : ℕ) < t := by
      intro i; fin_cases i <;> [exact h1; exact h2]
    exact eq_of_two_low_pegs ht hdrop heq_base 0 (by omega) (h_ge 0 (Or.inl (by omega)))
      hl (fun i ↦ (low_iff _).mpr (hl i))
  · refine eq_of_one_low_peg ht hmiss heq_base h_ge 1 h1 ((low_iff 1).mpr h1) fun j hj ↦ ?_
    rcases j with ⟨_ | _ | _ | _, _⟩ <;> [exact h0; exact (hj rfl).elim; exact h2; omega]
  · refine eq_of_one_low_peg ht hmiss heq_base h_ge 2 h2 ((low_iff 2).mpr h2) fun j hj ↦ ?_
    rcases j with ⟨_ | _ | _ | _, _⟩ <;> [exact h0; exact h1; exact (hj rfl).elim; omega]
  · exact codeword3_ext (h_ge 0 (Or.inl (by omega))) (h_ge 1 (Or.inl (by omega)))
      (h_ge 2 (Or.inl (by omega)))

/-- Main feasibility theorem for three pegs: for every `c ≥ 4`, `strategyThreePegs c` is a feasible
`⌊(3c - 1) / 2⌋₊`-strategy. -/
theorem isFeasible_strategyThreePegs {c : ℕ} (hc : 4 ≤ c) : IsFeasible (strategyThreePegs c) := by
  rw [isFeasible_iff]
  intro s₁ s₂ heq
  have heq_base : ∀ q ∈ basePartThreePegs c, blackPegs q s₁ = blackPegs q s₂ :=
    fun q hq ↦ heq q (List.mem_append_left _ hq)
  have h_ge := eq_of_high_peg_iterPartThreePegs hc
    (fun q hq ↦ heq q (List.mem_append_right _ hq))
  rcases basePartThreePegs_of_mod hc with
    ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩
  · rw [hb] at heq_base; rw [hr] at h_ge
    exact eq_of_base_and_high_pegs (by omega) isFeasible_baseThreePegs4
      isFeasible_dropPegStrategy_baseThreePegs4 card_missingColors_baseThreePegs4
      (fun q hq ↦ heq_base _ (List.mem_map_of_mem hq)) h_ge
  · rw [hb] at heq_base; rw [hr] at h_ge
    exact eq_of_base_and_high_pegs (by omega) isFeasible_baseThreePegs5
      isFeasible_dropPegStrategy_baseThreePegs5 card_missingColors_baseThreePegs5
      (fun q hq ↦ heq_base _ (List.mem_map_of_mem hq)) h_ge
  · rw [hb] at heq_base; rw [hr] at h_ge
    exact eq_of_base_and_high_pegs (by omega) isFeasible_baseThreePegs6
      isFeasible_dropPegStrategy_baseThreePegs6 card_missingColors_baseThreePegs6
      (fun q hq ↦ heq_base _ (List.mem_map_of_mem hq)) h_ge
  · rw [hb] at heq_base; rw [hr] at h_ge
    exact eq_of_base_and_high_pegs (by omega) isFeasible_baseThreePegs7
      isFeasible_dropPegStrategy_baseThreePegs7 card_missingColors_baseThreePegs7
      (fun q hq ↦ heq_base _ (List.mem_map_of_mem hq)) h_ge
  · rw [hb] at heq_base; rw [hr] at h_ge
    exact eq_of_base_and_high_pegs (by omega) isFeasible_baseThreePegs8
      isFeasible_dropPegStrategy_baseThreePegs8 card_missingColors_baseThreePegs8
      (fun q hq ↦ heq_base _ (List.mem_map_of_mem hq)) h_ge
  · rw [hb] at heq_base; rw [hr] at h_ge
    exact eq_of_base_and_high_pegs (by omega) isFeasible_baseThreePegs9
      isFeasible_dropPegStrategy_baseThreePegs9 card_missingColors_baseThreePegs9
      (fun q hq ↦ heq_base _ (List.mem_map_of_mem hq)) h_ge

end Papers.arxiv_2210_04652
