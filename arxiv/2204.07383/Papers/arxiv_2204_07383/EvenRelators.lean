module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v1),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.DeadEnds
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Evenly Presented Groups, Geodesic Languages, Dehn Area, and Dead-End Criteria

General combinatorial and geometric group theory framework of Chistov and Magdiev,
*Geodesic words in central extension of the Klein bottle group* (`arXiv:2204.07383v1`), formalized
under standard Lean axioms:
1. **Presentation generators and geodesic languages**: `presentedGenerators`, `signedLetterInv`,
   free reduction and subword heredity of geodesic words, and `geodesicWordEquivGeodesicLanguage`.
2. **Dead ends, tuple normal forms, and Dehn area**: `IsDeadEndElement` bridged to `Group.IsDeadEnd`
   at depth `1`, `IsStrictDeadEndElement`, `IsDeadEndWord`, `TupleNormalForm`, `PresentationStep`,
   `PresentationDerivation`, `reflTransGen_presentationStep_nil_iff`, and `dehnArea`.
3. **Evenly presented groups and dead-end criteria**: `HasEvenRelatorParity`, `HasEvenRelators`,
   `parityHom`, modulo-`2` word-length congruence, `±1` step dichotomy, absence of depth-`1` dead
   ends, last-letter geodesic continuation, the dead-end last-letter criterion with an odd-relator
   counterexample on `⟨a | a³ = 1⟩`, and the strict-prefix standard-language criterion with a
   weak-prefix counterexample on `⟨a | a² = 1⟩`.

## Main declarations

- `Papers.«arxiv-2204.07383».presentedGenerators`, `Papers.«arxiv-2204.07383».signedLetterInv`,
  `Papers.«arxiv-2204.07383».isReduced_of_isGeodesic`,
  `Papers.«arxiv-2204.07383».reduce_eq_self_of_isGeodesic`,
  `Papers.«arxiv-2204.07383».freeGroup_norm_mk_of_isGeodesic`,
  `Papers.«arxiv-2204.07383».isGeodesic_invRev`, `Papers.«arxiv-2204.07383».isGeodesic_of_prefix`,
  `Papers.«arxiv-2204.07383».isGeodesic_of_suffix`, `Papers.«arxiv-2204.07383».isGeodesic_of_infix`,
  `Papers.«arxiv-2204.07383».IsFreeGroupGeodesic`, `Papers.«arxiv-2204.07383».geodesicLanguage`,
  `Papers.«arxiv-2204.07383».geodesicWordEquivGeodesicLanguage`.
- `Papers.«arxiv-2204.07383».IsDeadEndElement`,
  `Papers.«arxiv-2204.07383».isDeadEndElement_iff_groupIsDeadEnd`,
  `Papers.«arxiv-2204.07383».IsStrictDeadEndElement`, `Papers.«arxiv-2204.07383».IsDeadEndWord`,
  `Papers.«arxiv-2204.07383».TupleNormalForm`, `Papers.«arxiv-2204.07383».intPowTupleNormalForm`,
  `Papers.«arxiv-2204.07383».PresentationStep`, `Papers.«arxiv-2204.07383».PresentationDerivation`,
  `Papers.«arxiv-2204.07383».reflTransGen_presentationStep_nil_iff`,
  `Papers.«arxiv-2204.07383».dehnArea`.
- `Papers.«arxiv-2204.07383».HasEvenRelatorParity`, `Papers.«arxiv-2204.07383».HasEvenRelators`,
  `Papers.«arxiv-2204.07383».hasEvenRelators_iff_hasEvenRelatorParity`,
  `Papers.«arxiv-2204.07383».parityHom`, `Papers.«arxiv-2204.07383».wordLength_modeq_two_of_parity`,
  `Papers.«arxiv-2204.07383».wordLength_mul_singleton_ne_of_even`,
  `Papers.«arxiv-2204.07383».wordLength_mul_singleton_dichotomy_of_even`,
  `Papers.«arxiv-2204.07383».isDeadEndElement_iff_isStrictDeadEndElement_of_even`,
  `Papers.«arxiv-2204.07383».isDeadEnd_two_of_isDeadEnd_one_of_even`,
  `Papers.«arxiv-2204.07383».isGeodesic_append_singleton_iff_of_even`,
  `Papers.«arxiv-2204.07383».isFreeGroupGeodesic_mul_singleton_iff_of_even`,
  `Papers.«arxiv-2204.07383».isStrictDeadEndElement_iff_forall_lastLetter`,
  `Papers.«arxiv-2204.07383».isDeadEndElement_iff_forall_lastLetter_of_even`,
  `Papers.«arxiv-2204.07383».cyclicThree_deadEnd_without_inv_lastLetter`,
  `Papers.«arxiv-2204.07383».not_isDeadEndElement_of_strictPrefix_language`,
  `Papers.«arxiv-2204.07383».not_groupIsDeadEnd_of_strictPrefix_language`,
  `Papers.«arxiv-2204.07383».not_isDeadEndElement_presented_of_strictPrefix_language`,
  `Papers.«arxiv-2204.07383».not_isDeadEndElement_of_freeGroup_strictPrefix_language`,
  `Papers.«arxiv-2204.07383».cyclicTwo_weakPrefix_language_has_deadEnd`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, Theorem 4 and Subsection 5.1, Theorem 5.11 (`\label{kek}`, lines 172–174 and
  404–410) — `not_isDeadEndElement_of_strictPrefix_language`,
  `not_groupIsDeadEnd_of_strictPrefix_language`,
  `not_isDeadEndElement_presented_of_strictPrefix_language`,
  `not_isDeadEndElement_of_freeGroup_strictPrefix_language`, and
  `cyclicTwo_weakPrefix_language_has_deadEnd`.
- Subsection 3.1, Definitions 3.1–3.4 (lines 188–204) — `presentedGenerators`, `signedLetterInv`,
  `isReduced_of_isGeodesic`, `reduce_eq_self_of_isGeodesic`, `freeGroup_norm_mk_of_isGeodesic`,
  `isGeodesic_of_infix`, `IsFreeGroupGeodesic`, `geodesicLanguage`,
  `geodesicWordEquivGeodesicLanguage`, `IsDeadEndElement`, `isDeadEndElement_iff_groupIsDeadEnd`,
  `IsStrictDeadEndElement`, `IsDeadEndWord`, `TupleNormalForm`, `PresentationStep`,
  `PresentationDerivation`, `reflTransGen_presentationStep_nil_iff`, and `dehnArea`.
- Section 5, Lemmas 5.1–5.3 (`\label{EvenRelatorLemma}`, `\label{LastLetterLemma}`,
  `\label{DEC}`, lines 286–320) — `HasEvenRelatorParity`, `HasEvenRelators`, `parityHom`,
  `wordLength_mul_singleton_ne_of_even`, `wordLength_mul_singleton_dichotomy_of_even`,
  `wordLength_mul_singleton_int_of_even`, `isDeadEndElement_iff_isStrictDeadEndElement_of_even`,
  `isDeadEnd_two_of_isDeadEnd_one_of_even`, `isGeodesic_append_singleton_iff_of_even`,
  `isFreeGroupGeodesic_mul_singleton_iff_of_even`, `isStrictDeadEndElement_iff_forall_lastLetter`,
  `isDeadEndElement_iff_forall_lastLetter_of_even`, and
  `cyclicThree_deadEnd_without_inv_lastLetter`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2204_07383

/-! ### 1. Canonical Presentation Generators, Signed Letters, and Geodesic Languages -/

section GeneratorsAndGeodesics
variable {α G : Type*} [Group G]

/-- Canonical generating family of `PresentedGroup R` induced by `PresentedGroup.mk R`. -/
def presentedGenerators (R : Set (FreeGroup α)) : Group.Generators (PresentedGroup R) α :=
  Group.Generators.ofFreeGroupHom (PresentedGroup.mk R) (PresentedGroup.mk_surjective R)
lemma presentedGenerators_def (R : Set (FreeGroup α)) :
    presentedGenerators R =
      Group.Generators.ofFreeGroupHom (PresentedGroup.mk R) (PresentedGroup.mk_surjective R) := rfl
@[simp, grind =] lemma presentedGenerators_val (R : Set (FreeGroup α)) :
    (presentedGenerators R).val = PresentedGroup.of (rels := R) := rfl
@[simp, grind =] lemma presentedGenerators_val_apply (R : Set (FreeGroup α)) (i : α) :
    (presentedGenerators R).val i = PresentedGroup.of (rels := R) i := rfl
@[simp] lemma presentedGenerators_lift (R : Set (FreeGroup α)) :
    (presentedGenerators R).lift = PresentedGroup.mk R :=
  Group.Generators.ofFreeGroupHom_lift (PresentedGroup.mk R) (PresentedGroup.mk_surjective R)
@[simp, grind =] lemma presentedGenerators_wordProd_eq_mk (R : Set (FreeGroup α))
    (w : List (α × Bool)) :
    (presentedGenerators R).wordProd w = PresentedGroup.mk R (FreeGroup.mk w) := by
  rw [Group.Generators.wordProd, presentedGenerators_lift]

/-- Word length under `presentedGenerators R` agrees with `Group.wordLength` on
`PresentedGroup R`. -/
theorem presentedGenerators_wordLength_eq_groupWordLength (R : Set (FreeGroup α))
    (g : PresentedGroup R) :
    (presentedGenerators R).wordLength g =
      Group.wordLength (Set.range (PresentedGroup.of (rels := R))) g := by
  simpa using (presentedGenerators R).wordLength_eq_groupWordLength g

/-- Formal inverse `(i, !b)` of a signed generator `(i, b) : α × Bool`. -/
def signedLetterInv (p : α × Bool) : α × Bool := (p.1, !p.2)
lemma signedLetterInv_def (p : α × Bool) : signedLetterInv p = (p.1, !p.2) := rfl
@[simp, grind =] lemma signedLetterInv_mk (i : α) (b : Bool) : signedLetterInv (i, b) = (i, !b) :=
  rfl
@[simp, grind =] lemma signedLetterInv_fst (p : α × Bool) : (signedLetterInv p).1 = p.1 := rfl
@[simp, grind =] lemma signedLetterInv_snd (p : α × Bool) : (signedLetterInv p).2 = !p.2 := rfl
@[simp, grind =] lemma signedLetterInv_involutive (p : α × Bool) :
    signedLetterInv (signedLetterInv p) = p := by rcases p with ⟨i, b⟩; simp

/-- `signedLetterInv` is bijective on `α × Bool`. -/
theorem signedLetterInv_bijective : Function.Bijective (signedLetterInv (α := α)) :=
  Function.Involutive.bijective signedLetterInv_involutive

@[scoped simp] lemma invRev_singleton (p : α × Bool) :
    FreeGroup.invRev [p] = [signedLetterInv p] := by
  rcases p with ⟨i, b⟩; rfl
lemma mk_singleton_signedLetterInv (p : α × Bool) :
    FreeGroup.mk [signedLetterInv p] = (FreeGroup.mk [p])⁻¹ := by
  rw [← invRev_singleton, FreeGroup.inv_mk]
@[simp] lemma wordProd_singleton_signedLetterInv (P : Group.Generators G α) (p : α × Bool) :
    P.wordProd [signedLetterInv p] = (P.wordProd [p])⁻¹ := by
  rw [← invRev_singleton, P.wordProd_invRev]

private lemma wordLength_wordProd_singleton_le_one (P : Group.Generators G α) (p : α × Bool) :
    P.wordLength (P.wordProd [p]) ≤ 1 := by simpa using P.wordLength_wordProd_le [p]

/-- One-step right-multiplication upper bound `l(g s) ≤ l(g) + 1`. -/
lemma wordLength_mul_singleton_le (P : Group.Generators G α) (g : G) (p : α × Bool) :
    P.wordLength (g * P.wordProd [p]) ≤ P.wordLength g + 1 :=
  (P.wordLength_mul_le g (P.wordProd [p])).trans
    (Nat.add_le_add_left (wordLength_wordProd_singleton_le_one P p) _)

/-- One-step right-multiplication lower bound `l(g) ≤ l(g s) + 1`. -/
lemma wordLength_le_mul_singleton_add_one (P : Group.Generators G α) (g : G) (p : α × Bool) :
    P.wordLength g ≤ P.wordLength (g * P.wordProd [p]) + 1 := by
  simpa [wordProd_singleton_signedLetterInv, mul_inv_cancel_right] using
    wordLength_mul_singleton_le P (g * P.wordProd [p]) (signedLetterInv p)

@[scoped simp] lemma isGeodesic_nil (P : Group.Generators G α) : P.IsGeodesic [] := by
  simp [Group.Generators.IsGeodesic]

/-- Reversing and inverting a geodesic signed word yields a geodesic signed word. -/
theorem isGeodesic_invRev {P : Group.Generators G α} {w : List (α × Bool)} (hw : P.IsGeodesic w) :
    P.IsGeodesic (FreeGroup.invRev w) := by
  rw [Group.Generators.IsGeodesic, P.wordProd_invRev, P.wordLength_inv, FreeGroup.invRev_length]
  exact hw

/-- Every geodesic signed word with respect to any generating family is freely reduced. -/
theorem isReduced_of_isGeodesic {P : Group.Generators G α} {w : List (α × Bool)}
    (hw : P.IsGeodesic w) : FreeGroup.IsReduced w := by
  rw [FreeGroup.isReduced_iff_not_step]
  intro w' hstep
  have hmk : FreeGroup.mk w = FreeGroup.mk w' := Quot.sound hstep
  have hprod : P.wordProd w = P.wordProd w' := by
    rw [Group.Generators.wordProd, Group.Generators.wordProd, hmk]
  have hle : P.wordLength (P.wordProd w) ≤ w'.length := hprod ▸ P.wordLength_wordProd_le w'
  have hlen := FreeGroup.Red.Step.length hstep
  rw [hw.eq] at hle; omega

/-- Over a decidable alphabet, `FreeGroup.reduce` fixes every geodesic signed word. -/
theorem reduce_eq_self_of_isGeodesic [DecidableEq α] {P : Group.Generators G α}
    {w : List (α × Bool)} (hw : P.IsGeodesic w) : FreeGroup.reduce w = w :=
  (isReduced_of_isGeodesic hw).reduce_eq

/-- Over a decidable alphabet, `FreeGroup.norm (FreeGroup.mk w) = w.length` for geodesic `w`. -/
theorem freeGroup_norm_mk_of_isGeodesic [DecidableEq α] {P : Group.Generators G α}
    {w : List (α × Bool)} (hw : P.IsGeodesic w) : FreeGroup.norm (FreeGroup.mk w) = w.length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, reduce_eq_self_of_isGeodesic hw]

/-- Left factor of a geodesic concatenation `u ++ v` is geodesic. -/
theorem isGeodesic_of_append_left {P : Group.Generators G α} {u v : List (α × Bool)}
    (huv : P.IsGeodesic (u ++ v)) : P.IsGeodesic u := by
  apply le_antisymm (P.wordLength_wordProd_le u)
  have hmul := P.wordProd_append u v ▸ P.wordLength_mul_le (P.wordProd u) (P.wordProd v)
  have hv := P.wordLength_wordProd_le v
  rw [huv.eq, List.length_append] at hmul; omega

/-- Right factor of a geodesic concatenation `u ++ v` is geodesic. -/
theorem isGeodesic_of_append_right {P : Group.Generators G α} {u v : List (α × Bool)}
    (huv : P.IsGeodesic (u ++ v)) : P.IsGeodesic v := by
  apply le_antisymm (P.wordLength_wordProd_le v)
  have hmul := P.wordProd_append u v ▸ P.wordLength_mul_le (P.wordProd u) (P.wordProd v)
  have hu := P.wordLength_wordProd_le u
  rw [huv.eq, List.length_append] at hmul; omega

/-- Every prefix of a geodesic signed word is geodesic. -/
theorem isGeodesic_of_prefix {P : Group.Generators G α} {u w : List (α × Bool)} (h : u <+: w)
    (hw : P.IsGeodesic w) : P.IsGeodesic u := by
  rcases h with ⟨v, rfl⟩; exact isGeodesic_of_append_left hw

/-- Every suffix of a geodesic signed word is geodesic. -/
theorem isGeodesic_of_suffix {P : Group.Generators G α} {u w : List (α × Bool)} (h : u <:+ w)
    (hw : P.IsGeodesic w) : P.IsGeodesic u := by
  rcases h with ⟨v, rfl⟩; exact isGeodesic_of_append_right hw

/-- Every contiguous subword (infix) of a geodesic signed word is geodesic. -/
theorem isGeodesic_of_infix {P : Group.Generators G α} {u w : List (α × Bool)} (h : u <:+: w)
    (hw : P.IsGeodesic w) : P.IsGeodesic u := by
  rcases h with ⟨l₁, l₂, rfl⟩; exact isGeodesic_of_append_right (isGeodesic_of_append_left hw)

section FreeGroupGeodesics
variable [DecidableEq α]

/-- A free-group element `x` is geodesic for `PresentedGroup R` if its quotient word length equals
`x.toWord.length`. -/
def IsFreeGroupGeodesic (R : Set (FreeGroup α)) (x : FreeGroup α) : Prop :=
  (presentedGenerators R).wordLength (PresentedGroup.mk R x) = x.toWord.length
lemma isFreeGroupGeodesic_def (R : Set (FreeGroup α)) (x : FreeGroup α) :
    IsFreeGroupGeodesic R x =
      ((presentedGenerators R).wordLength (PresentedGroup.mk R x) = x.toWord.length) := rfl
@[simp, grind =] lemma isFreeGroupGeodesic_iff {R : Set (FreeGroup α)} {x : FreeGroup α} :
    IsFreeGroupGeodesic R x ↔
      (presentedGenerators R).wordLength (PresentedGroup.mk R x) = x.toWord.length := Iff.rfl

/-- Formal language `Γ(S, G) ⊆ FreeGroup α` of free-group geodesic words for `PresentedGroup R`. -/
def geodesicLanguage (R : Set (FreeGroup α)) : Set (FreeGroup α) := {x | IsFreeGroupGeodesic R x}
lemma geodesicLanguage_def (R : Set (FreeGroup α)) :
    geodesicLanguage R = {x | IsFreeGroupGeodesic R x} := rfl
@[simp, grind =] lemma mem_geodesicLanguage_iff {R : Set (FreeGroup α)} {x : FreeGroup α} :
    x ∈ geodesicLanguage R ↔ IsFreeGroupGeodesic R x := Iff.rfl

/-- `x` is free-group geodesic if and only if `x.toWord` is a geodesic signed word. -/
theorem isFreeGroupGeodesic_iff_isGeodesic_toWord {R : Set (FreeGroup α)} {x : FreeGroup α} :
    IsFreeGroupGeodesic R x ↔ (presentedGenerators R).IsGeodesic x.toWord := by
  rw [isFreeGroupGeodesic_iff, Group.Generators.IsGeodesic, presentedGenerators_wordProd_eq_mk,
    FreeGroup.mk_toWord]

/-- Signed word `w` is geodesic if and only if `w` is reduced and `FreeGroup.mk w ∈ Γ(S, G)`. -/
theorem isGeodesic_iff_isReduced_and_mem_geodesicLanguage {R : Set (FreeGroup α)}
    {w : List (α × Bool)} :
    (presentedGenerators R).IsGeodesic w ↔
      FreeGroup.IsReduced w ∧ FreeGroup.mk w ∈ geodesicLanguage R := by
  refine ⟨fun hw ↦ ⟨isReduced_of_isGeodesic hw, ?_⟩, fun ⟨hred, hmem⟩ ↦ ?_⟩
  · rw [mem_geodesicLanguage_iff, isFreeGroupGeodesic_iff, FreeGroup.toWord_mk,
      reduce_eq_self_of_isGeodesic hw, ← presentedGenerators_wordProd_eq_mk]; exact hw.eq
  · rw [mem_geodesicLanguage_iff, isFreeGroupGeodesic_iff, FreeGroup.toWord_mk,
      hred.reduce_eq, ← presentedGenerators_wordProd_eq_mk] at hmem; exact hmem

/-- Canonical bijection between geodesic signed words and `geodesicLanguage R`. -/
def geodesicWordEquivGeodesicLanguage (R : Set (FreeGroup α)) :
    {w : List (α × Bool) // (presentedGenerators R).IsGeodesic w} ≃ geodesicLanguage R where
  toFun w := ⟨FreeGroup.mk w.1, (isGeodesic_iff_isReduced_and_mem_geodesicLanguage.mp w.2).2⟩
  invFun x := ⟨x.1.toWord, isFreeGroupGeodesic_iff_isGeodesic_toWord.mp x.2⟩
  left_inv w := by ext; simp [reduce_eq_self_of_isGeodesic w.2]
  right_inv x := by ext; exact FreeGroup.mk_toWord
@[simp] lemma geodesicWordEquivGeodesicLanguage_apply (R : Set (FreeGroup α))
    (w : {w : List (α × Bool) // (presentedGenerators R).IsGeodesic w}) :
    (geodesicWordEquivGeodesicLanguage R w : FreeGroup α) = FreeGroup.mk w.1 := rfl
@[simp] lemma geodesicWordEquivGeodesicLanguage_symm_apply (R : Set (FreeGroup α))
    (x : geodesicLanguage R) :
    ((geodesicWordEquivGeodesicLanguage R).symm x : List (α × Bool)) = x.1.toWord := rfl

end FreeGroupGeodesics
end GeneratorsAndGeodesics

/-! ### 2. Dead Ends, Tuple Normal Forms, and Dehn Derivations -/

section DeadEnds
variable {α G : Type*} [Group G]

/-- `g : G` is a dead-end element if right multiplication by no signed generator increases `l`. -/
def IsDeadEndElement (P : Group.Generators G α) (g : G) : Prop :=
  ∀ i : α, ∀ b : Bool, P.wordLength (g * P.wordProd [(i, b)]) ≤ P.wordLength g
lemma isDeadEndElement_def (P : Group.Generators G α) (g : G) :
    IsDeadEndElement P g =
      (∀ i : α, ∀ b : Bool, P.wordLength (g * P.wordProd [(i, b)]) ≤ P.wordLength g) := rfl
@[simp, grind =] lemma isDeadEndElement_iff {P : Group.Generators G α} {g : G} :
    IsDeadEndElement P g ↔
      ∀ i : α, ∀ b : Bool, P.wordLength (g * P.wordProd [(i, b)]) ≤ P.wordLength g := Iff.rfl

/-- `g : G` is a strict dead-end element (depth `≥ 2`) if every signed generator decreases `l`. -/
def IsStrictDeadEndElement (P : Group.Generators G α) (g : G) : Prop :=
  ∀ i : α, ∀ b : Bool, P.wordLength (g * P.wordProd [(i, b)]) < P.wordLength g
lemma isStrictDeadEndElement_def (P : Group.Generators G α) (g : G) :
    IsStrictDeadEndElement P g =
      (∀ i : α, ∀ b : Bool, P.wordLength (g * P.wordProd [(i, b)]) < P.wordLength g) := rfl
@[simp, grind =] lemma isStrictDeadEndElement_iff {P : Group.Generators G α} {g : G} :
    IsStrictDeadEndElement P g ↔
      ∀ i : α, ∀ b : Bool, P.wordLength (g * P.wordProd [(i, b)]) < P.wordLength g := Iff.rfl

/-- Every strict dead-end element is a dead-end element. -/
lemma IsStrictDeadEndElement.isDeadEndElement {P : Group.Generators G α} {g : G}
    (hg : IsStrictDeadEndElement P g) : IsDeadEndElement P g := fun i b ↦ (hg i b).le

/-- A signed word `w` is a dead-end word if `w` is geodesic and `P.wordProd w` is a dead end. -/
def IsDeadEndWord (P : Group.Generators G α) (w : List (α × Bool)) : Prop :=
  P.IsGeodesic w ∧ IsDeadEndElement P (P.wordProd w)
lemma isDeadEndWord_def (P : Group.Generators G α) (w : List (α × Bool)) :
    IsDeadEndWord P w = (P.IsGeodesic w ∧ IsDeadEndElement P (P.wordProd w)) := rfl
@[simp, grind =] lemma isDeadEndWord_iff {P : Group.Generators G α} {w : List (α × Bool)} :
    IsDeadEndWord P w ↔ P.IsGeodesic w ∧ IsDeadEndElement P (P.wordProd w) := Iff.rfl

/-- Equivalence between `IsDeadEndElement P g` and `Group.IsDeadEnd` at depth `1`. -/
theorem isDeadEndElement_iff_groupIsDeadEnd (P : Group.Generators G α) (g : G) :
    IsDeadEndElement P g ↔
      Group.IsDeadEnd (fun x ↦ (Group.wordLength (Set.range P.val) x : ℝ)) 1 g := by
  rw [isDeadEndElement_iff, Group.isDeadEnd_iff]
  constructor
  · intro hg h hh
    have hh_nat : P.wordLength h ≤ 1 := P.wordLength_eq_groupWordLength h ▸ by exact_mod_cast hh
    obtain ⟨l, hl_len, rfl⟩ := (P.wordLength_le_iff h).mp hh_nat
    rw [← P.wordLength_eq_groupWordLength, ← P.wordLength_eq_groupWordLength]
    rcases l with _ | ⟨⟨i, b⟩, _ | _⟩
    · simp
    · exact_mod_cast hg i b
    · simp at hl_len
  · intro hg i b
    have hstep : (Group.wordLength (Set.range P.val) (P.wordProd [(i, b)]) : ℝ) ≤ 1 := by
      rw [← P.wordLength_eq_groupWordLength]
      exact_mod_cast wordLength_wordProd_singleton_le_one P (i, b)
    have hle := hg (P.wordProd [(i, b)]) hstep
    rw [← P.wordLength_eq_groupWordLength, ← P.wordLength_eq_groupWordLength] at hle
    exact_mod_cast hle

end DeadEnds

section TupleNormalForms

/-- Normal form of rank `n` on `G`: an isomorphism `G ≃* Carrier` with `Carrier ≃ (Fin n → ℤ)`. -/
structure TupleNormalForm (G : Type*) [Group G] (n : ℕ) where
  /-- The normal-form carrier type. -/
  Carrier : Type*
  /-- Group structure on the normal-form carrier. -/
  [instGroupCarrier : Group Carrier]
  /-- Multiplicative isomorphism from `G` onto `Carrier`. -/
  mulEquiv : G ≃* Carrier
  /-- Underlying coordinate bijection with `Fin n → ℤ`. -/
  toTuple : Carrier ≃ (Fin n → ℤ)

instance {G : Type*} [Group G] {n : ℕ} (N : TupleNormalForm G n) : Group N.Carrier :=
  N.instGroupCarrier

/-- Coordinate map `G → (Fin n → ℤ)` of a `TupleNormalForm`. -/
def TupleNormalForm.coords {G : Type*} [Group G] {n : ℕ} (N : TupleNormalForm G n) (g : G) :
    Fin n → ℤ := N.toTuple (N.mulEquiv g)

/-- The coordinate map of a `TupleNormalForm` is bijective. -/
theorem TupleNormalForm.coords_bijective {G : Type*} [Group G] {n : ℕ} (N : TupleNormalForm G n) :
    Function.Bijective N.coords := N.toTuple.bijective.comp N.mulEquiv.bijective

/-- Canonical rank-`n` tuple normal form on `Fin n → Multiplicative ℤ`. -/
def intPowTupleNormalForm (n : ℕ) : TupleNormalForm (Fin n → Multiplicative ℤ) n where
  Carrier := Fin n → Multiplicative ℤ
  mulEquiv := MulEquiv.refl (Fin n → Multiplicative ℤ)
  toTuple := Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd

end TupleNormalForms

section DehnDerivations
variable {α : Type*}

/-- Elementary presentation steps over `⟨α | R⟩`: free insertion/reduction and relator
insertion/deletion for words whose free-group class lies in `R ∪ R⁻¹`. -/
inductive PresentationStep (R : Set (FreeGroup α)) :
    List (α × Bool) → List (α × Bool) → Prop
  | freeInsert (u v : List (α × Bool)) (p : α × Bool) :
      PresentationStep R (u ++ v) (u ++ p :: signedLetterInv p :: v)
  | freeReduce (u v : List (α × Bool)) (p : α × Bool) :
      PresentationStep R (u ++ p :: signedLetterInv p :: v) (u ++ v)
  | relatorInsert (u v r : List (α × Bool)) (hr : FreeGroup.mk r ∈ R ∪ R⁻¹) :
      PresentationStep R (u ++ v) (u ++ r ++ v)
  | relatorDelete (u v r : List (α × Bool)) (hr : FreeGroup.mk r ∈ R ∪ R⁻¹) :
      PresentationStep R (u ++ r ++ v) (u ++ v)

private lemma PresentationStep.symm {R : Set (FreeGroup α)} {w₁ w₂ : List (α × Bool)}
    (h : PresentationStep R w₁ w₂) : PresentationStep R w₂ w₁ := by
  cases h with
  | freeInsert u v p => exact .freeReduce u v p
  | freeReduce u v p => exact .freeInsert u v p
  | relatorInsert u v r hr => exact .relatorDelete u v r hr
  | relatorDelete u v r hr => exact .relatorInsert u v r hr

private lemma PresentationStep.append_left {R : Set (FreeGroup α)} (l : List (α × Bool))
    {w₁ w₂ : List (α × Bool)} (h : PresentationStep R w₁ w₂) :
    PresentationStep R (l ++ w₁) (l ++ w₂) := by
  cases h with
  | freeInsert u v p =>
    simpa only [List.append_assoc] using PresentationStep.freeInsert (R := R) (l ++ u) v p
  | freeReduce u v p =>
    simpa only [List.append_assoc] using PresentationStep.freeReduce (R := R) (l ++ u) v p
  | relatorInsert u v r hr =>
    simpa only [List.append_assoc] using PresentationStep.relatorInsert (l ++ u) v r hr
  | relatorDelete u v r hr =>
    simpa only [List.append_assoc] using PresentationStep.relatorDelete (l ++ u) v r hr

private lemma PresentationStep.append_right {R : Set (FreeGroup α)} (l : List (α × Bool))
    {w₁ w₂ : List (α × Bool)} (h : PresentationStep R w₁ w₂) :
    PresentationStep R (w₁ ++ l) (w₂ ++ l) := by
  cases h with
  | freeInsert u v p =>
    simpa only [List.append_assoc, List.cons_append] using
      PresentationStep.freeInsert (R := R) u (v ++ l) p
  | freeReduce u v p =>
    simpa only [List.append_assoc, List.cons_append] using
      PresentationStep.freeReduce (R := R) u (v ++ l) p
  | relatorInsert u v r hr =>
    simpa only [List.append_assoc] using PresentationStep.relatorInsert u (v ++ l) r hr
  | relatorDelete u v r hr =>
    simpa only [List.append_assoc] using PresentationStep.relatorDelete u (v ++ l) r hr

private lemma mk_eq_one_of_mem_union_inv {R : Set (FreeGroup α)} {x : FreeGroup α}
    (hx : x ∈ R ∪ R⁻¹) : PresentedGroup.mk R x = 1 :=
  hx.elim PresentedGroup.one_of_mem fun hxInv ↦ by
    rw [← inv_inv x, map_inv, PresentedGroup.one_of_mem (Set.mem_inv.mp hxInv), inv_one]

/-- Every `PresentationStep R` preserves evaluation in `PresentedGroup R`. -/
theorem PresentationStep.mk_eq {R : Set (FreeGroup α)} {w₁ w₂ : List (α × Bool)}
    (h : PresentationStep R w₁ w₂) :
    PresentedGroup.mk R (FreeGroup.mk w₁) = PresentedGroup.mk R (FreeGroup.mk w₂) := by
  cases h with
  | freeInsert u v p | freeReduce u v p =>
    have hred : FreeGroup.Red.Step (u ++ p :: signedLetterInv p :: v) (u ++ v) := by
      rcases p with ⟨i, b⟩; exact FreeGroup.Red.Step.not
    have hmk : FreeGroup.mk (u ++ p :: signedLetterInv p :: v) = FreeGroup.mk (u ++ v) :=
      Quot.sound hred
    rw [hmk]
  | relatorInsert u v r hr | relatorDelete u v r hr =>
    simp only [← FreeGroup.mul_mk, map_mul, mk_eq_one_of_mem_union_inv hr, mul_one]

private lemma reflTransGen_presentationStep_symm {R : Set (FreeGroup α)} {w₁ w₂ : List (α × Bool)}
    (h : Relation.ReflTransGen (PresentationStep R) w₁ w₂) :
    Relation.ReflTransGen (PresentationStep R) w₂ w₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

private lemma reflTransGen_presentationStep_append {R : Set (FreeGroup α)}
    {u₁ u₂ v₁ v₂ : List (α × Bool)}
    (hu : Relation.ReflTransGen (PresentationStep R) u₁ u₂)
    (hv : Relation.ReflTransGen (PresentationStep R) v₁ v₂) :
    Relation.ReflTransGen (PresentationStep R) (u₁ ++ v₁) (u₂ ++ v₂) :=
  (hu.lift (· ++ v₁) fun _ _ h ↦ h.append_right v₁).trans
    (hv.lift (u₂ ++ ·) fun _ _ h ↦ h.append_left u₂)

private lemma reflTransGen_presentationStep_of_mk_eq {R : Set (FreeGroup α)}
    {w₁ w₂ : List (α × Bool)} (h : FreeGroup.mk w₁ = FreeGroup.mk w₂) :
    Relation.ReflTransGen (PresentationStep R) w₁ w₂ := by
  have hofRed : ∀ {a b : List (α × Bool)}, FreeGroup.Red a b →
      Relation.ReflTransGen (PresentationStep R) a b := fun hr ↦ by
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih => rcases hstep with @⟨u, v, x, b⟩; exact ih.tail (.freeReduce u v (x, b))
  obtain ⟨w₃, h₁, h₂⟩ := FreeGroup.Red.exact.mp h
  exact (hofRed h₁).trans (reflTransGen_presentationStep_symm (hofRed h₂))

private lemma reflTransGen_presentationStep_invRev_append_self (R : Set (FreeGroup α))
    (w : List (α × Bool)) :
    Relation.ReflTransGen (PresentationStep R) (FreeGroup.invRev w ++ w) [] :=
  reflTransGen_presentationStep_of_mk_eq
    (by rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel, FreeGroup.one_eq_mk])

/-- A signed word `w` rewrites to `[]` by `PresentationStep R` iff `w` evaluates to `1` in
`PresentedGroup R`. -/
theorem reflTransGen_presentationStep_nil_iff {R : Set (FreeGroup α)} {w : List (α × Bool)} :
    Relation.ReflTransGen (PresentationStep R) w [] ↔
      PresentedGroup.mk R (FreeGroup.mk w) = 1 := by
  constructor
  · intro h
    have heq : PresentedGroup.mk R (FreeGroup.mk w) = PresentedGroup.mk R (FreeGroup.mk []) := by
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ ih => exact hstep.mk_eq.trans ih
    simpa [← FreeGroup.one_eq_mk] using heq
  · intro hw
    let H : Subgroup (FreeGroup α) :=
      { carrier := {x | ∀ l, FreeGroup.mk l = x → Relation.ReflTransGen (PresentationStep R) l []}
        one_mem' := fun l hl ↦ reflTransGen_presentationStep_of_mk_eq hl
        mul_mem' := fun {x y} hx hy l hl ↦ by
          rcases Quot.exists_rep x with ⟨lx, rfl⟩; rcases Quot.exists_rep y with ⟨ly, rfl⟩
          rw [FreeGroup.quot_mk_eq_mk, FreeGroup.quot_mk_eq_mk, FreeGroup.mul_mk] at hl
          exact (reflTransGen_presentationStep_of_mk_eq hl).trans
            (by simpa using reflTransGen_presentationStep_append (hx lx rfl) (hy ly rfl))
        inv_mem' := fun {x} hx l hl ↦ by
          rcases Quot.exists_rep x with ⟨lx, rfl⟩
          rw [FreeGroup.quot_mk_eq_mk, FreeGroup.inv_mk] at hl
          have h1 := reflTransGen_presentationStep_symm
            (reflTransGen_presentationStep_append (u₁ := FreeGroup.invRev lx) .refl (hx lx rfl))
          rw [List.append_nil] at h1
          exact (reflTransGen_presentationStep_of_mk_eq hl).trans
            (h1.trans (reflTransGen_presentationStep_invRev_append_self R lx)) }
    have hNorm : H.Normal := ⟨fun x hx g l hl ↦ by
      rcases Quot.exists_rep x with ⟨lx, rfl⟩; rcases Quot.exists_rep g with ⟨lg, rfl⟩
      rw [FreeGroup.quot_mk_eq_mk, FreeGroup.quot_mk_eq_mk] at hl
      have hconj : FreeGroup.mk l = FreeGroup.mk (lg ++ lx ++ FreeGroup.invRev lg) := by
        rw [hl, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
      refine (reflTransGen_presentationStep_of_mk_eq hconj).trans
        ((reflTransGen_presentationStep_append
          (reflTransGen_presentationStep_append .refl (hx lx rfl)) .refl).trans ?_)
      simpa using reflTransGen_presentationStep_invRev_append_self R (FreeGroup.invRev lg)⟩
    have hle : Subgroup.normalClosure R ≤ H := Subgroup.normalClosure_le_normal fun r hr l hl ↦
      .single (by simpa using PresentationStep.relatorDelete [] [] l (Or.inl (hl.symm ▸ hr)))
    exact hle (PresentedGroup.mk_eq_one_iff.mp hw) w rfl

/-- Indexed derivation of exact step count `n` under `PresentationStep R`. -/
inductive PresentationDerivation (R : Set (FreeGroup α)) :
    ℕ → List (α × Bool) → List (α × Bool) → Prop
  | refl (w : List (α × Bool)) : PresentationDerivation R 0 w w
  | step {n : ℕ} {w₁ w₂ w₃ : List (α × Bool)} :
      PresentationStep R w₁ w₂ → PresentationDerivation R n w₂ w₃ →
        PresentationDerivation R (n + 1) w₁ w₃

/-- Existence of a `PresentationDerivation R` is equivalent to `Relation.ReflTransGen`. -/
theorem exists_presentationDerivation_iff_reflTransGen {R : Set (FreeGroup α)}
    {w₁ w₂ : List (α × Bool)} :
    (∃ n : ℕ, PresentationDerivation R n w₁ w₂) ↔
      Relation.ReflTransGen (PresentationStep R) w₁ w₂ := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | refl => exact .refl
    | step hstep _ ih => exact .head hstep ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head hstep _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .step hstep hn⟩

/-- Minimum number of `PresentationStep R` moves needed to reduce `w` to `[]`
(`0` outside `ker`). -/
noncomputable def dehnArea (R : Set (FreeGroup α)) (w : List (α × Bool)) : ℕ :=
  sInf {n : ℕ | PresentationDerivation R n w []}
lemma dehnArea_def (R : Set (FreeGroup α)) (w : List (α × Bool)) :
    dehnArea R w = sInf {n : ℕ | PresentationDerivation R n w []} := rfl
@[simp, grind =] lemma dehnArea_nil (R : Set (FreeGroup α)) : dehnArea R [] = 0 :=
  Nat.le_zero.mp (Nat.sInf_le (PresentationDerivation.refl []))

/-- Every derivation of `w` to `[]` has step count at least `dehnArea R w`. -/
theorem dehnArea_le_of_derivation {R : Set (FreeGroup α)} {w : List (α × Bool)} {n : ℕ}
    (h : PresentationDerivation R n w []) : dehnArea R w ≤ n := Nat.sInf_le h

/-- Every identity word `w` in `PresentedGroup R` admits a derivation to `[]` of length
`dehnArea R w`. -/
theorem dehnArea_spec {R : Set (FreeGroup α)} {w : List (α × Bool)}
    (hw : PresentedGroup.mk R (FreeGroup.mk w) = 1) :
    PresentationDerivation R (dehnArea R w) w [] := by
  obtain ⟨n, hn⟩ := exists_presentationDerivation_iff_reflTransGen.mpr
    (reflTransGen_presentationStep_nil_iff.mpr hw)
  exact Nat.sInf_mem (s := {n : ℕ | PresentationDerivation R n w []}) ⟨n, hn⟩

/-- For identity words `w`, `dehnArea R w = 0` holds if and only if `w = []`. -/
theorem dehnArea_eq_zero_iff_of_mk_eq_one {R : Set (FreeGroup α)} {w : List (α × Bool)}
    (hw : PresentedGroup.mk R (FreeGroup.mk w) = 1) :
    dehnArea R w = 0 ↔ w = [] := by
  refine ⟨fun h0 ↦ ?_, fun hnil ↦ hnil ▸ dehnArea_nil R⟩
  have hspec := dehnArea_spec hw; rw [h0] at hspec; cases hspec; rfl

/-- Any nonempty relator word `r` with `FreeGroup.mk r ∈ R ∪ R⁻¹` has Dehn area `1`. -/
theorem dehnArea_eq_one_of_mem_relators {R : Set (FreeGroup α)} {r : List (α × Bool)}
    (hr : FreeGroup.mk r ∈ R ∪ R⁻¹) (hne : r ≠ []) : dehnArea R r = 1 := by
  have hle : dehnArea R r ≤ 1 := dehnArea_le_of_derivation
    (.step (by simpa using PresentationStep.relatorDelete [] [] r hr) (.refl []))
  have hne0 := mt (dehnArea_eq_zero_iff_of_mk_eq_one (mk_eq_one_of_mem_union_inv hr)).mp hne
  omega

end DehnDerivations

/-! ### 3. Evenly Presented Groups, Word-Length Parity, and Geodesic Continuation -/

section EvenRelators
variable {α : Type*}

/-- Free-group parity homomorphism sending every generator of `α` to `1 : ZMod 2`. -/
def freeParityHom : FreeGroup α →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ZMod 2)
lemma freeParityHom_def :
    freeParityHom (α := α) = FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ZMod 2) := rfl
@[simp] lemma freeParityHom_of (i : α) :
    freeParityHom (FreeGroup.of i) = Multiplicative.ofAdd (1 : ZMod 2) := FreeGroup.lift_apply_of

/-- Evaluating `freeParityHom` on `FreeGroup.mk w` computes `(w.length : ZMod 2)`. -/
@[simp] theorem freeParityHom_mk (w : List (α × Bool)) :
    freeParityHom (FreeGroup.mk w) = Multiplicative.ofAdd (w.length : ZMod 2) := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, List.length_nil, Nat.cast_zero, ofAdd_zero]
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    have hhead : FreeGroup.mk ((i, b) :: w) = FreeGroup.mk [(i, b)] * FreeGroup.mk w := rfl
    have hsingle : freeParityHom (FreeGroup.mk [(i, b)]) = Multiplicative.ofAdd (1 : ZMod 2) := by
      cases b
      · have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [hinv, map_inv, freeParityHom_of, ← ofAdd_neg]; congr 1
      · exact freeParityHom_of i
    rw [hhead, map_mul, hsingle, ih, ← ofAdd_add, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm]

/-- Decidability-free even-relator condition: every relator lies in `ker freeParityHom`. -/
def HasEvenRelatorParity (R : Set (FreeGroup α)) : Prop := ∀ r ∈ R, freeParityHom r = 1
lemma hasEvenRelatorParity_def (R : Set (FreeGroup α)) :
    HasEvenRelatorParity R = ∀ r ∈ R, freeParityHom r = 1 := rfl

/-- Over `[DecidableEq α]`, `R` has even relators if `r.toWord.length` is even for all `r ∈ R`. -/
def HasEvenRelators [DecidableEq α] (R : Set (FreeGroup α)) : Prop := ∀ r ∈ R, Even r.toWord.length
lemma hasEvenRelators_def [DecidableEq α] (R : Set (FreeGroup α)) :
    HasEvenRelators R = ∀ r ∈ R, Even r.toWord.length := rfl

/-- Equivalence of `HasEvenRelators R` and `HasEvenRelatorParity R` over `[DecidableEq α]`. -/
theorem hasEvenRelators_iff_hasEvenRelatorParity [DecidableEq α] {R : Set (FreeGroup α)} :
    HasEvenRelators R ↔ HasEvenRelatorParity R := by
  refine forall₂_congr fun r _ ↦ ?_
  conv_rhs => rw [← FreeGroup.mk_toWord (x := r), freeParityHom_mk]
  rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff_even]

/-- Quotient parity homomorphism `PresentedGroup R →* Multiplicative (ZMod 2)`. -/
def parityHom {R : Set (FreeGroup α)} (hR : HasEvenRelatorParity R) :
    PresentedGroup R →* Multiplicative (ZMod 2) := PresentedGroup.toGroup hR
@[simp] lemma parityHom_of {R : Set (FreeGroup α)} (hR : HasEvenRelatorParity R) (i : α) :
    parityHom hR (PresentedGroup.of i) = Multiplicative.ofAdd (1 : ZMod 2) :=
  PresentedGroup.toGroup.of hR
@[simp] lemma parityHom_mk {R : Set (FreeGroup α)} (hR : HasEvenRelatorParity R)
    (x : FreeGroup α) : parityHom hR (PresentedGroup.mk R x) = freeParityHom x :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom ((parityHom hR).comp (PresentedGroup.mk R)) freeParityHom
      fun i ↦ parityHom_of hR i) x
lemma parityHom_wordProd {R : Set (FreeGroup α)} (hR : HasEvenRelatorParity R)
    (w : List (α × Bool)) :
    parityHom hR ((presentedGenerators R).wordProd w) =
      Multiplicative.ofAdd (w.length : ZMod 2) := by
  rw [presentedGenerators_wordProd_eq_mk, parityHom_mk, freeParityHom_mk]

/-- Under `HasEvenRelatorParity R`, `l([w]) ≡ w.length [MOD 2]` for every signed word `w`. -/
theorem wordLength_modeq_two_of_parity {R : Set (FreeGroup α)} (hR : HasEvenRelatorParity R)
    (w : List (α × Bool)) :
    (presentedGenerators R).wordLength ((presentedGenerators R).wordProd w) ≡ w.length [MOD 2] := by
  obtain ⟨u, hu_geo, hu_prod⟩ :=
    (presentedGenerators R).exists_isGeodesic ((presentedGenerators R).wordProd w)
  have hpar := congrArg (parityHom hR) hu_prod
  rw [parityHom_wordProd, parityHom_wordProd, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.natCast_eq_natCast_iff] at hpar
  rwa [← hu_prod, hu_geo.eq]

/-- Under `HasEvenRelators R`, `l([w]) ≡ w.length [MOD 2]` for every signed word `w`. -/
theorem wordLength_modeq_two_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (w : List (α × Bool)) :
    (presentedGenerators R).wordLength ((presentedGenerators R).wordProd w) ≡ w.length [MOD 2] :=
  wordLength_modeq_two_of_parity (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) w

/-- Under `HasEvenRelatorParity R`, right multiplication by any signed generator changes `l`. -/
theorem wordLength_mul_singleton_ne_of_parity {R : Set (FreeGroup α)} (hR : HasEvenRelatorParity R)
    (g : PresentedGroup R) (i : α) (b : Bool) :
    (presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) ≠
      (presentedGenerators R).wordLength g := by
  obtain ⟨w, hw_geo, rfl⟩ := (presentedGenerators R).exists_isGeodesic g
  have hmod := wordLength_modeq_two_of_parity hR (w ++ [(i, b)])
  rw [(presentedGenerators R).wordProd_append, List.length_append, List.length_singleton,
    ← hw_geo.eq] at hmod
  intro heq
  rw [heq] at hmod
  have h' : (presentedGenerators R).wordLength ((presentedGenerators R).wordProd w) + 0 ≡
      (presentedGenerators R).wordLength ((presentedGenerators R).wordProd w) + 1 [MOD 2] := by
    rwa [Nat.add_zero]
  have h01 : 0 % 2 = 1 % 2 := Nat.ModEq.add_left_cancel' _ h'
  omega

/-- Under `HasEvenRelators R`, right multiplication by any signed generator changes word length. -/
theorem wordLength_mul_singleton_ne_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (g : PresentedGroup R) (i : α) (b : Bool) :
    (presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) ≠
      (presentedGenerators R).wordLength g :=
  wordLength_mul_singleton_ne_of_parity (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) g i b

/-- Under `HasEvenRelatorParity R`, right multiplication by a signed generator shifts `l` by
`±1`. -/
theorem wordLength_mul_singleton_dichotomy_of_parity {R : Set (FreeGroup α)}
    (hR : HasEvenRelatorParity R) (g : PresentedGroup R) (i : α) (b : Bool) :
    (presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) =
        (presentedGenerators R).wordLength g + 1 ∨
      (presentedGenerators R).wordLength g =
        (presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) + 1 := by
  have h1 := wordLength_mul_singleton_le (presentedGenerators R) g (i, b)
  have h2 := wordLength_le_mul_singleton_add_one (presentedGenerators R) g (i, b)
  have hne := wordLength_mul_singleton_ne_of_parity hR g i b
  omega

/-- Under `HasEvenRelators R`, right multiplication by a signed generator shifts `l` by `±1`. -/
theorem wordLength_mul_singleton_dichotomy_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (g : PresentedGroup R) (i : α) (b : Bool) :
    (presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) =
        (presentedGenerators R).wordLength g + 1 ∨
      (presentedGenerators R).wordLength g =
        (presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) + 1 :=
  wordLength_mul_singleton_dichotomy_of_parity
    (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) g i b

/-- Integer-cast `±1` step formula `l(g s) = l(g) ± 1` under `HasEvenRelators R`. -/
theorem wordLength_mul_singleton_int_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (g : PresentedGroup R) (i : α) (b : Bool) :
    ((presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) : ℤ) =
        ((presentedGenerators R).wordLength g : ℤ) + 1 ∨
      ((presentedGenerators R).wordLength (g * (presentedGenerators R).wordProd [(i, b)]) : ℤ) =
        ((presentedGenerators R).wordLength g : ℤ) - 1 := by
  rcases wordLength_mul_singleton_dichotomy_of_even hR g i b with hplus | hminus
  · left; exact_mod_cast hplus
  · right; omega

/-- Absence of depth-`1` dead ends under `HasEvenRelatorParity R`. -/
theorem isDeadEndElement_iff_isStrictDeadEndElement_of_parity {R : Set (FreeGroup α)}
    (hR : HasEvenRelatorParity R) (g : PresentedGroup R) :
    IsDeadEndElement (presentedGenerators R) g ↔
      IsStrictDeadEndElement (presentedGenerators R) g :=
  ⟨fun hg i b ↦ lt_of_le_of_ne (hg i b) (wordLength_mul_singleton_ne_of_parity hR g i b),
    IsStrictDeadEndElement.isDeadEndElement⟩

/-- Absence of depth-`1` dead ends under `HasEvenRelators R`. -/
theorem isDeadEndElement_iff_isStrictDeadEndElement_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (g : PresentedGroup R) :
    IsDeadEndElement (presentedGenerators R) g ↔
      IsStrictDeadEndElement (presentedGenerators R) g :=
  isDeadEndElement_iff_isStrictDeadEndElement_of_parity
    (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) g

/-- Under `HasEvenRelatorParity R`, every dead end of depth at least `1` also satisfies the
depth-`2` dead-end inequality, so no element has exact dead-end depth `1`. -/
theorem isDeadEnd_two_of_isDeadEnd_one_of_parity {R : Set (FreeGroup α)}
    (hR : HasEvenRelatorParity R) (g : PresentedGroup R)
    (hg : Group.IsDeadEnd
      (fun x ↦ (Group.wordLength (Set.range (presentedGenerators R).val) x : ℝ)) 1 g) :
    Group.IsDeadEnd
      (fun x ↦ (Group.wordLength (Set.range (presentedGenerators R).val) x : ℝ)) 2 g := by
  have hstrict : IsStrictDeadEndElement (presentedGenerators R) g :=
    (isDeadEndElement_iff_isStrictDeadEndElement_of_parity hR g).mp
      ((isDeadEndElement_iff_groupIsDeadEnd (presentedGenerators R) g).mpr hg)
  rw [Group.isDeadEnd_iff]
  intro h hh
  have hh_nat : (presentedGenerators R).wordLength h ≤ 2 :=
    (presentedGenerators R).wordLength_eq_groupWordLength h ▸ by exact_mod_cast hh
  obtain ⟨l, hl_len, rfl⟩ := ((presentedGenerators R).wordLength_le_iff h).mp hh_nat
  rw [← (presentedGenerators R).wordLength_eq_groupWordLength,
    ← (presentedGenerators R).wordLength_eq_groupWordLength]
  rcases l with _ | ⟨⟨i₁, b₁⟩, _ | ⟨⟨i₂, b₂⟩, _ | _⟩⟩
  · simp
  · exact_mod_cast (hstrict i₁ b₁).le
  · have hstep1 : (presentedGenerators R).wordLength
        (g * (presentedGenerators R).wordProd [(i₁, b₁)]) + 1 ≤
        (presentedGenerators R).wordLength g := hstrict i₁ b₁
    have hstep2 := wordLength_mul_singleton_le (presentedGenerators R)
      (g * (presentedGenerators R).wordProd [(i₁, b₁)]) (i₂, b₂)
    have hprod : g * (presentedGenerators R).wordProd [(i₁, b₁), (i₂, b₂)] =
        g * (presentedGenerators R).wordProd [(i₁, b₁)] *
          (presentedGenerators R).wordProd [(i₂, b₂)] := by
      rw [mul_assoc, ← (presentedGenerators R).wordProd_append]; rfl
    rw [hprod]
    exact_mod_cast le_trans hstep2 hstep1
  · simp at hl_len

/-- Under `HasEvenRelators R`, every depth-`1` dead end is also a depth-`2` dead end, so no
element has exact dead-end depth `1`. -/
theorem isDeadEnd_two_of_isDeadEnd_one_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (g : PresentedGroup R)
    (hg : Group.IsDeadEnd
      (fun x ↦ (Group.wordLength (Set.range (presentedGenerators R).val) x : ℝ)) 1 g) :
    Group.IsDeadEnd
      (fun x ↦ (Group.wordLength (Set.range (presentedGenerators R).val) x : ℝ)) 2 g :=
  isDeadEnd_two_of_isDeadEnd_one_of_parity (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) g hg

/-- Last-letter geodesic continuation criterion under `HasEvenRelatorParity R`. -/
theorem isGeodesic_append_singleton_iff_of_parity {R : Set (FreeGroup α)}
    (hR : HasEvenRelatorParity R) {w : List (α × Bool)}
    (hw : (presentedGenerators R).IsGeodesic w) (p : α × Bool) :
    (presentedGenerators R).IsGeodesic (w ++ [p]) ↔
      ¬ ∃ u : List (α × Bool), (presentedGenerators R).IsGeodesic u ∧
          (presentedGenerators R).wordProd u = (presentedGenerators R).wordProd w ∧
            ∃ v : List (α × Bool), u = v ++ [signedLetterInv p] := by
  constructor
  · rintro hwp ⟨u, hu_geo, hu_prod, v, rfl⟩
    have hprod :
        (presentedGenerators R).wordProd (w ++ [p]) = (presentedGenerators R).wordProd v := by
      rw [(presentedGenerators R).wordProd_append, ← hu_prod,
        (presentedGenerators R).wordProd_append, mul_assoc, wordProd_singleton_signedLetterInv,
        inv_mul_cancel, mul_one]
    have hle := hprod ▸ (presentedGenerators R).wordLength_wordProd_le v
    have hlen_u : (v ++ [signedLetterInv p]).length = w.length := by
      rw [← hu_geo.eq, hu_prod, hw.eq]
    rw [hwp.eq, List.length_append, List.length_singleton] at hle
    rw [List.length_append, List.length_singleton] at hlen_u; omega
  · intro hno
    rcases p with ⟨i, b⟩
    rcases wordLength_mul_singleton_dichotomy_of_parity hR
      ((presentedGenerators R).wordProd w) i b with hplus | hminus
    · rw [Group.Generators.IsGeodesic, (presentedGenerators R).wordProd_append, hplus, hw.eq,
        List.length_append, List.length_singleton]
    · obtain ⟨v, hv_geo, hv_prod⟩ := (presentedGenerators R).exists_isGeodesic
        ((presentedGenerators R).wordProd w * (presentedGenerators R).wordProd [(i, b)])
      have hprod_u : (presentedGenerators R).wordProd (v ++ [signedLetterInv (i, b)]) =
          (presentedGenerators R).wordProd w := by
        rw [(presentedGenerators R).wordProd_append, hv_prod, wordProd_singleton_signedLetterInv,
          mul_inv_cancel_right]
      have hv_len : v.length + 1 = w.length := by rw [← hv_geo.eq, hv_prod, ← hminus, hw.eq]
      have hu_geo : (presentedGenerators R).IsGeodesic (v ++ [signedLetterInv (i, b)]) := by
        rw [Group.Generators.IsGeodesic, hprod_u, hw.eq, List.length_append, List.length_singleton,
          hv_len]
      exact (hno ⟨v ++ [signedLetterInv (i, b)], hu_geo, hprod_u, v, rfl⟩).elim

/-- Last-letter geodesic continuation criterion under `HasEvenRelators R`. -/
theorem isGeodesic_append_singleton_iff_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) {w : List (α × Bool)}
    (hw : (presentedGenerators R).IsGeodesic w) (p : α × Bool) :
    (presentedGenerators R).IsGeodesic (w ++ [p]) ↔
      ¬ ∃ u : List (α × Bool), (presentedGenerators R).IsGeodesic u ∧
          (presentedGenerators R).wordProd u = (presentedGenerators R).wordProd w ∧
            ∃ v : List (α × Bool), u = v ++ [signedLetterInv p] :=
  isGeodesic_append_singleton_iff_of_parity
    (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) hw p

private lemma eq_dropLast_append_of_getLast? {β : Type*} {l : List β} {a : β}
    (h : l.getLast? = some a) : l = l.dropLast ++ [a] := by
  have hne : l ≠ [] := fun hnil ↦ by simp [hnil] at h
  have hget : l.getLast hne = a := by
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
  exact hget ▸ (List.dropLast_append_getLast hne).symm

/-- Free-group version of the last-letter geodesic continuation criterion on `geodesicLanguage`. -/
theorem isFreeGroupGeodesic_mul_singleton_iff_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) {x : FreeGroup α} (hx : x ∈ geodesicLanguage R) (p : α × Bool) :
    (x * FreeGroup.mk [p] ∈ geodesicLanguage R ∧ x.toWord.getLast? ≠ some (signedLetterInv p)) ↔
      ¬ ∃ y ∈ geodesicLanguage R, PresentedGroup.mk R y = PresentedGroup.mk R x ∧
          y.toWord.getLast? = some (signedLetterInv p) := by
  have hword := isGeodesic_append_singleton_iff_of_even hR
    (isFreeGroupGeodesic_iff_isGeodesic_toWord.mp hx) p
  constructor
  · rintro ⟨hmul, hlast⟩ ⟨y, hy_mem, hy_mk, hy_last⟩
    have hwp_geo : (presentedGenerators R).IsGeodesic (x.toWord ++ [p]) := by
      rcases p with ⟨i, b⟩
      have hlast' : x.toWord.getLast? ≠ some (i, !b) := hlast
      have htoWord : (x * FreeGroup.mk [(i, b)]).toWord = x.toWord ++ [(i, b)] := by
        rw [FreeGroup.toWord_mul_mk_eq, ite_eq_right_iff.mpr fun h ↦ (hlast' h).elim,
          List.concat_eq_append]
      exact htoWord ▸ isFreeGroupGeodesic_iff_isGeodesic_toWord.mp hmul
    refine hword.mp hwp_geo ⟨y.toWord, isFreeGroupGeodesic_iff_isGeodesic_toWord.mp hy_mem, ?_,
      y.toWord.dropLast, eq_dropLast_append_of_getLast? hy_last⟩
    simp [FreeGroup.mk_toWord, hy_mk]
  · intro hno
    have hwp_geo : (presentedGenerators R).IsGeodesic (x.toWord ++ [p]) := by
      refine hword.mpr ?_
      rintro ⟨u, hu_geo, hu_prod, v, rfl⟩
      obtain ⟨hu_red, hu_mem⟩ := isGeodesic_iff_isReduced_and_mem_geodesicLanguage.mp hu_geo
      refine hno ⟨FreeGroup.mk (v ++ [signedLetterInv p]), hu_mem, ?_, ?_⟩
      · simpa [presentedGenerators_wordProd_eq_mk, FreeGroup.mk_toWord] using hu_prod
      · rw [FreeGroup.toWord_mk, hu_red.reduce_eq, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hlast : x.toWord.getLast? ≠ some (signedLetterInv p) := fun hlast_eq ↦ by
      have hstep : FreeGroup.Red.Step (x.toWord ++ [p]) x.toWord.dropLast := by
        rw [eq_dropLast_append_of_getLast? hlast_eq, List.append_assoc]
        rcases p with ⟨i, b⟩
        simpa using
          FreeGroup.Red.Step.not_rev (L₁ := x.toWord.dropLast) (L₂ := []) (x := i) (b := b)
      exact (isReduced_of_isGeodesic hwp_geo).not_step hstep
    have hmk_eq : FreeGroup.mk (x.toWord ++ [p]) = x * FreeGroup.mk [p] := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    exact ⟨hmk_eq ▸ (isGeodesic_iff_isReduced_and_mem_geodesicLanguage.mp hwp_geo).2, hlast⟩

/-- Unconditionally for any `(G, P)`, `g` is a strict dead end iff for every signed letter `p`, `g`
has a geodesic representative ending with `p`. -/
theorem isStrictDeadEndElement_iff_forall_lastLetter {G : Type*} [Group G]
    (P : Group.Generators G α) (g : G) :
    IsStrictDeadEndElement P g ↔ ∀ p : α × Bool, ∃ u : List (α × Bool),
      P.IsGeodesic u ∧ P.wordProd u = g ∧ ∃ v : List (α × Bool), u = v ++ [p] := by
  constructor
  · intro hg p
    have hlt : P.wordLength (g * P.wordProd [signedLetterInv p]) < P.wordLength g := by
      rcases p with ⟨i, b⟩; exact hg i (!b)
    have hge := wordLength_le_mul_singleton_add_one P g (signedLetterInv p)
    have heq : P.wordLength g = P.wordLength (g * P.wordProd [signedLetterInv p]) + 1 := by omega
    obtain ⟨v, hv_geo, hv_prod⟩ := P.exists_isGeodesic (g * P.wordProd [signedLetterInv p])
    have hu_prod : P.wordProd (v ++ [p]) = g := by
      rw [P.wordProd_append, hv_prod, wordProd_singleton_signedLetterInv, inv_mul_cancel_right]
    have hu_geo : P.IsGeodesic (v ++ [p]) := by
      rw [Group.Generators.IsGeodesic, hu_prod, heq, ← hv_prod, hv_geo.eq, List.length_append,
        List.length_singleton]
    exact ⟨v ++ [p], hu_geo, hu_prod, v, rfl⟩
  · intro hall i b
    obtain ⟨u, hu_geo, rfl, v, rfl⟩ := hall (signedLetterInv (i, b))
    have hprod :
        P.wordProd (v ++ [signedLetterInv (i, b)]) * P.wordProd [(i, b)] = P.wordProd v := by
      rw [P.wordProd_append, mul_assoc, wordProd_singleton_signedLetterInv, inv_mul_cancel,
        mul_one]
    have hv_geo : P.IsGeodesic v := isGeodesic_of_append_left hu_geo
    rw [hprod, hv_geo.eq, hu_geo.eq, List.length_append, List.length_singleton]; omega

/-- Dead-end last-letter criterion under `HasEvenRelatorParity R`. -/
theorem isDeadEndElement_iff_forall_lastLetter_of_parity {R : Set (FreeGroup α)}
    (hR : HasEvenRelatorParity R) (g : PresentedGroup R) :
    IsDeadEndElement (presentedGenerators R) g ↔ ∀ p : α × Bool, ∃ u : List (α × Bool),
      (presentedGenerators R).IsGeodesic u ∧ (presentedGenerators R).wordProd u = g ∧
        ∃ v : List (α × Bool), u = v ++ [p] := by
  rw [isDeadEndElement_iff_isStrictDeadEndElement_of_parity hR,
    isStrictDeadEndElement_iff_forall_lastLetter]

/-- Dead-end last-letter criterion under `HasEvenRelators R`. -/
theorem isDeadEndElement_iff_forall_lastLetter_of_even [DecidableEq α] {R : Set (FreeGroup α)}
    (hR : HasEvenRelators R) (g : PresentedGroup R) :
    IsDeadEndElement (presentedGenerators R) g ↔ ∀ p : α × Bool, ∃ u : List (α × Bool),
      (presentedGenerators R).IsGeodesic u ∧ (presentedGenerators R).wordProd u = g ∧
        ∃ v : List (α × Bool), u = v ++ [p] :=
  isDeadEndElement_iff_forall_lastLetter_of_parity
    (hasEvenRelators_iff_hasEvenRelatorParity.mp hR) g

end EvenRelators

/-! ### 4. Standard-Language Prefix Criterion for Absence of Dead Ends -/

section PrefixLanguageCriterion
variable {α G : Type*} [Group G]

/-- General dead-end-freeness criterion: if `St` consists of geodesic words representing every
element of `G` and every word in `St` is a strict prefix of another word in `St`, then `G` has no
dead-end elements with respect to `P`. -/
theorem not_isDeadEndElement_of_strictPrefix_language (P : Group.Generators G α)
    (St : Set (List (α × Bool))) (hGeo : ∀ w ∈ St, P.IsGeodesic w)
    (hRep : ∀ g : G, ∃ w ∈ St, P.wordProd w = g) (hPref : ∀ w ∈ St, ∃ u ∈ St, w <+: u ∧ w ≠ u)
    (g : G) : ¬ IsDeadEndElement P g := by
  intro hg
  obtain ⟨w, hwSt, rfl⟩ := hRep g
  obtain ⟨u, huSt, ⟨_ | ⟨⟨i, b⟩, tl⟩, rfl⟩, hne⟩ := hPref w hwSt
  · exact hne (by simp)
  · have hwp_geo : P.IsGeodesic (w ++ [(i, b)]) :=
      isGeodesic_of_prefix ⟨tl, by simp⟩ (hGeo _ huSt)
    have hle := hg i b
    rw [← P.wordProd_append, hwp_geo.eq, (hGeo w hwSt).eq, List.length_append,
      List.length_singleton] at hle; omega

/-- Metric formulation of `not_isDeadEndElement_of_strictPrefix_language` via `Group.IsDeadEnd`. -/
theorem not_groupIsDeadEnd_of_strictPrefix_language (P : Group.Generators G α)
    (St : Set (List (α × Bool))) (hGeo : ∀ w ∈ St, P.IsGeodesic w)
    (hRep : ∀ g : G, ∃ w ∈ St, P.wordProd w = g) (hPref : ∀ w ∈ St, ∃ u ∈ St, w <+: u ∧ w ≠ u)
    (g : G) : ¬ Group.IsDeadEnd (fun x ↦ (Group.wordLength (Set.range P.val) x : ℝ)) 1 g := by
  rw [← isDeadEndElement_iff_groupIsDeadEnd]
  exact not_isDeadEndElement_of_strictPrefix_language P St hGeo hRep hPref g

/-- Specialization of the strict-prefix geodesic-language criterion to `PresentedGroup R`. -/
theorem not_isDeadEndElement_presented_of_strictPrefix_language (R : Set (FreeGroup α))
    (St : Set (List (α × Bool))) (hGeo : ∀ w ∈ St, (presentedGenerators R).IsGeodesic w)
    (hRep : ∀ g : PresentedGroup R, ∃ w ∈ St, (presentedGenerators R).wordProd w = g)
    (hPref : ∀ w ∈ St, ∃ u ∈ St, w <+: u ∧ w ≠ u)
    (g : PresentedGroup R) : ¬ IsDeadEndElement (presentedGenerators R) g :=
  not_isDeadEndElement_of_strictPrefix_language (presentedGenerators R) St hGeo hRep hPref g

/-- Free-group formulation of the strict-prefix geodesic-language criterion for `St ⊆ F(α)`. -/
theorem not_isDeadEndElement_of_freeGroup_strictPrefix_language [DecidableEq α]
    (R : Set (FreeGroup α)) (St : Set (FreeGroup α)) (hGeo : St ⊆ geodesicLanguage R)
    (hRep : ∀ g : PresentedGroup R, ∃ x ∈ St, PresentedGroup.mk R x = g)
    (hPref : ∀ x ∈ St, ∃ y ∈ St, x.toWord <+: y.toWord ∧ x ≠ y)
    (g : PresentedGroup R) : ¬ IsDeadEndElement (presentedGenerators R) g := by
  refine not_isDeadEndElement_presented_of_strictPrefix_language R (FreeGroup.toWord '' St) ?_ ?_
    ?_ g
  · rintro _ ⟨x, hx, rfl⟩; exact isFreeGroupGeodesic_iff_isGeodesic_toWord.mp (hGeo hx)
  · intro h; obtain ⟨x, hx, rfl⟩ := hRep h
    exact ⟨x.toWord, ⟨x, hx, rfl⟩, by simp [FreeGroup.mk_toWord]⟩
  · rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hpre, hne⟩ := hPref x hx
    exact ⟨y.toWord, ⟨y, hy, rfl⟩, hpre, fun h ↦ hne (FreeGroup.toWord_injective h)⟩

end PrefixLanguageCriterion

/-! ### 5. Sharpness Counterexamples on Cyclic Presentations -/

section Counterexamples

private lemma wordLength_of_eq_one_of_ne_one {α : Type*} {R : Set (FreeGroup α)} {i : α}
    (hne : (PresentedGroup.of i : PresentedGroup R) ≠ 1) :
    (presentedGenerators R).wordLength (PresentedGroup.of i) = 1 := by
  have hle : (presentedGenerators R).wordLength (PresentedGroup.of i) ≤ 1 := by
    simpa using (presentedGenerators R).wordLength_wordProd_le [(i, true)]
  have hne0 := mt (presentedGenerators R).wordLength_eq_zero_iff.mp hne
  omega

/-- Single-relator set `{a³}` presenting the cyclic group of odd order `3` over `Unit`. -/
def cyclicThreeRelators : Set (FreeGroup Unit) := {FreeGroup.of () ^ 3}

private def cyclicThreeToZMod : PresentedGroup cyclicThreeRelators →* Multiplicative (ZMod 3) :=
  PresentedGroup.toGroup (f := fun _ : Unit ↦ Multiplicative.ofAdd (1 : ZMod 3)) (by
    intro r hr; rw [Set.mem_singleton_iff.mp hr, map_pow, FreeGroup.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (by decide))

private lemma cyclicThreeToZMod_of :
    cyclicThreeToZMod (PresentedGroup.of ()) = Multiplicative.ofAdd (1 : ZMod 3) :=
  PresentedGroup.toGroup.of _

/-- Counterexample confirming `HasEvenRelators` is required in the dead-end last-letter criterion:
in `⟨a | a³ = 1⟩`, `a` is a dead end of depth `1` with no geodesic representative ending in
`a⁻¹`. -/
theorem cyclicThree_deadEnd_without_inv_lastLetter :
    cyclicThreeRelators.Finite ∧
      ¬ HasEvenRelators cyclicThreeRelators ∧
      IsDeadEndElement (presentedGenerators cyclicThreeRelators) (PresentedGroup.of ()) ∧
      ¬ ∃ u : List (Unit × Bool), (presentedGenerators cyclicThreeRelators).IsGeodesic u ∧
          (presentedGenerators cyclicThreeRelators).wordProd u = PresentedGroup.of () ∧
            ∃ v : List (Unit × Bool), u = v ++ [((), false)] := by
  have hnot_even : ¬ HasEvenRelators cyclicThreeRelators := fun heven ↦ by
    rcases (by simpa using heven (FreeGroup.of () ^ 3) rfl : Even 3) with ⟨k, hk⟩; omega
  have ha_ne_one : (PresentedGroup.of () : PresentedGroup cyclicThreeRelators) ≠ 1 := fun h1 ↦ by
    have hm := congrArg cyclicThreeToZMod h1
    rw [cyclicThreeToZMod_of, cyclicThreeToZMod.map_one, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff] at hm
    exact one_ne_zero hm
  have hlen_a := wordLength_of_eq_one_of_ne_one ha_ne_one
  have hcube : (PresentedGroup.of () : PresentedGroup cyclicThreeRelators) ^ 3 = 1 := by
    simpa [PresentedGroup.of] using
      PresentedGroup.one_of_mem (rels := cyclicThreeRelators) (x := FreeGroup.of () ^ 3) rfl
  have hdead :
      IsDeadEndElement (presentedGenerators cyclicThreeRelators) (PresentedGroup.of ()) := by
    rintro ⟨⟩ (_ | _) <;> rw [hlen_a]
    · simp
    · have hsq : PresentedGroup.of (rels := cyclicThreeRelators) () * PresentedGroup.of () =
          (PresentedGroup.of ())⁻¹ :=
        eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hcube)
      change (presentedGenerators cyclicThreeRelators).wordLength
        (PresentedGroup.of () * PresentedGroup.of ()) ≤ 1
      rw [hsq]; exact wordLength_wordProd_singleton_le_one _ ((), false)
  refine ⟨Set.finite_singleton _, hnot_even, hdead, ?_⟩
  rintro ⟨u, hu_geo, hu_prod, v, rfl⟩
  have hv_len : v.length = 0 := by
    have h1 := hu_geo.eq; rw [hu_prod, hlen_a, List.length_append, List.length_singleton] at h1
    omega
  rw [List.eq_nil_of_length_eq_zero hv_len, List.nil_append] at hu_prod
  have hm := congrArg cyclicThreeToZMod hu_prod
  change cyclicThreeToZMod (PresentedGroup.of ())⁻¹ = cyclicThreeToZMod (PresentedGroup.of ()) at hm
  rw [map_inv, cyclicThreeToZMod_of, ← ofAdd_neg, Multiplicative.ofAdd.injective.eq_iff] at hm
  exact absurd hm (by decide)

/-- Single-relator set `{a²}` presenting `ℤ/2ℤ` over `Unit`. -/
def cyclicTwoRelators : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}

private lemma hasEvenRelators_cyclicTwoRelators : HasEvenRelators cyclicTwoRelators := by
  intro r hr; rw [Set.mem_singleton_iff.mp hr, FreeGroup.toWord_of_pow, List.length_replicate]
  exact ⟨1, rfl⟩

/-- Standard geodesic transversal `{[], [((), true)]}` for `PresentedGroup cyclicTwoRelators`. -/
def cyclicTwoLanguage : Set (List (Unit × Bool)) := {[], [((), true)]}

/-- Counterexample confirming that strict prefix `w <+: u ∧ w ≠ u` cannot be weakened to `w <+: u`
even for finitely generated evenly presented groups: `⟨a | a² = 1⟩` with `St = {[], [a]}` has a
dead end at `a`. -/
theorem cyclicTwo_weakPrefix_language_has_deadEnd :
    Finite Unit ∧
      cyclicTwoRelators.Finite ∧
      HasEvenRelators cyclicTwoRelators ∧
      (∀ w ∈ cyclicTwoLanguage, (presentedGenerators cyclicTwoRelators).IsGeodesic w) ∧
      Set.InjOn (presentedGenerators cyclicTwoRelators).wordProd cyclicTwoLanguage ∧
      (∀ g : PresentedGroup cyclicTwoRelators,
        ∃ w ∈ cyclicTwoLanguage, (presentedGenerators cyclicTwoRelators).wordProd w = g) ∧
      (∀ w ∈ cyclicTwoLanguage, ∃ u ∈ cyclicTwoLanguage, w <+: u) ∧
      IsDeadEndElement (presentedGenerators cyclicTwoRelators) (PresentedGroup.of ()) := by
  have hpar := hasEvenRelators_iff_hasEvenRelatorParity.mp hasEvenRelators_cyclicTwoRelators
  have ha_ne_one : (PresentedGroup.of () : PresentedGroup cyclicTwoRelators) ≠ 1 := fun h1 ↦ by
    have hm := congrArg (parityHom hpar) h1
    rw [parityHom_of, (parityHom hpar).map_one, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff] at hm
    exact one_ne_zero hm
  have hlen_a := wordLength_of_eq_one_of_ne_one ha_ne_one
  have hsq :
      (PresentedGroup.of () : PresentedGroup cyclicTwoRelators) * PresentedGroup.of () = 1 := by
    simpa [sq, PresentedGroup.of] using
      PresentedGroup.one_of_mem (rels := cyclicTwoRelators) (x := FreeGroup.of () ^ 2) rfl
  have hinv_a :
      (PresentedGroup.of () : PresentedGroup cyclicTwoRelators)⁻¹ = PresentedGroup.of () :=
    inv_eq_of_mul_eq_one_right hsq
  refine ⟨inferInstance, Set.finite_singleton _, hasEvenRelators_cyclicTwoRelators, ?_, ?_, ?_,
    fun w hw ↦ ⟨w, hw, List.prefix_refl w⟩, ?_⟩
  · rintro w (rfl | rfl)
    · exact isGeodesic_nil _
    · exact hlen_a
  · rintro w₁ (rfl | rfl) w₂ (rfl | rfl) h
    · rfl
    · exact (ha_ne_one (by simpa using h.symm)).elim
    · exact (ha_ne_one (by simpa using h)).elim
    · rfl
  · intro g
    have hgen : ∀ x : PresentedGroup cyclicTwoRelators, x = 1 ∨ x = PresentedGroup.of () := fun x ↦
      PresentedGroup.induction_on (C := fun y ↦ y = 1 ∨ y = PresentedGroup.of ()) x fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => exact Or.inl rfl
        | of u => cases u; exact Or.inr rfl
        | inv_of u _ =>
          cases u
          change (PresentedGroup.of ())⁻¹ = 1 ∨ (PresentedGroup.of ())⁻¹ = PresentedGroup.of ()
          exact Or.inr hinv_a
        | mul x y ihx ihy =>
          rw [map_mul]
          rcases ihx with hx | hx <;> rcases ihy with hy | hy <;> simp [hx, hy, hsq]
    rcases hgen g with rfl | rfl
    · exact ⟨[], Or.inl rfl, by simp⟩
    · exact ⟨[((), true)], Or.inr rfl, by simp⟩
  · rintro ⟨⟩ (_ | _) <;> rw [hlen_a]
    · simp
    · change (presentedGenerators cyclicTwoRelators).wordLength
          (PresentedGroup.of () * PresentedGroup.of ()) ≤ 1
      rw [hsq]; simp

end Counterexamples

end Papers.arxiv_2204_07383
