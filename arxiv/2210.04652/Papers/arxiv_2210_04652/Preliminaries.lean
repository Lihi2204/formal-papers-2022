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

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.FinRange
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Preliminaries for the Static Black-Peg AB Game

This file formalizes the core definitions, single-peg analysis, structural codeword relations,
peg-multiplicity counting bounds, and symmetry operations for the Static Black-Peg AB Game under
standard Lean axioms.

In the Static Black-Peg AB Game with `p` pegs and `c` colors, both secrets and questions are
codewords assigning `p` pairwise distinct colors from `Fin c` to the `p` pegs `Fin p`, modeled as
embeddings `Fin p ↪ Fin c`. A strategy of `k` main questions (referred to as a `(k + 1)`-strategy,
counting the final secret-revealing guess) is feasible if the tuple of black-peg answers uniquely
determines every secret codeword.

## Main declarations

* `Papers.arxiv_2210_04652.Codeword`, `Papers.arxiv_2210_04652.Strategy`: codewords
  (`Fin p ↪ Fin c`) and sequences of main questions (`List (Codeword p c)`).
* `Papers.arxiv_2210_04652.codeword1`, `Papers.arxiv_2210_04652.codeword2`,
  `Papers.arxiv_2210_04652.codeword3`, `Papers.arxiv_2210_04652.shiftCodeword`,
  `Papers.arxiv_2210_04652.castLECodeword`: explicit codeword constructors and color shifts.
* `Papers.arxiv_2210_04652.blackPegs`, `Papers.arxiv_2210_04652.answerProfile`: black-peg
  overlap count between two codewords and answer profile of a strategy against a secret.
* `Papers.arxiv_2210_04652.IsFeasible`, `Papers.arxiv_2210_04652.IsKPlusOneStrategy`,
  `Papers.arxiv_2210_04652.IsOptimal`, `Papers.arxiv_2210_04652.optimalStrategyNum`:
  feasibility, `(k + 1)`-strategies, optimality, and minimum strategy number `s(p, c)`.
* `Papers.arxiv_2210_04652.strategyOnePeg`, `Papers.arxiv_2210_04652.isOptimal_strategyOnePeg`,
  `Papers.arxiv_2210_04652.optimalStrategyNum_one`: optimal `c`-strategy for `p = 1` and `c ≥ 1`.
* `Papers.arxiv_2210_04652.OverlapsInPeg`, `Papers.arxiv_2210_04652.AreNeighboring`,
  `Papers.arxiv_2210_04652.AreDoubleNeighboring`, `Papers.arxiv_2210_04652.AreDisjointInPegs`,
  `Papers.arxiv_2210_04652.AreDisjoint`: overlap and disjointness relations between codewords.
* `Papers.arxiv_2210_04652.pegColorCount`, `Papers.arxiv_2210_04652.missingColors`,
  `Papers.arxiv_2210_04652.onceColors`,
  `Papers.arxiv_2210_04652.length_ge_once_add_two_mul_ge_two`: peg-color multiplicity statistics
  and universal strategy length lower bound.
* `Papers.arxiv_2210_04652.PegSpec`, `Papers.arxiv_2210_04652.IsTypedQuestion`,
  `Papers.arxiv_2210_04652.IsExactQuestion`, `Papers.arxiv_2210_04652.typedQuestions`:
  peg-multiplicity specifications (`exact`, `star`, `atLeast`) and typed questions of a strategy.
* `Papers.arxiv_2210_04652.relabelColors`, `Papers.arxiv_2210_04652.relabelStrategy`,
  `Papers.arxiv_2210_04652.permutePegs`, `Papers.arxiv_2210_04652.permutePegsStrategy`:
  color-relabeling and peg-permutation symmetries preserving feasibility and multiplicity counts.

## Source correspondence

* Section 1, line 227 (`s(p, c)`): `optimalStrategyNum`.
* Section 2 (`\label{sec-prel}`, lines 308–337): `Codeword`, `Strategy`, `blackPegs`,
  `answerProfile`, `IsFeasible`, `IsKPlusOneStrategy`, `IsOptimal`, `IsOptimal.nodup`.
* Section 2, Remark 1 (lines 338–346): `strategyOnePeg`, `isFeasible_of_nodup_length_onePeg`,
  `length_ge_of_isFeasible_onePeg`, `isOptimal_of_nodup_length_onePeg`,
  `isOptimal_strategyOnePeg`, `optimalStrategyNum_one`.
* Section 2, Definition 1 (`\label{def1}`, `\label{def1a}`–`\label{def1d}`, lines 350–387):
  `OverlapsInPeg`, `AreNeighboring`, `AreDoubleNeighboring`, `AreDisjointInPegs`, `AreDisjoint`,
  `pegColorCount`, `PegSpec`, `PegSpec.Matches`, `IsTypedQuestion`, `IsExactQuestion`,
  `typedQuestions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04652

/-! ### Carriers and Codeword Constructors -/

/-- A codeword (question or secret) in the Static Black-Peg AB Game with `p` pegs and `c` colors:
an injective assignment of colors in `Fin c` to pegs in `Fin p`. -/
abbrev Codeword (p c : ℕ) : Type := Fin p ↪ Fin c

/-- A strategy of main questions in the Static Black-Peg AB Game with `p` pegs and `c` colors. -/
abbrev Strategy (p c : ℕ) : Type := List (Codeword p c)

/-- Construct a `1`-peg codeword with color `a` on peg `0`. -/
@[expose] def codeword1 {c : ℕ} (a : Fin c) : Codeword 1 c :=
  ⟨fun _ ↦ a, by intro i j _; exact Subsingleton.elim i j⟩

@[simp] lemma codeword1_zero {c : ℕ} (a : Fin c) : codeword1 a 0 = a := rfl

lemma codeword1_apply {c : ℕ} (a : Fin c) (i : Fin 1) : codeword1 a i = a := rfl

/-- Two `1`-peg codewords are equal when they agree on peg `0`. -/
lemma codeword1_ext {c : ℕ} {q q' : Codeword 1 c} (h0 : q 0 = q' 0) : q = q' := by
  ext ⟨i, hi⟩
  match i with
  | 0 => exact congrArg Fin.val h0

@[simp] lemma codeword1_eq_iff {c : ℕ} {a a' : Fin c} : codeword1 a = codeword1 a' ↔ a = a' :=
  ⟨fun h ↦ by simpa using congrArg (fun q : Codeword 1 c ↦ q 0) h, fun h ↦ h ▸ rfl⟩

/-- Construct a `2`-peg codeword `(a | b)` from two distinct colors `a ≠ b`. -/
@[expose] def codeword2 {c : ℕ} (a b : Fin c) (hab : a ≠ b) : Codeword 2 c :=
  ⟨fun i ↦ if i.1 = 0 then a else b, by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact (hab hij).elim
    | 1, 0 => exact (hab hij.symm).elim
    | 1, 1 => rfl⟩

@[simp] lemma codeword2_zero {c : ℕ} (a b : Fin c) (hab : a ≠ b) : codeword2 a b hab 0 = a := rfl

@[simp] lemma codeword2_one {c : ℕ} (a b : Fin c) (hab : a ≠ b) : codeword2 a b hab 1 = b := rfl

/-- Two `2`-peg codewords are equal when they agree on pegs `0` and `1`. -/
lemma codeword2_ext {c : ℕ} {q q' : Codeword 2 c} (h0 : q 0 = q' 0) (h1 : q 1 = q' 1) :
    q = q' := by
  ext ⟨i, hi⟩
  match i with
  | 0 => exact congrArg Fin.val h0
  | 1 => exact congrArg Fin.val h1

@[simp] lemma codeword2_eq_iff {c : ℕ} {a b a' b' : Fin c} {hab : a ≠ b} {hab' : a' ≠ b'} :
    codeword2 a b hab = codeword2 a' b' hab' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun q : Codeword 2 c ↦ q 0) h
  · simpa using congrArg (fun q : Codeword 2 c ↦ q 1) h
  · rintro ⟨rfl, rfl⟩; rfl

/-- Construct a `3`-peg codeword `(a | b | d)` from three pairwise distinct colors. -/
@[expose] def codeword3 {c : ℕ} (a b d : Fin c) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Codeword 3 c :=
  ⟨fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else d, by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact (hab hij).elim
    | 0, 2 => exact (had hij).elim
    | 1, 0 => exact (hab hij.symm).elim
    | 1, 1 => rfl
    | 1, 2 => exact (hbd hij).elim
    | 2, 0 => exact (had hij.symm).elim
    | 2, 1 => exact (hbd hij.symm).elim
    | 2, 2 => rfl⟩

@[simp] lemma codeword3_zero {c : ℕ} (a b d : Fin c) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    codeword3 a b d hab had hbd 0 = a := rfl

@[simp] lemma codeword3_one {c : ℕ} (a b d : Fin c) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    codeword3 a b d hab had hbd 1 = b := rfl

@[simp] lemma codeword3_two {c : ℕ} (a b d : Fin c) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    codeword3 a b d hab had hbd 2 = d := rfl

/-- Two `3`-peg codewords are equal when they agree on pegs `0`, `1`, and `2`. -/
lemma codeword3_ext {c : ℕ} {q q' : Codeword 3 c} (h0 : q 0 = q' 0) (h1 : q 1 = q' 1)
    (h2 : q 2 = q' 2) : q = q' := by
  ext ⟨i, hi⟩
  match i with
  | 0 => exact congrArg Fin.val h0
  | 1 => exact congrArg Fin.val h1
  | 2 => exact congrArg Fin.val h2

@[simp] lemma codeword3_eq_iff {c : ℕ} {a b d a' b' d' : Fin c}
    {hab : a ≠ b} {had : a ≠ d} {hbd : b ≠ d}
    {hab' : a' ≠ b'} {had' : a' ≠ d'} {hbd' : b' ≠ d'} :
    codeword3 a b d hab had hbd = codeword3 a' b' d' hab' had' hbd' ↔
      a = a' ∧ b = b' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun q : Codeword 3 c ↦ q 0) h
  · simpa using congrArg (fun q : Codeword 3 c ↦ q 1) h
  · simpa using congrArg (fun q : Codeword 3 c ↦ q 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Shift every color index of `q : Codeword p c` upward by `sh` into `Fin c'` when
`c + sh ≤ c'`. -/
@[expose] def shiftCodeword {p c : ℕ} (sh c' : ℕ) (h : c + sh ≤ c') (q : Codeword p c) :
    Codeword p c' :=
  ⟨fun i ↦ ⟨(q i : ℕ) + sh, by have := (q i).isLt; omega⟩, by
    intro i j hij
    apply q.injective
    ext
    have hval := congrArg Fin.val hij
    dsimp only at hval
    omega⟩

@[simp] lemma shiftCodeword_apply {p c : ℕ} (sh c' : ℕ) (h : c + sh ≤ c') (q : Codeword p c)
    (i : Fin p) :
    shiftCodeword sh c' h q i = ⟨(q i : ℕ) + sh, by have := (q i).isLt; omega⟩ := rfl

lemma shiftCodeword_val {p c : ℕ} (sh c' : ℕ) (h : c + sh ≤ c') (q : Codeword p c) (i : Fin p) :
    (shiftCodeword sh c' h q i : ℕ) = (q i : ℕ) + sh := rfl

/-- Shifting colors by `sh` into `Fin c'` is injective on codewords. -/
lemma shiftCodeword_injective {p c : ℕ} (sh c' : ℕ) (h : c + sh ≤ c') :
    Function.Injective (shiftCodeword (p := p) sh c' h) := by
  intro q₁ q₂ heq
  ext i
  have hval := congrArg (fun q : Codeword p c' ↦ (q i : ℕ)) heq
  simp only [shiftCodeword_apply] at hval
  omega

@[simp] lemma shiftCodeword_eq_iff {p c : ℕ} {sh c' : ℕ} {h : c + sh ≤ c'}
    {q₁ q₂ : Codeword p c} :
    shiftCodeword sh c' h q₁ = shiftCodeword sh c' h q₂ ↔ q₁ = q₂ :=
  (shiftCodeword_injective sh c' h).eq_iff

/-- Embed a codeword `q : Codeword p c` into `Codeword p c'` along `h : c ≤ c'`. -/
@[expose] def castLECodeword {p c c' : ℕ} (h : c ≤ c') (q : Codeword p c) : Codeword p c' :=
  ⟨fun i ↦ Fin.castLE h (q i), by
    intro i j hij
    exact q.injective (by simpa using hij)⟩

@[simp] lemma castLECodeword_apply {p c c' : ℕ} (h : c ≤ c') (q : Codeword p c) (i : Fin p) :
    castLECodeword h q i = Fin.castLE h (q i) := rfl

lemma castLECodeword_val {p c c' : ℕ} (h : c ≤ c') (q : Codeword p c) (i : Fin p) :
    (castLECodeword h q i : ℕ) = (q i : ℕ) := rfl

/-- Embedding codewords along `c ≤ c'` is injective. -/
lemma castLECodeword_injective {p c c' : ℕ} (h : c ≤ c') :
    Function.Injective (castLECodeword (p := p) h) := by
  intro q₁ q₂ heq
  ext i
  simpa using congrArg (fun q : Codeword p c' ↦ (q i : ℕ)) heq

@[simp] lemma castLECodeword_eq_iff {p c c' : ℕ} {h : c ≤ c'} {q₁ q₂ : Codeword p c} :
    castLECodeword h q₁ = castLECodeword h q₂ ↔ q₁ = q₂ :=
  (castLECodeword_injective h).eq_iff

/-! ### Black-Peg Answers, Feasibility, and Optimality -/

/-- The number of black pegs answered for question `q` against secret `s`: the number of peg
positions `i : Fin p` where `q i = s i`. -/
@[expose] def blackPegs {p c : ℕ} (q s : Codeword p c) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ q i = s i).card

lemma blackPegs_def {p c : ℕ} (q s : Codeword p c) :
    blackPegs q s = (Finset.univ.filter fun i : Fin p ↦ q i = s i).card := rfl

@[simp] lemma blackPegs_self {p c : ℕ} (q : Codeword p c) : blackPegs q q = p := by
  simp [blackPegs]

/-- The black-peg answer is symmetric in the question and the secret. -/
lemma blackPegs_comm {p c : ℕ} (q s : Codeword p c) : blackPegs q s = blackPegs s q := by
  simp only [blackPegs]
  congr 1
  ext i
  simp [eq_comm]

/-- The number of black pegs between two `p`-peg codewords is at most `p`. -/
lemma blackPegs_le {p c : ℕ} (q s : Codeword p c) : blackPegs q s ≤ p :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Two `p`-peg codewords share `p` black pegs if and only if they are equal. -/
lemma blackPegs_eq_p_iff {p c : ℕ} (q s : Codeword p c) : blackPegs q s = p ↔ q = s := by
  have hcard :
      blackPegs q s = p ↔
        (Finset.univ.filter fun i : Fin p ↦ q i = s i).card = Fintype.card (Fin p) := by
    simp [blackPegs]
  rw [hcard, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp [DFunLike.ext_iff]

/-- Two codewords share `0` black pegs if and only if they differ on every peg. -/
lemma blackPegs_eq_zero_iff {p c : ℕ} (q s : Codeword p c) :
    blackPegs q s = 0 ↔ ∀ i : Fin p, q i ≠ s i := by
  simp [blackPegs, Finset.filter_eq_empty_iff]

/-- Explicit formula for `blackPegs` when `p = 1`. -/
lemma blackPegs_one {c : ℕ} (q s : Codeword 1 c) :
    blackPegs q s = if q 0 = s 0 then 1 else 0 := by
  rw [blackPegs, Finset.card_filter, Fin.sum_univ_one]

/-- Explicit formula for `blackPegs` when `p = 2`. -/
lemma blackPegs_two {c : ℕ} (q s : Codeword 2 c) :
    blackPegs q s = (if q 0 = s 0 then 1 else 0) + (if q 1 = s 1 then 1 else 0) := by
  rw [blackPegs, Finset.card_filter, Fin.sum_univ_two]

/-- Explicit formula for `blackPegs` when `p = 3`. -/
lemma blackPegs_three {c : ℕ} (q s : Codeword 3 c) :
    blackPegs q s =
      (if q 0 = s 0 then 1 else 0) + (if q 1 = s 1 then 1 else 0) +
        (if q 2 = s 2 then 1 else 0) := by
  rw [blackPegs, Finset.card_filter, Fin.sum_univ_three]

@[simp] lemma blackPegs_shiftCodeword {p c : ℕ} (sh c' : ℕ) (h : c + sh ≤ c')
    (q s : Codeword p c) :
    blackPegs (shiftCodeword sh c' h q) (shiftCodeword sh c' h s) = blackPegs q s := by
  simp only [blackPegs]
  congr 1
  ext i
  simp [Fin.ext_iff]

@[simp] lemma blackPegs_castLECodeword {p c c' : ℕ} (h : c ≤ c') (q s : Codeword p c) :
    blackPegs (castLECodeword h q) (castLECodeword h s) = blackPegs q s := by
  simp [blackPegs]

/-- The sequence of black-peg answers produced by asking all questions of `S` against secret `s`. -/
@[expose] def answerProfile {p c : ℕ} (S : Strategy p c) (s : Codeword p c) : List ℕ :=
  S.map fun q ↦ blackPegs q s

lemma answerProfile_def {p c : ℕ} (S : Strategy p c) (s : Codeword p c) :
    answerProfile S s = S.map fun q ↦ blackPegs q s := rfl

@[simp] lemma answerProfile_nil {p c : ℕ} (s : Codeword p c) :
    answerProfile ([] : Strategy p c) s = [] := rfl

@[simp] lemma answerProfile_cons {p c : ℕ} (q : Codeword p c) (S : Strategy p c)
    (s : Codeword p c) :
    answerProfile (q :: S) s = blackPegs q s :: answerProfile S s := rfl

@[simp] lemma answerProfile_append {p c : ℕ} (S₁ S₂ : Strategy p c) (s : Codeword p c) :
    answerProfile (S₁ ++ S₂) s = answerProfile S₁ s ++ answerProfile S₂ s :=
  List.map_append

@[simp] lemma length_answerProfile {p c : ℕ} (S : Strategy p c) (s : Codeword p c) :
    (answerProfile S s).length = S.length :=
  List.length_map _

/-- Two secrets yield the same answer profile on `S` iff they agree in black pegs on every `q ∈ S`.
-/
lemma answerProfile_eq_iff {p c : ℕ} {S : Strategy p c} {s₁ s₂ : Codeword p c} :
    answerProfile S s₁ = answerProfile S s₂ ↔ ∀ q ∈ S, blackPegs q s₁ = blackPegs q s₂ :=
  List.map_eq_map_iff

/-- A strategy `S` is feasible if every secret `s : Codeword p c` is uniquely determined by its
black-peg answer profile on `S`. -/
@[expose] def IsFeasible {p c : ℕ} (S : Strategy p c) : Prop :=
  Function.Injective (answerProfile S)

/-- Computable decidability of feasibility via injective functions `Fin p → Fin c`. -/
instance instDecidableIsFeasible {p c : ℕ} (S : Strategy p c) : Decidable (IsFeasible S) :=
  decidable_of_iff
    (∀ f₁ : Fin p → Fin c, ∀ hf₁ : Function.Injective f₁,
      ∀ f₂ : Fin p → Fin c, ∀ hf₂ : Function.Injective f₂,
        answerProfile S ⟨f₁, hf₁⟩ = answerProfile S ⟨f₂, hf₂⟩ → f₁ = f₂)
    ⟨fun h ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq ↦ DFunLike.coe_injective (h f₁ hf₁ f₂ hf₂ heq),
      fun h _ _ _ _ heq ↦ congrArg DFunLike.coe (h heq)⟩

lemma isFeasible_def {p c : ℕ} (S : Strategy p c) :
    IsFeasible S ↔ Function.Injective (answerProfile S) := Iff.rfl

lemma isFeasible_iff {p c : ℕ} {S : Strategy p c} :
    IsFeasible S ↔
      ∀ s₁ s₂ : Codeword p c, (∀ q ∈ S, blackPegs q s₁ = blackPegs q s₂) → s₁ = s₂ := by
  simp only [IsFeasible, Function.Injective, answerProfile_eq_iff]

/-- Under a feasible strategy `S`, two secrets with identical black-peg answers on `S` are equal. -/
lemma IsFeasible.eq_of_blackPegs_eq {p c : ℕ} {S : Strategy p c} (hS : IsFeasible S)
    {s₁ s₂ : Codeword p c} (heq : ∀ q ∈ S, blackPegs q s₁ = blackPegs q s₂) : s₁ = s₂ :=
  isFeasible_iff.mp hS s₁ s₂ heq

/-- Two distinct secrets receiving identical black-peg answers on `S` witness non-feasibility. -/
lemma not_isFeasible_of_ne_of_blackPegs_eq {p c : ℕ} {S : Strategy p c} {s₁ s₂ : Codeword p c}
    (hne : s₁ ≠ s₂) (heq : ∀ q ∈ S, blackPegs q s₁ = blackPegs q s₂) : ¬ IsFeasible S :=
  fun hS ↦ hne (hS.eq_of_blackPegs_eq heq)

/-- Feasibility is monotone under enlarging the set of questions. -/
lemma IsFeasible.mono {p c : ℕ} {S₁ S₂ : Strategy p c} (h : IsFeasible S₁)
    (hsub : ∀ q ∈ S₁, q ∈ S₂) : IsFeasible S₂ :=
  isFeasible_iff.mpr fun _ _ heq ↦ h.eq_of_blackPegs_eq fun q hq ↦ heq q (hsub q hq)

/-- Prepending a question to a feasible strategy preserves feasibility. -/
lemma IsFeasible.cons {p c : ℕ} {S : Strategy p c} (q : Codeword p c) (h : IsFeasible S) :
    IsFeasible (q :: S) :=
  h.mono fun _ hq ↦ List.mem_cons_of_mem q hq

/-- Removing duplicate questions from a feasible strategy preserves feasibility. -/
lemma IsFeasible.dedup {p c : ℕ} {S : Strategy p c} (h : IsFeasible S) : IsFeasible S.dedup :=
  h.mono fun _ hq ↦ List.mem_dedup.mpr hq

/-- `S` is a `(k + 1)`-strategy when it consists of `k` main questions (followed by `1` final
secret-revealing question). -/
@[expose] def IsKPlusOneStrategy {p c : ℕ} (k : ℕ) (S : Strategy p c) : Prop :=
  S.length = k

/-- Computable decidability of `IsKPlusOneStrategy`. -/
instance instDecidableIsKPlusOneStrategy {p c : ℕ} (k : ℕ) (S : Strategy p c) :
    Decidable (IsKPlusOneStrategy k S) :=
  inferInstanceAs (Decidable (S.length = k))

@[simp] lemma isKPlusOneStrategy_iff {p c : ℕ} {k : ℕ} {S : Strategy p c} :
    IsKPlusOneStrategy k S ↔ S.length = k := Iff.rfl

/-- A strategy `S` is optimal if it is feasible and no feasible strategy has fewer main questions.
-/
def IsOptimal {p c : ℕ} (S : Strategy p c) : Prop :=
  IsFeasible S ∧ ∀ S' : Strategy p c, IsFeasible S' → S.length ≤ S'.length

lemma isOptimal_def {p c : ℕ} (S : Strategy p c) :
    IsOptimal S ↔ IsFeasible S ∧ ∀ S' : Strategy p c, IsFeasible S' → S.length ≤ S'.length := by
  rfl

lemma isOptimal_iff {p c : ℕ} {S : Strategy p c} :
    IsOptimal S ↔ IsFeasible S ∧ ∀ S' : Strategy p c, IsFeasible S' → S.length ≤ S'.length := by
  rfl

lemma IsOptimal.isFeasible {p c : ℕ} {S : Strategy p c} (h : IsOptimal S) : IsFeasible S := by
  exact h.1

lemma IsOptimal.length_le {p c : ℕ} {S S' : Strategy p c} (h : IsOptimal S)
    (h' : IsFeasible S') : S.length ≤ S'.length := by
  exact h.2 S' h'

/-- Every optimal strategy has pairwise distinct questions. -/
lemma IsOptimal.nodup {p c : ℕ} {S : Strategy p c} (h : IsOptimal S) : S.Nodup := by
  have hsub : S.dedup.Sublist S := List.dedup_sublist S
  have hlen : S.dedup.length = S.length :=
    le_antisymm hsub.length_le (h.length_le h.isFeasible.dedup)
  rw [← hsub.eq_of_length hlen]
  exact List.nodup_dedup S

/-- The optimal strategy number `s(p, c)`: the minimum `k + 1` over all feasible `k`-question
strategies for `p` pegs and `c` colors. -/
noncomputable def optimalStrategyNum (p c : ℕ) : ℕ :=
  sInf ((fun S : Strategy p c ↦ S.length + 1) '' {S | IsFeasible S})

lemma optimalStrategyNum_def (p c : ℕ) :
    optimalStrategyNum p c =
      sInf ((fun S : Strategy p c ↦ S.length + 1) '' {S | IsFeasible S}) := by
  rfl

/-- For any `p` and `c`, listing all codewords yields a duplicate-free feasible strategy. -/
lemma exists_isFeasible (p c : ℕ) : ∃ S : Strategy p c, S.Nodup ∧ IsFeasible S := by
  refine ⟨(Finset.univ : Finset (Codeword p c)).toList, Finset.nodup_toList _, ?_⟩
  rw [isFeasible_iff]
  intro s₁ s₂ heq
  have hs₁ : s₁ ∈ (Finset.univ : Finset (Codeword p c)).toList := by simp
  have hbp := heq s₁ hs₁
  rw [blackPegs_self, eq_comm, blackPegs_eq_p_iff] at hbp
  exact hbp

/-- Every feasible strategy of length `k` bounds `optimalStrategyNum p c` above by `k + 1`. -/
lemma optimalStrategyNum_le_of_isFeasible {p c : ℕ} {S : Strategy p c} (h : IsFeasible S) :
    optimalStrategyNum p c ≤ S.length + 1 :=
  csInf_le (OrderBot.bddBelow _) ⟨S, h, rfl⟩

/-- If `S` is an optimal strategy, then `optimalStrategyNum p c = S.length + 1`. -/
lemma optimalStrategyNum_eq_of_isOptimal {p c : ℕ} {S : Strategy p c} (h : IsOptimal S) :
    optimalStrategyNum p c = S.length + 1 := by
  apply le_antisymm (optimalStrategyNum_le_of_isFeasible h.isFeasible)
  refine le_csInf ⟨S.length + 1, S, h.isFeasible, rfl⟩ ?_
  rintro _ ⟨S', hS', rfl⟩
  exact Nat.add_le_add_right (h.length_le hS') 1

/-! ### Single-Peg Case (`p = 1`) -/

/-- The canonical `(c - 1)`-question strategy `(0), (1), ..., (c - 2)` for `p = 1` peg and `c`
colors. -/
@[expose] def strategyOnePeg (c : ℕ) : Strategy 1 c :=
  (List.finRange (c - 1)).map fun i ↦ codeword1 ⟨i.1, by omega⟩

@[simp] lemma length_strategyOnePeg (c : ℕ) : (strategyOnePeg c).length = c - 1 := by
  simp [strategyOnePeg]

/-- All questions in `strategyOnePeg c` are distinct. -/
lemma nodup_strategyOnePeg (c : ℕ) : (strategyOnePeg c).Nodup := by
  apply (List.nodup_finRange (c - 1)).map
  intro i j hij
  ext
  simpa using congrArg (fun q : Codeword 1 c ↦ (q 0 : ℕ)) hij

/-- Any duplicate-free `1`-peg strategy with at least `c - 1` questions (`c ≥ 1`) is feasible. -/
theorem isFeasible_of_nodup_length_onePeg {c : ℕ} (hc : 1 ≤ c) {S : Strategy 1 c}
    (hnodup : S.Nodup) (hlen : c - 1 ≤ S.length) : IsFeasible S := by
  rw [isFeasible_iff]
  intro s₁ s₂ heq
  by_cases hs₁ : s₁ ∈ S
  · have h := heq s₁ hs₁
    rw [blackPegs_self, eq_comm, blackPegs_eq_p_iff] at h
    exact h
  · by_cases hs₂ : s₂ ∈ S
    · have h := heq s₂ hs₂
      rw [blackPegs_self, blackPegs_comm, blackPegs_eq_p_iff] at h
      exact h
    · by_contra hne
      have hnd : (s₁ :: s₂ :: S).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, hs₂, hnodup⟩
        simp [hne, hs₁]
      have hcard := hnd.length_le_card
      simp only [List.length_cons, Fintype.card_embedding_eq, Fintype.card_fin,
        Nat.descFactorial_one] at hcard
      have hc' : c ≤ S.length + 1 :=
        (Nat.sub_add_cancel hc).symm.trans_le (Nat.add_le_add_right hlen 1)
      omega

/-- Every feasible `1`-peg strategy for `c ≥ 1` colors has at least `c - 1` questions. -/
theorem length_ge_of_isFeasible_onePeg {c : ℕ} (hc : 1 ≤ c) {S : Strategy 1 c}
    (hS : IsFeasible S) : c - 1 ≤ S.length := by
  have hcompl : (Finset.univ \ S.toFinset).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s₁ hs₁ s₂ hs₂
    simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at hs₁ hs₂
    apply hS.eq_of_blackPegs_eq
    intro q hq
    have h1 : q 0 ≠ s₁ 0 := fun h ↦ hs₁ (codeword1_ext h ▸ hq)
    have h2 : q 0 ≠ s₂ 0 := fun h ↦ hs₂ (codeword1_ext h ▸ hq)
    simp [blackPegs_one, h1, h2]
  have huniv : (Finset.univ \ S.toFinset).card + S.toFinset.card = c := by
    simpa [Fintype.card_embedding_eq] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.toFinset)
  have htf : S.toFinset.card ≤ S.length := List.toFinset_card_le S
  have hadd : c - 1 + 1 ≤ S.length + 1 := (Nat.sub_add_cancel hc).trans_le (by omega)
  exact Nat.le_of_add_le_add_right hadd

/-- Any duplicate-free `1`-peg strategy of length `c - 1` (`c ≥ 1`) is optimal. -/
theorem isOptimal_of_nodup_length_onePeg {c : ℕ} (hc : 1 ≤ c) {S : Strategy 1 c}
    (hnodup : S.Nodup) (hlen : S.length = c - 1) : IsOptimal S :=
  ⟨isFeasible_of_nodup_length_onePeg hc hnodup hlen.ge,
    fun _ hS' ↦ hlen ▸ length_ge_of_isFeasible_onePeg hc hS'⟩

/-- The canonical strategy `strategyOnePeg c` is optimal for every `c ≥ 1`. -/
theorem isOptimal_strategyOnePeg {c : ℕ} (hc : 1 ≤ c) : IsOptimal (strategyOnePeg c) :=
  isOptimal_of_nodup_length_onePeg hc (nodup_strategyOnePeg c) (length_strategyOnePeg c)

/-- For `p = 1` peg and every `c ≥ 1`, the optimal strategy number is `s(1, c) = c`. -/
theorem optimalStrategyNum_one {c : ℕ} (hc : 1 ≤ c) : optimalStrategyNum 1 c = c := by
  rw [optimalStrategyNum_eq_of_isOptimal (isOptimal_strategyOnePeg hc), length_strategyOnePeg,
    Nat.sub_add_cancel hc]

/-! ### Neighboring, Disjointness, Peg Multiplicities, and Typed Questions -/

/-- Codewords `q` and `q'` overlap in peg `i` when `q i = q' i`. -/
@[expose] def OverlapsInPeg {p c : ℕ} (q q' : Codeword p c) (i : Fin p) : Prop :=
  q i = q' i

/-- Computable decidability of `OverlapsInPeg`. -/
instance instDecidableOverlapsInPeg {p c : ℕ} (q q' : Codeword p c) (i : Fin p) :
    Decidable (OverlapsInPeg q q' i) :=
  inferInstanceAs (Decidable (q i = q' i))

@[simp] lemma overlapsInPeg_iff {p c : ℕ} {q q' : Codeword p c} {i : Fin p} :
    OverlapsInPeg q q' i ↔ q i = q' i := Iff.rfl

lemma overlapsInPeg_comm {p c : ℕ} {q q' : Codeword p c} {i : Fin p} :
    OverlapsInPeg q q' i ↔ OverlapsInPeg q' q i := eq_comm

/-- Codewords `q` and `q'` are neighboring when they overlap in at least one peg. -/
@[expose] def AreNeighboring {p c : ℕ} (q q' : Codeword p c) : Prop :=
  ∃ i : Fin p, OverlapsInPeg q q' i

/-- Computable decidability of `AreNeighboring`. -/
instance instDecidableAreNeighboring {p c : ℕ} (q q' : Codeword p c) :
    Decidable (AreNeighboring q q') :=
  inferInstanceAs (Decidable (∃ i : Fin p, OverlapsInPeg q q' i))

lemma areNeighboring_iff {p c : ℕ} {q q' : Codeword p c} :
    AreNeighboring q q' ↔ ∃ i : Fin p, q i = q' i := Iff.rfl

lemma areNeighboring_comm {p c : ℕ} {q q' : Codeword p c} :
    AreNeighboring q q' ↔ AreNeighboring q' q := by
  simp only [areNeighboring_iff, eq_comm]

lemma areNeighboring_iff_blackPegs_pos {p c : ℕ} {q q' : Codeword p c} :
    AreNeighboring q q' ↔ 0 < blackPegs q q' := by
  simp [areNeighboring_iff, blackPegs, Finset.card_pos, Finset.Nonempty]

lemma not_areNeighboring_iff_blackPegs_eq_zero {p c : ℕ} {q q' : Codeword p c} :
    ¬ AreNeighboring q q' ↔ blackPegs q q' = 0 := by
  rw [areNeighboring_iff_blackPegs_pos, Nat.not_lt, Nat.le_zero]

/-- Codewords `q` and `q'` are double neighboring when they overlap in at least two distinct pegs.
-/
@[expose] def AreDoubleNeighboring {p c : ℕ} (q q' : Codeword p c) : Prop :=
  ∃ i j : Fin p, i ≠ j ∧ OverlapsInPeg q q' i ∧ OverlapsInPeg q q' j

/-- Computable decidability of `AreDoubleNeighboring`. -/
instance instDecidableAreDoubleNeighboring {p c : ℕ} (q q' : Codeword p c) :
    Decidable (AreDoubleNeighboring q q') :=
  inferInstanceAs (Decidable (∃ i j : Fin p, i ≠ j ∧ OverlapsInPeg q q' i ∧ OverlapsInPeg q q' j))

lemma areDoubleNeighboring_iff {p c : ℕ} {q q' : Codeword p c} :
    AreDoubleNeighboring q q' ↔ ∃ i j : Fin p, i ≠ j ∧ q i = q' i ∧ q j = q' j := Iff.rfl

lemma areDoubleNeighboring_comm {p c : ℕ} {q q' : Codeword p c} :
    AreDoubleNeighboring q q' ↔ AreDoubleNeighboring q' q := by
  simp only [areDoubleNeighboring_iff, eq_comm]

lemma areDoubleNeighboring_iff_two_le_blackPegs {p c : ℕ} {q q' : Codeword p c} :
    AreDoubleNeighboring q q' ↔ 2 ≤ blackPegs q q' := by
  rw [areDoubleNeighboring_iff, blackPegs, ← Nat.lt_iff_add_one_le, Finset.one_lt_card]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, by simp [hi], j, by simp [hj], hij⟩
  · rintro ⟨i, hi, j, hj, hij⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact ⟨i, j, hij, hi, hj⟩

/-- Codewords `q` and `q'` are disjoint in peg set `I` when `{q i | i ∈ I}` and `{q' j | j ∈ I}`
are disjoint sets of colors. -/
@[expose] def AreDisjointInPegs {p c : ℕ} (I : Finset (Fin p)) (q q' : Codeword p c) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, q i ≠ q' j

/-- Computable decidability of `AreDisjointInPegs`. -/
instance instDecidableAreDisjointInPegs {p c : ℕ} (I : Finset (Fin p)) (q q' : Codeword p c) :
    Decidable (AreDisjointInPegs I q q') :=
  inferInstanceAs (Decidable (∀ i ∈ I, ∀ j ∈ I, q i ≠ q' j))

lemma areDisjointInPegs_iff {p c : ℕ} {I : Finset (Fin p)} {q q' : Codeword p c} :
    AreDisjointInPegs I q q' ↔ ∀ i ∈ I, ∀ j ∈ I, q i ≠ q' j := Iff.rfl

lemma areDisjointInPegs_iff_disjoint_image {p c : ℕ} {I : Finset (Fin p)} {q q' : Codeword p c} :
    AreDisjointInPegs I q q' ↔ Disjoint (I.image q) (I.image q') := by
  rw [areDisjointInPegs_iff, Finset.disjoint_left]
  constructor
  · intro h col hcol hcol'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcol
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hcol'
    exact h i hi j hj hj'.symm
  · intro h i hi j hj hij
    exact h (Finset.mem_image_of_mem q hi) (hij ▸ Finset.mem_image_of_mem q' hj)

lemma areDisjointInPegs_comm {p c : ℕ} {I : Finset (Fin p)} {q q' : Codeword p c} :
    AreDisjointInPegs I q q' ↔ AreDisjointInPegs I q' q := by
  rw [areDisjointInPegs_iff_disjoint_image, areDisjointInPegs_iff_disjoint_image, disjoint_comm]

/-- Codewords `q` and `q'` are disjoint when they share no color across any pair of pegs. -/
@[expose] def AreDisjoint {p c : ℕ} (q q' : Codeword p c) : Prop :=
  ∀ i j : Fin p, q i ≠ q' j

/-- Computable decidability of `AreDisjoint`. -/
instance instDecidableAreDisjoint {p c : ℕ} (q q' : Codeword p c) : Decidable (AreDisjoint q q') :=
  inferInstanceAs (Decidable (∀ i j : Fin p, q i ≠ q' j))

lemma areDisjoint_iff {p c : ℕ} {q q' : Codeword p c} :
    AreDisjoint q q' ↔ ∀ i j : Fin p, q i ≠ q' j := Iff.rfl

lemma areDisjoint_eq_univ {p c : ℕ} {q q' : Codeword p c} :
    AreDisjoint q q' ↔ AreDisjointInPegs Finset.univ q q' := by
  simp [areDisjoint_iff, areDisjointInPegs_iff]

lemma areDisjoint_comm {p c : ℕ} {q q' : Codeword p c} :
    AreDisjoint q q' ↔ AreDisjoint q' q := by
  rw [areDisjoint_eq_univ, areDisjoint_eq_univ, areDisjointInPegs_comm]

lemma AreDisjoint.not_areNeighboring {p c : ℕ} {q q' : Codeword p c} (h : AreDisjoint q q') :
    ¬ AreNeighboring q q' := by
  rintro ⟨i, hi⟩
  exact h i i hi

lemma AreDisjoint.blackPegs_eq_zero {p c : ℕ} {q q' : Codeword p c} (h : AreDisjoint q q') :
    blackPegs q q' = 0 :=
  not_areNeighboring_iff_blackPegs_eq_zero.mp h.not_areNeighboring

/-- The number of questions in `S` having color `col` on peg `i`. -/
@[expose] def pegColorCount {p c : ℕ} (S : Strategy p c) (i : Fin p) (col : Fin c) : ℕ :=
  S.countP fun q ↦ decide (q i = col)

lemma pegColorCount_def {p c : ℕ} (S : Strategy p c) (i : Fin p) (col : Fin c) :
    pegColorCount S i col = S.countP fun q ↦ decide (q i = col) := rfl

@[simp] lemma pegColorCount_nil {p c : ℕ} (i : Fin p) (col : Fin c) :
    pegColorCount ([] : Strategy p c) i col = 0 := rfl

@[simp] lemma pegColorCount_cons {p c : ℕ} (q : Codeword p c) (S : Strategy p c) (i : Fin p)
    (col : Fin c) :
    pegColorCount (q :: S) i col = pegColorCount S i col + if q i = col then 1 else 0 := by
  simp [pegColorCount, List.countP_cons]

@[simp] lemma pegColorCount_append {p c : ℕ} (S₁ S₂ : Strategy p c) (i : Fin p) (col : Fin c) :
    pegColorCount (S₁ ++ S₂) i col = pegColorCount S₁ i col + pegColorCount S₂ i col :=
  List.countP_append

lemma pegColorCount_eq_zero_iff {p c : ℕ} {S : Strategy p c} {i : Fin p} {col : Fin c} :
    pegColorCount S i col = 0 ↔ ∀ q ∈ S, q i ≠ col := by
  simp [pegColorCount, List.countP_eq_zero]

lemma pegColorCount_pos_iff {p c : ℕ} {S : Strategy p c} {i : Fin p} {col : Fin c} :
    0 < pegColorCount S i col ↔ ∃ q ∈ S, q i = col := by
  simp [pegColorCount, List.countP_pos_iff]

lemma pegColorCount_pos_of_mem {p c : ℕ} {S : Strategy p c} {q : Codeword p c} (hq : q ∈ S)
    (i : Fin p) : 0 < pegColorCount S i (q i) :=
  pegColorCount_pos_iff.mpr ⟨q, hq, rfl⟩

/-- If color `q₁ i` occurs only once on peg `i` in `S`, any `q₂ ∈ S` with `q₂ i = q₁ i` equals
`q₁`. -/
lemma eq_of_pegColorCount_eq_one {p c : ℕ} {S : Strategy p c} {q₁ q₂ : Codeword p c} {i : Fin p}
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (h1 : pegColorCount S i (q₁ i) = 1) (heq : q₂ i = q₁ i) :
    q₁ = q₂ := by
  rw [pegColorCount, List.countP_eq_length_filter, List.length_eq_one_iff] at h1
  obtain ⟨x, hx⟩ := h1
  have hm₁ : q₁ ∈ S.filter (fun q ↦ decide (q i = q₁ i)) := List.mem_filter.mpr ⟨hq₁, by simp⟩
  have hm₂ : q₂ ∈ S.filter (fun q ↦ decide (q i = q₁ i)) :=
    List.mem_filter.mpr ⟨hq₂, by simp [heq]⟩
  rw [hx, List.mem_singleton] at hm₁ hm₂
  exact hm₁.trans hm₂.symm

/-- If color `q₁ i` occurs only once on peg `i` in `S`, every `q₂ ∈ S` distinct from `q₁` differs
from `q₁` on peg `i`. -/
lemma ne_of_pegColorCount_eq_one {p c : ℕ} {S : Strategy p c} {q₁ q₂ : Codeword p c} {i : Fin p}
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hne : q₁ ≠ q₂) (h1 : pegColorCount S i (q₁ i) = 1) :
    q₂ i ≠ q₁ i :=
  fun heq ↦ hne (eq_of_pegColorCount_eq_one hq₁ hq₂ h1 heq)

/-- If `q ∈ S` has a peg `i` whose color occurs once on peg `i` in `S`, then `q` appears with
multiplicity `1` in `S`. -/
lemma count_eq_one_of_pegColorCount_eq_one {p c : ℕ} {S : Strategy p c} {q : Codeword p c}
    {i : Fin p} (hq : q ∈ S) (h1 : pegColorCount S i (q i) = 1) : S.count q = 1 := by
  induction S with
  | nil => cases hq
  | cons hd tl ih =>
    rw [pegColorCount_cons] at h1
    by_cases hqq : hd = q
    · subst hqq
      simp only [↓reduceIte] at h1
      have h0 : pegColorCount tl i (hd i) = 0 := by omega
      have hnotmem : hd ∉ tl := fun hmem ↦ pegColorCount_eq_zero_iff.mp h0 hd hmem rfl
      rw [List.count_cons_self, List.count_eq_zero.mpr hnotmem]
    · obtain hmem | hmem := List.mem_cons.mp hq
      · exact (hqq hmem.symm).elim
      · have hpos : 0 < pegColorCount tl i (q i) := pegColorCount_pos_of_mem hmem i
        have hne : hd i ≠ q i := by
          intro heq
          simp only [heq, ↓reduceIte] at h1
          omega
        simp only [hne, ↓reduceIte, add_zero] at h1
        rw [List.count_cons_of_ne hqq, ih hmem h1]

/-- Summing `pegColorCount S i col` over all colors `col : Fin c` equals `S.length`. -/
lemma sum_pegColorCount {p c : ℕ} (S : Strategy p c) (i : Fin p) :
    ∑ col : Fin c, pegColorCount S i col = S.length := by
  induction S with
  | nil => simp
  | cons q S ih =>
    simp only [pegColorCount_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.length_cons]

/-- The finset of colors in `Fin c` that do not occur on peg `i` in any question of `S`. -/
@[expose] def missingColors {p c : ℕ} (S : Strategy p c) (i : Fin p) : Finset (Fin c) :=
  Finset.univ.filter fun col ↦ pegColorCount S i col = 0

@[simp] lemma mem_missingColors_iff {p c : ℕ} {S : Strategy p c} {i : Fin p} {col : Fin c} :
    col ∈ missingColors S i ↔ pegColorCount S i col = 0 := by
  simp [missingColors]

/-- The finset of colors in `Fin c` that occur exactly once on peg `i` across `S`. -/
@[expose] def onceColors {p c : ℕ} (S : Strategy p c) (i : Fin p) : Finset (Fin c) :=
  Finset.univ.filter fun col ↦ pegColorCount S i col = 1

@[simp] lemma mem_onceColors_iff {p c : ℕ} {S : Strategy p c} {i : Fin p} {col : Fin c} :
    col ∈ onceColors S i ↔ pegColorCount S i col = 1 := by
  simp [onceColors]

lemma disjoint_missingColors_onceColors {p c : ℕ} (S : Strategy p c) (i : Fin p) :
    Disjoint (missingColors S i) (onceColors S i) := by
  rw [Finset.disjoint_left]
  intro col h0 h1
  rw [mem_missingColors_iff] at h0
  rw [mem_onceColors_iff] at h1
  omega

lemma missingColors_card_add_onceColors_card_le {p c : ℕ} (S : Strategy p c) (i : Fin p) :
    (missingColors S i).card + (onceColors S i).card ≤ c := by
  rw [← Finset.card_union_of_disjoint (disjoint_missingColors_onceColors S i)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin c)

/-- Universal peg-multiplicity length bound: on any peg `i`, every color outside `missingColors S i`
and `onceColors S i` occurs at least twice, so `|onceColors| + 2 * (c - |missing| - |once|) ≤ |S|`.
-/
theorem length_ge_once_add_two_mul_ge_two {p c : ℕ} (S : Strategy p c) (i : Fin p) :
    (onceColors S i).card + 2 * (c - (missingColors S i).card - (onceColors S i).card) ≤
      S.length := by
  set M := missingColors S i
  set O := onceColors S i
  let R := (Finset.univ : Finset (Fin c)) \ (M ∪ O)
  have hdisj : Disjoint M O := disjoint_missingColors_onceColors S i
  have hcardR : R.card = c - M.card - O.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, Nat.sub_sub]
  rw [← hcardR, ← sum_pegColorCount S i]
  have hpart : ∑ col : Fin c, pegColorCount S i col =
      ∑ col ∈ R, pegColorCount S i col + ∑ col ∈ M ∪ O, pegColorCount S i col :=
    (Finset.sum_sdiff (Finset.subset_univ (M ∪ O))).symm
  rw [hpart, Finset.sum_union hdisj]
  have hM : ∑ col ∈ M, pegColorCount S i col = 0 :=
    Finset.sum_eq_zero fun col hcol ↦ mem_missingColors_iff.mp hcol
  have hO : ∑ col ∈ O, pegColorCount S i col = O.card := by
    have : ∑ col ∈ O, pegColorCount S i col = ∑ _col ∈ O, 1 :=
      Finset.sum_congr rfl fun col hcol ↦ mem_onceColors_iff.mp hcol
    simpa using this
  have hR : 2 * R.card ≤ ∑ col ∈ R, pegColorCount S i col := by
    have : ∑ _col ∈ R, 2 ≤ ∑ col ∈ R, pegColorCount S i col := by
      apply Finset.sum_le_sum
      intro col hcol
      simp only [R, M, O, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        mem_missingColors_iff, mem_onceColors_iff, true_and, not_or] at hcol
      omega
    simpa [mul_comm] using this
  omega

/-- Single-peg multiplicity specification in a typed question: exact count `n`, wildcard `⋆`, or
lower bound `≥ n`. -/
inductive PegSpec : Type
  /-- The peg color occurs in the strategy on that peg position an exact number `n` of times. -/
  | exact (n : ℕ)
  /-- Unconstrained peg color multiplicity (`⋆`). -/
  | star
  /-- The peg color occurs in the strategy on that peg position at least `n` times (`≥ n`). -/
  | atLeast (n : ℕ)
  deriving DecidableEq, Repr

/-- Predicate expressing that peg multiplicity `cnt` satisfies `PegSpec`. -/
@[expose] def PegSpec.Matches : PegSpec → ℕ → Prop
  | .exact n, cnt => cnt = n
  | .star, _ => True
  | .atLeast n, cnt => n ≤ cnt

@[simp] lemma matches_exact (n cnt : ℕ) : (PegSpec.exact n).Matches cnt ↔ cnt = n := Iff.rfl

@[simp] lemma matches_star (cnt : ℕ) : PegSpec.star.Matches cnt := trivial

@[simp] lemma matches_atLeast (n cnt : ℕ) : (PegSpec.atLeast n).Matches cnt ↔ n ≤ cnt := Iff.rfl

/-- Computable decidability of `PegSpec.Matches`. -/
instance instDecidablePegSpecMatches (sp : PegSpec) (cnt : ℕ) : Decidable (sp.Matches cnt) :=
  match sp with
  | .exact n => inferInstanceAs (Decidable (cnt = n))
  | .star => isTrue trivial
  | .atLeast n => inferInstanceAs (Decidable (n ≤ cnt))

/-- Question `q` is a `spec`-question of strategy `S` when `q ∈ S` and for every peg `i`, the
multiplicity `pegColorCount S i (q i)` matches `spec i`. -/
@[expose] def IsTypedQuestion {p c : ℕ} (S : Strategy p c) (spec : Fin p → PegSpec)
    (q : Codeword p c) : Prop :=
  q ∈ S ∧ ∀ i : Fin p, (spec i).Matches (pegColorCount S i (q i))

lemma isTypedQuestion_iff {p c : ℕ} {S : Strategy p c} {spec : Fin p → PegSpec}
    {q : Codeword p c} :
    IsTypedQuestion S spec q ↔
      q ∈ S ∧ ∀ i : Fin p, (spec i).Matches (pegColorCount S i (q i)) := Iff.rfl

/-- Computable decidability of `IsTypedQuestion`. -/
instance instDecidableIsTypedQuestion {p c : ℕ} (S : Strategy p c) (spec : Fin p → PegSpec)
    (q : Codeword p c) : Decidable (IsTypedQuestion S spec q) :=
  inferInstanceAs (Decidable (q ∈ S ∧ ∀ i : Fin p, (spec i).Matches (pegColorCount S i (q i))))

/-- Question `q` is an exact `(a_0, ..., a_{p-1})`-question of strategy `S` when `q ∈ S` and each
peg color `q i` occurs exactly `a i` times on peg `i` in `S`. -/
@[expose] def IsExactQuestion {p c : ℕ} (S : Strategy p c) (a : Fin p → ℕ)
    (q : Codeword p c) : Prop :=
  IsTypedQuestion S (fun i ↦ .exact (a i)) q

lemma isExactQuestion_def {p c : ℕ} (S : Strategy p c) (a : Fin p → ℕ) (q : Codeword p c) :
    IsExactQuestion S a q ↔ IsTypedQuestion S (fun i ↦ .exact (a i)) q := Iff.rfl

lemma isExactQuestion_iff {p c : ℕ} {S : Strategy p c} {a : Fin p → ℕ} {q : Codeword p c} :
    IsExactQuestion S a q ↔ q ∈ S ∧ ∀ i : Fin p, pegColorCount S i (q i) = a i := by
  simp [IsExactQuestion, IsTypedQuestion]

/-- Computable decidability of `IsExactQuestion`. -/
instance instDecidableIsExactQuestion {p c : ℕ} (S : Strategy p c) (a : Fin p → ℕ)
    (q : Codeword p c) : Decidable (IsExactQuestion S a q) :=
  inferInstanceAs (Decidable (IsTypedQuestion S (fun i ↦ .exact (a i)) q))

/-- The finset of distinct questions in `S` matching peg specification `spec`. -/
@[expose] def typedQuestions {p c : ℕ} (S : Strategy p c) (spec : Fin p → PegSpec) :
    Finset (Codeword p c) :=
  S.toFinset.filter fun q ↦ ∀ i : Fin p, (spec i).Matches (pegColorCount S i (q i))

@[simp] lemma mem_typedQuestions_iff {p c : ℕ} {S : Strategy p c} {spec : Fin p → PegSpec}
    {q : Codeword p c} :
    q ∈ typedQuestions S spec ↔ IsTypedQuestion S spec q := by
  simp [typedQuestions, IsTypedQuestion]

lemma typedQuestions_subset_toFinset {p c : ℕ} (S : Strategy p c) (spec : Fin p → PegSpec) :
    typedQuestions S spec ⊆ S.toFinset :=
  Finset.filter_subset _ _

lemma card_typedQuestions_le_length {p c : ℕ} (S : Strategy p c) (spec : Fin p → PegSpec) :
    (typedQuestions S spec).card ≤ S.length :=
  (Finset.card_le_card (typedQuestions_subset_toFinset S spec)).trans (List.toFinset_card_le S)

/-! ### Color Relabeling and Peg Permutation Symmetries -/

/-- Relabel the colors of codeword `q` by a permutation `σ : Equiv.Perm (Fin c)`. -/
@[expose] def relabelColors {p c : ℕ} (σ : Equiv.Perm (Fin c)) (q : Codeword p c) :
    Codeword p c :=
  q.trans σ.toEmbedding

/-- Relabel the colors of every question in strategy `S` by `σ : Equiv.Perm (Fin c)`. -/
@[expose] def relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c) :
    Strategy p c :=
  S.map (relabelColors σ)

/-- Permute the peg positions of codeword `q` along `π : Equiv.Perm (Fin p)` (`i ↦ q (π i)`). -/
@[expose] def permutePegs {p c : ℕ} (π : Equiv.Perm (Fin p)) (q : Codeword p c) :
    Codeword p c :=
  π.toEmbedding.trans q

/-- Permute the peg positions of every question in strategy `S` along `π : Equiv.Perm (Fin p)`. -/
@[expose] def permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c) :
    Strategy p c :=
  S.map (permutePegs π)

@[simp] lemma relabelColors_apply {p c : ℕ} (σ : Equiv.Perm (Fin c)) (q : Codeword p c)
    (i : Fin p) : relabelColors σ q i = σ (q i) := rfl

@[simp] lemma permutePegs_apply {p c : ℕ} (π : Equiv.Perm (Fin p)) (q : Codeword p c)
    (i : Fin p) : permutePegs π q i = q (π i) := rfl

@[simp] lemma relabelColors_refl {p c : ℕ} (q : Codeword p c) :
    relabelColors (Equiv.refl (Fin c)) q = q := by
  ext i; rfl

lemma relabelColors_trans {p c : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin c)) (q : Codeword p c) :
    relabelColors σ₂ (relabelColors σ₁ q) = relabelColors (σ₁.trans σ₂) q := by
  ext i; rfl

@[simp] lemma relabelColors_symm_apply {p c : ℕ} (σ : Equiv.Perm (Fin c)) (q : Codeword p c) :
    relabelColors σ.symm (relabelColors σ q) = q := by
  ext i; simp

@[simp] lemma relabelColors_apply_symm {p c : ℕ} (σ : Equiv.Perm (Fin c)) (q : Codeword p c) :
    relabelColors σ (relabelColors σ.symm q) = q := by
  ext i; simp

@[simp] lemma permutePegs_refl {p c : ℕ} (q : Codeword p c) :
    permutePegs (Equiv.refl (Fin p)) q = q := by
  ext i; rfl

lemma permutePegs_trans {p c : ℕ} (π₁ π₂ : Equiv.Perm (Fin p)) (q : Codeword p c) :
    permutePegs π₂ (permutePegs π₁ q) = permutePegs (π₂.trans π₁) q := by
  ext i; rfl

@[simp] lemma permutePegs_symm_apply {p c : ℕ} (π : Equiv.Perm (Fin p)) (q : Codeword p c) :
    permutePegs π.symm (permutePegs π q) = q := by
  ext i; simp

@[simp] lemma permutePegs_apply_symm {p c : ℕ} (π : Equiv.Perm (Fin p)) (q : Codeword p c) :
    permutePegs π (permutePegs π.symm q) = q := by
  ext i; simp

/-- Color relabeling by `σ` is injective on codewords. -/
lemma relabelColors_injective {p c : ℕ} (σ : Equiv.Perm (Fin c)) :
    Function.Injective (relabelColors (p := p) σ) :=
  Function.LeftInverse.injective (relabelColors_symm_apply σ)

@[simp] lemma relabelColors_eq_iff {p c : ℕ} {σ : Equiv.Perm (Fin c)} {q₁ q₂ : Codeword p c} :
    relabelColors σ q₁ = relabelColors σ q₂ ↔ q₁ = q₂ :=
  (relabelColors_injective σ).eq_iff

/-- Peg permutation by `π` is injective on codewords. -/
lemma permutePegs_injective {p c : ℕ} (π : Equiv.Perm (Fin p)) :
    Function.Injective (permutePegs (c := c) π) :=
  Function.LeftInverse.injective (permutePegs_symm_apply π)

@[simp] lemma permutePegs_eq_iff {p c : ℕ} {π : Equiv.Perm (Fin p)} {q₁ q₂ : Codeword p c} :
    permutePegs π q₁ = permutePegs π q₂ ↔ q₁ = q₂ :=
  (permutePegs_injective π).eq_iff

lemma relabelStrategy_def {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c) :
    relabelStrategy σ S = S.map (relabelColors σ) := rfl

@[simp] lemma relabelStrategy_nil {p c : ℕ} (σ : Equiv.Perm (Fin c)) :
    relabelStrategy σ ([] : Strategy p c) = [] := rfl

@[simp] lemma relabelStrategy_cons {p c : ℕ} (σ : Equiv.Perm (Fin c)) (q : Codeword p c)
    (S : Strategy p c) :
    relabelStrategy σ (q :: S) = relabelColors σ q :: relabelStrategy σ S := rfl

@[simp] lemma relabelStrategy_append {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S₁ S₂ : Strategy p c) :
    relabelStrategy σ (S₁ ++ S₂) = relabelStrategy σ S₁ ++ relabelStrategy σ S₂ :=
  List.map_append

@[simp] lemma length_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c) :
    (relabelStrategy σ S).length = S.length :=
  List.length_map _

@[simp] lemma mem_relabelStrategy_iff {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c)
    (q : Codeword p c) :
    relabelColors σ q ∈ relabelStrategy σ S ↔ q ∈ S :=
  List.mem_map_of_injective (relabelColors_injective σ)

@[simp] lemma nodup_relabelStrategy_iff {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c) :
    (relabelStrategy σ S).Nodup ↔ S.Nodup :=
  List.nodup_map_iff (relabelColors_injective σ)

@[simp] lemma relabelStrategy_symm_apply {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c) :
    relabelStrategy σ.symm (relabelStrategy σ S) = S := by
  simp [relabelStrategy, Function.comp_def]

lemma permutePegsStrategy_def {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c) :
    permutePegsStrategy π S = S.map (permutePegs π) := rfl

@[simp] lemma permutePegsStrategy_nil {p c : ℕ} (π : Equiv.Perm (Fin p)) :
    permutePegsStrategy π ([] : Strategy p c) = [] := rfl

@[simp] lemma permutePegsStrategy_cons {p c : ℕ} (π : Equiv.Perm (Fin p)) (q : Codeword p c)
    (S : Strategy p c) :
    permutePegsStrategy π (q :: S) = permutePegs π q :: permutePegsStrategy π S := rfl

@[simp] lemma permutePegsStrategy_append {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S₁ S₂ : Strategy p c) :
    permutePegsStrategy π (S₁ ++ S₂) = permutePegsStrategy π S₁ ++ permutePegsStrategy π S₂ :=
  List.map_append

@[simp] lemma length_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c) :
    (permutePegsStrategy π S).length = S.length :=
  List.length_map _

@[simp] lemma mem_permutePegsStrategy_iff {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c)
    (q : Codeword p c) :
    permutePegs π q ∈ permutePegsStrategy π S ↔ q ∈ S :=
  List.mem_map_of_injective (permutePegs_injective π)

@[simp] lemma nodup_permutePegsStrategy_iff {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c) :
    (permutePegsStrategy π S).Nodup ↔ S.Nodup :=
  List.nodup_map_iff (permutePegs_injective π)

@[simp] lemma permutePegsStrategy_symm_apply {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) :
    permutePegsStrategy π.symm (permutePegsStrategy π S) = S := by
  simp [permutePegsStrategy, Function.comp_def]

@[simp] lemma blackPegs_relabelColors {p c : ℕ} (σ : Equiv.Perm (Fin c)) (q s : Codeword p c) :
    blackPegs (relabelColors σ q) (relabelColors σ s) = blackPegs q s := by
  simp only [blackPegs]
  congr 1
  ext i
  simp

@[simp] lemma blackPegs_permutePegs {p c : ℕ} (π : Equiv.Perm (Fin p)) (q s : Codeword p c) :
    blackPegs (permutePegs π q) (permutePegs π s) = blackPegs q s := by
  rw [blackPegs, blackPegs, ← Finset.card_map π.toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [permutePegs_apply]
  exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi,
    fun hj ↦ ⟨π.symm j, by simpa using hj, π.apply_symm_apply j⟩⟩

private lemma isFeasible_relabelStrategy_of_isFeasible {p c : ℕ} (σ : Equiv.Perm (Fin c))
    {S : Strategy p c} (hS : IsFeasible S) : IsFeasible (relabelStrategy σ S) := by
  rw [isFeasible_iff]
  intro s₁ s₂ heq
  have hsymm : relabelColors σ.symm s₁ = relabelColors σ.symm s₂ := by
    apply hS.eq_of_blackPegs_eq
    intro q hq
    have hq' := heq (relabelColors σ q) (List.mem_map_of_mem hq)
    have h1 : relabelColors σ (relabelColors σ.symm s₁) = s₁ := relabelColors_apply_symm σ s₁
    have h2 : relabelColors σ (relabelColors σ.symm s₂) = s₂ := relabelColors_apply_symm σ s₂
    rw [← h1, ← h2, blackPegs_relabelColors, blackPegs_relabelColors] at hq'
    exact hq'
  simpa using congrArg (relabelColors σ) hsymm

@[simp] lemma isFeasible_relabelStrategy_iff {p c : ℕ} (σ : Equiv.Perm (Fin c))
    (S : Strategy p c) :
    IsFeasible (relabelStrategy σ S) ↔ IsFeasible S :=
  ⟨fun h ↦ relabelStrategy_symm_apply σ S ▸ isFeasible_relabelStrategy_of_isFeasible σ.symm h,
    isFeasible_relabelStrategy_of_isFeasible σ⟩

private lemma isFeasible_permutePegsStrategy_of_isFeasible {p c : ℕ} (π : Equiv.Perm (Fin p))
    {S : Strategy p c} (hS : IsFeasible S) : IsFeasible (permutePegsStrategy π S) := by
  rw [isFeasible_iff]
  intro s₁ s₂ heq
  have hsymm : permutePegs π.symm s₁ = permutePegs π.symm s₂ := by
    apply hS.eq_of_blackPegs_eq
    intro q hq
    have hq' := heq (permutePegs π q) (List.mem_map_of_mem hq)
    have h1 : permutePegs π (permutePegs π.symm s₁) = s₁ := permutePegs_apply_symm π s₁
    have h2 : permutePegs π (permutePegs π.symm s₂) = s₂ := permutePegs_apply_symm π s₂
    rw [← h1, ← h2, blackPegs_permutePegs, blackPegs_permutePegs] at hq'
    exact hq'
  simpa using congrArg (permutePegs π) hsymm

@[simp] lemma isFeasible_permutePegsStrategy_iff {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) :
    IsFeasible (permutePegsStrategy π S) ↔ IsFeasible S :=
  ⟨fun h ↦ permutePegsStrategy_symm_apply π S ▸
      isFeasible_permutePegsStrategy_of_isFeasible π.symm h,
    isFeasible_permutePegsStrategy_of_isFeasible π⟩

@[simp] lemma isOptimal_relabelStrategy_iff {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c) :
    IsOptimal (relabelStrategy σ S) ↔ IsOptimal S := by
  simp only [IsOptimal, isFeasible_relabelStrategy_iff, length_relabelStrategy]

@[simp] lemma isOptimal_permutePegsStrategy_iff {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) :
    IsOptimal (permutePegsStrategy π S) ↔ IsOptimal S := by
  simp only [IsOptimal, isFeasible_permutePegsStrategy_iff, length_permutePegsStrategy]

@[simp] lemma pegColorCount_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c)
    (i : Fin p) (col : Fin c) :
    pegColorCount (relabelStrategy σ S) i col = pegColorCount S i (σ.symm col) := by
  simp only [pegColorCount, relabelStrategy, List.countP_map]
  congr 1
  ext q
  rw [Function.comp_apply, decide_eq_decide, relabelColors_apply]
  exact (σ.eq_symm_apply).symm

@[simp] lemma pegColorCount_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) (i : Fin p) (col : Fin c) :
    pegColorCount (permutePegsStrategy π S) i col = pegColorCount S (π i) col := by
  rw [pegColorCount, permutePegsStrategy, List.countP_map]
  rfl

lemma missingColors_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c)
    (i : Fin p) :
    missingColors (relabelStrategy σ S) i = (missingColors S i).map σ.toEmbedding := by
  ext col
  simp

@[simp] lemma card_missingColors_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c))
    (S : Strategy p c) (i : Fin p) :
    (missingColors (relabelStrategy σ S) i).card = (missingColors S i).card := by
  rw [missingColors_relabelStrategy, Finset.card_map]

@[simp] lemma missingColors_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) (i : Fin p) :
    missingColors (permutePegsStrategy π S) i = missingColors S (π i) := by
  ext col
  simp

lemma card_missingColors_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c)
    (i : Fin p) :
    (missingColors (permutePegsStrategy π S) i).card = (missingColors S (π i)).card := by
  simp

lemma onceColors_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c)
    (i : Fin p) :
    onceColors (relabelStrategy σ S) i = (onceColors S i).map σ.toEmbedding := by
  ext col
  simp

@[simp] lemma card_onceColors_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c)
    (i : Fin p) :
    (onceColors (relabelStrategy σ S) i).card = (onceColors S i).card := by
  rw [onceColors_relabelStrategy, Finset.card_map]

@[simp] lemma onceColors_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c)
    (i : Fin p) :
    onceColors (permutePegsStrategy π S) i = onceColors S (π i) := by
  ext col
  simp

lemma card_onceColors_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c)
    (i : Fin p) :
    (onceColors (permutePegsStrategy π S) i).card = (onceColors S (π i)).card := by
  simp

@[simp] lemma isTypedQuestion_relabelStrategy_iff {p c : ℕ} (σ : Equiv.Perm (Fin c))
    (S : Strategy p c) (spec : Fin p → PegSpec) (q : Codeword p c) :
    IsTypedQuestion (relabelStrategy σ S) spec (relabelColors σ q) ↔
      IsTypedQuestion S spec q := by
  simp [IsTypedQuestion]

@[simp] lemma isTypedQuestion_permutePegsStrategy_iff {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) (spec : Fin p → PegSpec) (q : Codeword p c) :
    IsTypedQuestion (permutePegsStrategy π S) spec (permutePegs π q) ↔
      IsTypedQuestion S (spec ∘ π.symm) q := by
  simp only [IsTypedQuestion, mem_permutePegsStrategy_iff, permutePegs_apply,
    pegColorCount_permutePegsStrategy, Function.comp_apply]
  refine and_congr_right' ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · simpa using h (π.symm j)
  · simpa using h (π i)

lemma typedQuestions_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c)) (S : Strategy p c)
    (spec : Fin p → PegSpec) :
    typedQuestions (relabelStrategy σ S) spec =
      (typedQuestions S spec).map ⟨relabelColors σ, relabelColors_injective σ⟩ := by
  ext q
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_typedQuestions_iff]
  constructor
  · intro h
    refine ⟨relabelColors σ.symm q, ?_, relabelColors_apply_symm σ q⟩
    rw [← isTypedQuestion_relabelStrategy_iff σ, relabelColors_apply_symm]
    exact h
  · rintro ⟨q₀, hq₀, rfl⟩
    exact (isTypedQuestion_relabelStrategy_iff σ S spec q₀).mpr hq₀

@[simp] lemma card_typedQuestions_relabelStrategy {p c : ℕ} (σ : Equiv.Perm (Fin c))
    (S : Strategy p c) (spec : Fin p → PegSpec) :
    (typedQuestions (relabelStrategy σ S) spec).card = (typedQuestions S spec).card := by
  rw [typedQuestions_relabelStrategy, Finset.card_map]

lemma typedQuestions_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p)) (S : Strategy p c)
    (spec : Fin p → PegSpec) :
    typedQuestions (permutePegsStrategy π S) spec =
      (typedQuestions S (spec ∘ π.symm)).map ⟨permutePegs π, permutePegs_injective π⟩ := by
  ext q
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_typedQuestions_iff]
  constructor
  · intro h
    refine ⟨permutePegs π.symm q, ?_, permutePegs_apply_symm π q⟩
    rw [← isTypedQuestion_permutePegsStrategy_iff π, permutePegs_apply_symm]
    exact h
  · rintro ⟨q₀, hq₀, rfl⟩
    exact (isTypedQuestion_permutePegsStrategy_iff π S spec q₀).mpr hq₀

@[simp] lemma card_typedQuestions_permutePegsStrategy {p c : ℕ} (π : Equiv.Perm (Fin p))
    (S : Strategy p c) (spec : Fin p → PegSpec) :
    (typedQuestions (permutePegsStrategy π S) spec).card =
      (typedQuestions S (spec ∘ π.symm)).card := by
  rw [typedQuestions_permutePegsStrategy, Finset.card_map]

end Papers.arxiv_2210_04652
