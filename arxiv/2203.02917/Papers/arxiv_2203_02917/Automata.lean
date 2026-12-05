module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Intertwining of
   Complementary Thue-Morse Factors", arXiv:2203.02917 (v1), https://arxiv.org/abs/2203.02917.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2203_02917.DyadicScaling
public import TauCeti.Computability.DFAO

/-!
# Automata for Complementary Thue-Morse Factor Intertwining

Formalization of the four pattern-recognizing deterministic finite automata and the combined
30-state minimal deterministic finite automaton with output from Section 3 of Jeffrey Shallit,
*Intertwining of Complementary Thue-Morse Factors* (`arXiv:2203.02917v1`), verified under standard
Lean axioms. Inputs `(i, n) ∈ ℕ × ℕ` are read MSB-first in parallel over `Bool × Bool` with
arbitrary leading `(false, false)` padding.

## Main declarations

- `Papers.«arxiv-2203.02917».decodeBits`, `Papers.«arxiv-2203.02917».decodePair`,
  `Papers.«arxiv-2203.02917».encodeBits`, `Papers.«arxiv-2203.02917».encodePair`,
  `Papers.«arxiv-2203.02917».decodePair_encodePair`: MSB-first binary decoding/encoding.
- `Papers.«arxiv-2203.02917».IntertwiningOutcome`,
  `Papers.«arxiv-2203.02917».hasIntertwiningOutcome`,
  `Papers.«arxiv-2203.02917».existsUnique_hasIntertwiningOutcome`: outcome carrier and classifier.
- `Papers.«arxiv-2203.02917».combinedIntertwiningDFAO`,
  `Papers.«arxiv-2203.02917».eval_combinedIntertwiningDFAO`,
  `Papers.«arxiv-2203.02917».hasIntertwiningOutcome_combinedIntertwiningDFAO`,
  `Papers.«arxiv-2203.02917».surjective_eval_combinedIntertwiningDFAO`,
  `Papers.«arxiv-2203.02917».minimal_combinedIntertwiningDFAO`: 30-state minimal DFAO.
- `Papers.«arxiv-2203.02917».abpatDFA`, `Papers.«arxiv-2203.02917».bapatDFA`,
  `Papers.«arxiv-2203.02917».abbapatDFA`, `Papers.«arxiv-2203.02917».baabpatDFA`,
  `Papers.«arxiv-2203.02917».mem_accepts_abpatDFA_iff`,
  `Papers.«arxiv-2203.02917».mem_accepts_bapatDFA_iff`,
  `Papers.«arxiv-2203.02917».mem_accepts_abbapatDFA_iff`,
  `Papers.«arxiv-2203.02917».mem_accepts_baabpatDFA_iff`: pattern DFAs and acceptance theorems.

## Source correspondence

- `int-arxiv.tex`, lines 361–395, Figures 1–4
  (`{abpat,bapat,abbapat,baabpat}.pdf`): `decodeBits`, `decodePair`,
  `encodeBits`, `encodePair`, `abpatDFA`, `bapatDFA`, `abbapatDFA`, `baabpatDFA`,
  `mem_accepts_abpatDFA_iff`, `mem_accepts_bapatDFA_iff`, `mem_accepts_abbapatDFA_iff`,
  `mem_accepts_baabpatDFA_iff`.
- `int-arxiv.tex`, lines 397–403 (30-state DFAO remark):
  `IntertwiningOutcome`, `hasIntertwiningOutcome`, `combinedIntertwiningDFAO`,
  `eval_combinedIntertwiningDFAO`, `hasIntertwiningOutcome_combinedIntertwiningDFAO`,
  `surjective_eval_combinedIntertwiningDFAO`, `minimal_combinedIntertwiningDFAO`.
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. Parallel MSB-First Base-`2` Encoding and Decoding -/

/-- Most-significant-bit-first binary decoding of a bit list into `ℕ`. -/
def decodeBits (bs : List Bool) : ℕ := bs.foldl (fun acc b ↦ 2 * acc + b.toNat) 0

theorem decodeBits_def (bs : List Bool) :
    decodeBits bs = bs.foldl (fun acc b ↦ 2 * acc + b.toNat) 0 := by rfl
@[simp] theorem decodeBits_nil : decodeBits [] = 0 := by rfl

private lemma foldl_decodeBits (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b ↦ 2 * a + b.toNat) acc = 2 ^ bs.length * acc + decodeBits bs := by
  induction bs generalizing acc with
  | nil => simp [decodeBits_def]
  | cons b bs ih =>
    rw [decodeBits_def, List.foldl_cons, List.foldl_cons, List.length_cons, Nat.pow_succ,
      ih (2 * acc + b.toNat), ih (2 * 0 + b.toNat), Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    simp

@[simp] theorem decodeBits_cons (b : Bool) (bs : List Bool) :
    decodeBits (b :: bs) = 2 ^ bs.length * b.toNat + decodeBits bs := by
  rw [decodeBits_def, List.foldl_cons, foldl_decodeBits]; simp
@[simp] theorem decodeBits_append_singleton (bs : List Bool) (b : Bool) :
    decodeBits (bs ++ [b]) = 2 * decodeBits bs + b.toNat := by simp [decodeBits_def]

/-- Leading `false` bits leave the MSB-decoded natural number unchanged. -/
theorem decodeBits_false_cons (bs : List Bool) : decodeBits (false :: bs) = decodeBits bs := by simp

/-- Parallel MSB-first binary decoding of a word over `Bool × Bool` into `(i, n) : ℕ × ℕ`. -/
def decodePair (w : List (Bool × Bool)) : ℕ × ℕ :=
  (decodeBits (w.map Prod.fst), decodeBits (w.map Prod.snd))

theorem decodePair_def (w : List (Bool × Bool)) :
    decodePair w = (decodeBits (w.map Prod.fst), decodeBits (w.map Prod.snd)) := by rfl
@[simp] theorem decodePair_nil : decodePair [] = (0, 0) := by rfl
@[simp] theorem decodePair_append_singleton (w : List (Bool × Bool)) (c : Bool × Bool) :
    decodePair (w ++ [c]) =
      (2 * (decodePair w).1 + c.1.toNat, 2 * (decodePair w).2 + c.2.toNat) := by
  simp [decodePair_def]

/-- Leading `(false, false)` letters leave the decoded pair `(i, n)` unchanged. -/
theorem decodePair_false_false_cons (w : List (Bool × Bool)) :
    decodePair ((false, false) :: w) = decodePair w := by simp [decodePair_def]

/-- Canonical MSB-first base-`2` bit expansion without leading zeros (`0 ↦ []`). -/
def encodeBits : ℕ → List Bool
  | 0 => []
  | k + 1 => encodeBits ((k + 1) / 2) ++ [decide ((k + 1) % 2 = 1)]

@[simp] theorem encodeBits_zero : encodeBits 0 = [] := by simp [encodeBits]

/-- Decoding the canonical MSB-first bit expansion of `k` recovers `k`. -/
@[simp] theorem decodeBits_encodeBits (k : ℕ) : decodeBits (encodeBits k) = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [encodeBits, decodeBits_append_singleton, ih ((m + 1) / 2) (by omega)]
      by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

private lemma decodeBits_replicate_false_append (m : ℕ) (bs : List Bool) :
    decodeBits (List.replicate m false ++ bs) = decodeBits bs := by
  induction m with | zero => simp | succ m ih => simp [List.replicate_succ, ih]

/-- Canonical parallel MSB-first base-`2` encoding of `(i, n)` with left `false`-padding. -/
def encodePair (i n : ℕ) : List (Bool × Bool) :=
  let bi := encodeBits i; let bn := encodeBits n
  List.zip (List.replicate (bn.length - bi.length) false ++ bi)
    (List.replicate (bi.length - bn.length) false ++ bn)

theorem encodePair_def (i n : ℕ) :
    encodePair i n = List.zip
      (List.replicate ((encodeBits n).length - (encodeBits i).length) false ++ encodeBits i)
      (List.replicate ((encodeBits i).length - (encodeBits n).length) false ++ encodeBits n) := by
  rfl

/-- Decoding `encodePair i n` recovers `(i, n)`. -/
@[simp] theorem decodePair_encodePair (i n : ℕ) : decodePair (encodePair i n) = (i, n) := by
  rw [encodePair_def, decodePair_def, List.map_fst_zip (by simp; omega),
    List.map_snd_zip (by simp; omega), decodeBits_replicate_false_append,
    decodeBits_replicate_false_append, decodeBits_encodeBits, decodeBits_encodeBits]

/-! ### 2. Intertwining Outcome Carrier and Mathematical Classifier -/

/-- Output alphabet for the combined intertwining DFAO: `.empty` (`n = 0`) plus the six nonempty
intertwining patterns. -/
inductive IntertwiningOutcome : Type
  | empty | thueMorseAB | thueMorseBA | repeatPat (p : RepeatPattern)
  deriving DecidableEq, Repr

/-- Finite enumeration of all seven intertwining outcomes. -/
instance instFintypeIntertwiningOutcome : Fintype IntertwiningOutcome where
  elems := {.empty, .thueMorseAB, .thueMorseBA,
    .repeatPat .AB, .repeatPat .BA, .repeatPat .ABBA, .repeatPat .BAAB}
  complete o := by cases o with | repeatPat p => cases p <;> simp | _ => simp

/-- The outcome alphabet has cardinality `7`. -/
theorem card_intertwiningOutcome : Fintype.card IntertwiningOutcome = 7 := by decide

/-- Relational specification matching `(i, n)` to its intertwining outcome. -/
def hasIntertwiningOutcome (i n : ℕ) : IntertwiningOutcome → Prop
  | .empty => n = 0
  | .thueMorseAB => 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = thueMorseAB
  | .thueMorseBA => 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = thueMorseBA
  | .repeatPat p => 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = p.toSeq

@[simp] theorem hasIntertwiningOutcome_empty (i n : ℕ) :
    hasIntertwiningOutcome i n .empty ↔ n = 0 := by rfl
@[simp] theorem hasIntertwiningOutcome_thueMorseAB (i n : ℕ) :
    hasIntertwiningOutcome i n .thueMorseAB ↔
      0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = thueMorseAB := by rfl
@[simp] theorem hasIntertwiningOutcome_thueMorseBA (i n : ℕ) :
    hasIntertwiningOutcome i n .thueMorseBA ↔
      0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = thueMorseBA := by rfl
@[simp] theorem hasIntertwiningOutcome_repeatPat (i n : ℕ) (p : RepeatPattern) :
    hasIntertwiningOutcome i n (.repeatPat p) ↔
      0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = p.toSeq := by rfl

private lemma infSlice_eq_singleton_iff (i n : ℕ) (b : Bool) :
    InfiniteWord.infSlice thueMorse i n = [b] ↔ n = 1 ∧ thueMorse i = b := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hb⟩ ↦ by subst hn; rw [infSlice_one, hb]⟩
  have hn : n = 1 := by simpa using congrArg List.length h
  subst hn; simpa [infSlice_one] using h

/-- Outcome `.thueMorseAB` occurs if and only if `n = 1` and `thueMorse i = false`. -/
theorem hasIntertwiningOutcome_thueMorseAB_iff (i n : ℕ) :
    hasIntertwiningOutcome i n .thueMorseAB ↔ n = 1 ∧ thueMorse i = false := by
  rw [hasIntertwiningOutcome_thueMorseAB]
  refine ⟨fun ⟨hn, hseq⟩ ↦ ?_, fun ⟨hn, hi⟩ ↦ by
    subst hn; exact ⟨by omega, by rw [infSlice_one, hi, intertwiningSeq_zero_singleton]⟩⟩
  have hx : InfiniteWord.infSlice thueMorse i n ∈ oneSidedWordFactors thueMorse := ⟨i, by simp⟩
  have hne : InfiniteWord.infSlice thueMorse i n ≠ [] :=
    List.length_pos_iff.1 (by simpa using hn)
  exact (infSlice_eq_singleton_iff i n false).1
    (((intertwiningSeq_classification hx hne).2.1).1 hseq)

/-- Outcome `.thueMorseBA` occurs if and only if `n = 1` and `thueMorse i = true`. -/
theorem hasIntertwiningOutcome_thueMorseBA_iff (i n : ℕ) :
    hasIntertwiningOutcome i n .thueMorseBA ↔ n = 1 ∧ thueMorse i = true := by
  rw [hasIntertwiningOutcome_thueMorseBA]
  refine ⟨fun ⟨hn, hseq⟩ ↦ ?_, fun ⟨hn, hi⟩ ↦ by
    subst hn; exact ⟨by omega, by rw [infSlice_one, hi, intertwiningSeq_one_singleton]⟩⟩
  have hx : InfiniteWord.infSlice thueMorse i n ∈ oneSidedWordFactors thueMorse := ⟨i, by simp⟩
  have hne : InfiniteWord.infSlice thueMorse i n ≠ [] :=
    List.length_pos_iff.1 (by simpa using hn)
  exact (infSlice_eq_singleton_iff i n true).1
    (((intertwiningSeq_classification hx hne).2.2).1 hseq)

private def outcomeToOptSeq : IntertwiningOutcome → Option (ℕ → IntertwiningLetter)
  | .empty => none | .thueMorseAB => some thueMorseAB
  | .thueMorseBA => some thueMorseBA | .repeatPat p => some p.toSeq

private lemma outcomeToOptSeq_eq {i n : ℕ} {o : IntertwiningOutcome}
    (ho : hasIntertwiningOutcome i n o) :
    outcomeToOptSeq o =
      if n = 0 then none else some (intertwiningSeq (InfiniteWord.infSlice thueMorse i n)) := by
  cases o with
  | empty => simp [outcomeToOptSeq, show n = 0 from ho]
  | thueMorseAB | thueMorseBA | repeatPat _ =>
    simp [outcomeToOptSeq, Nat.ne_of_gt ho.1, ho.2]

/-- At most one `IntertwiningOutcome` holds for any `(i, n)`. -/
theorem hasIntertwiningOutcome_unique {i n : ℕ} {o₁ o₂ : IntertwiningOutcome}
    (h₁ : hasIntertwiningOutcome i n o₁) (h₂ : hasIntertwiningOutcome i n o₂) : o₁ = o₂ := by
  have heq := (outcomeToOptSeq_eq h₁).trans (outcomeToOptSeq_eq h₂).symm
  cases o₁ <;> cases o₂ <;> simp only [outcomeToOptSeq, Option.some.injEq, reduceCtorEq] at heq
  all_goals first
    | rfl
    | exact False.elim (thueMorseAB_ne_thueMorseBA heq)
    | exact False.elim (thueMorseAB_ne_thueMorseBA heq.symm)
    | exact False.elim (thueMorseAB_ne_repeatPattern _ heq)
    | exact False.elim (thueMorseAB_ne_repeatPattern _ heq.symm)
    | exact False.elim (thueMorseBA_ne_repeatPattern _ heq)
    | exact False.elim (thueMorseBA_ne_repeatPattern _ heq.symm)
    | exact congrArg IntertwiningOutcome.repeatPat (RepeatPattern.toSeq_injective heq)

/-- Every pair `(i, n)` admits a unique `IntertwiningOutcome`. -/
theorem existsUnique_hasIntertwiningOutcome (i n : ℕ) :
    ∃! o : IntertwiningOutcome, hasIntertwiningOutcome i n o := by
  have mkU : ∀ o, hasIntertwiningOutcome i n o → ∃! o', hasIntertwiningOutcome i n o' :=
    fun o ho ↦ ⟨o, ho, fun _ ho' ↦ hasIntertwiningOutcome_unique ho' ho⟩
  by_cases hn : n = 0
  · exact mkU .empty (by simpa using hn)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hx : InfiniteWord.infSlice thueMorse i n ∈ oneSidedWordFactors thueMorse := ⟨i, by simp⟩
    have hne : InfiniteWord.infSlice thueMorse i n ≠ [] :=
      List.length_pos_iff.1 (by simpa using hpos)
    rcases (intertwiningSeq_classification hx hne).1 with h | h | h | h | h | h
    · exact mkU .thueMorseAB ⟨hpos, h⟩
    · exact mkU .thueMorseBA ⟨hpos, h⟩
    · exact mkU (.repeatPat .AB) ⟨hpos, by simpa using h⟩
    · exact mkU (.repeatPat .BA) ⟨hpos, by simpa using h⟩
    · exact mkU (.repeatPat .ABBA) ⟨hpos, by simpa using h⟩
    · exact mkU (.repeatPat .BAAB) ⟨hpos, by simpa using h⟩

/-! ### 3. The 30-State Minimal DFAO `combinedIntertwiningDFAO` -/

/-- The 30-state minimal DFAO computing the intertwining outcome of `t[i..i+n-1]` from parallel
MSB-first binary expansions of `(i, n)`. -/
def combinedIntertwiningDFAO : DFAO (Bool × Bool) (Fin 30) IntertwiningOutcome where
  start := 0
  step q :=
    let tr (a b d e : Fin 30) : Bool × Bool → Fin 30
      | (false, false) => a | (false, true) => b | (true, false) => d | (true, true) => e
    match q.val with
    | 0 => tr 0 1 2 3 | 1 => tr 4 4 4 4 | 2 => tr 5 6 0 7 | 3 => tr 8 9 10 11 | 4 => tr 4 4 4 4
    | 5 => tr 5 12 13 14 | 6 => tr 15 16 16 17 | 7 => tr 4 18 18 19 | 8 => tr 17 20 20 9
    | 9 => tr 9 4 4 4 | 10 => tr 19 21 21 11 | 11 => tr 11 4 4 4 | 12 => tr 15 15 15 15
    | 13 => tr 0 7 5 6 | 14 => tr 22 23 24 25 | 15 => tr 15 15 15 15 | 16 => tr 15 16 16 17
    | 17 => tr 17 26 26 26 | 18 => tr 4 18 18 19 | 19 => tr 19 27 27 27 | 20 => tr 26 20 20 9
    | 21 => tr 27 21 21 11 | 22 => tr 19 28 28 23 | 23 => tr 23 15 15 15 | 24 => tr 17 29 29 25
    | 25 => tr 25 15 15 15 | 26 => tr 26 26 26 26 | 27 => tr 27 27 27 27 | 28 => tr 27 28 28 23
    | _ => tr 26 29 29 25
  output q := match q.val with
    | 0 | 2 | 5 | 13 => .empty | 1 | 7 | 14 => .thueMorseAB | 3 | 6 | 12 => .thueMorseBA
    | 4 | 10 | 18 | 19 | 22 => .repeatPat .AB | 8 | 15 | 16 | 17 | 24 => .repeatPat .BA
    | 9 | 20 | 25 | 26 | 29 => .repeatPat .ABBA | _ => .repeatPat .BAAB

/-- Symbolic state descriptor for the 30 reachable classes of `combinedIntertwiningDFAO`. -/
inductive IntertwiningStateKey : Type
  | lenZero (b₀ b₁ : Bool) | lenOne (b₀ b₁ b₂ : Bool) | lenGeTwo (p₀ p₁ p₂ : RepeatPattern)
  deriving DecidableEq, Repr

/-- Semantic invariant asserting that `(i, n)` belongs to the state class `k`. -/
def IntertwiningStateKey.holds (k : IntertwiningStateKey) (i n : ℕ) : Prop := match k with
  | .lenZero b₀ b₁ => n = 0 ∧ InfiniteWord.infSlice thueMorse i 2 = [b₀, b₁]
  | .lenOne b₀ b₁ b₂ => n = 1 ∧ InfiniteWord.infSlice thueMorse i 3 = [b₀, b₁, b₂]
  | .lenGeTwo p₀ p₁ p₂ =>
    2 ≤ n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = p₀.toSeq ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse i (n + 1)) = p₁.toSeq ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse i (n + 2)) = p₂.toSeq

/-- Mathematical descriptor attached to each state `q : Fin 30` of `combinedIntertwiningDFAO`. -/
def combinedStateKey (q : Fin 30) : IntertwiningStateKey :=
  let z := IntertwiningStateKey.lenZero; let o := IntertwiningStateKey.lenOne
  let g := IntertwiningStateKey.lenGeTwo
  match q.val with
  | 0 => z false true | 1 => o false true true | 2 => z true true | 3 => o true true false
  | 4 => g .AB .AB .AB | 5 => z true false | 6 => o true false true | 7 => o false true false
  | 8 => g .BA .ABBA .AB | 9 => g .ABBA .AB .AB | 10 => g .AB .BAAB .AB | 11 => g .BAAB .AB .AB
  | 12 => o true false false | 13 => z false false | 14 => o false false true | 15 => g .BA .BA .BA
  | 16 => g .BA .BA .ABBA | 17 => g .BA .ABBA .ABBA | 18 => g .AB .AB .BAAB
  | 19 => g .AB .BAAB .BAAB | 20 => g .ABBA .ABBA .AB | 21 => g .BAAB .BAAB .AB
  | 22 => g .AB .BAAB .BA | 23 => g .BAAB .BA .BA | 24 => g .BA .ABBA .BA | 25 => g .ABBA .BA .BA
  | 26 => g .ABBA .ABBA .ABBA | 27 => g .BAAB .BAAB .BAAB | 28 => g .BAAB .BAAB .BA
  | _ => g .ABBA .ABBA .BA

private def patOfPair (_ b₁ : Bool) : RepeatPattern := if b₁ then .AB else .BA
private def patOfTriple (b₀ b₁ b₂ : Bool) : RepeatPattern := match b₀, b₁, b₂ with
  | false, false, true | true, false, false => .BA
  | false, true, false => .BAAB | true, false, true => .ABBA | _, _, _ => .AB

private def keyStep (k : IntertwiningStateKey) (c : Bool × Bool) : IntertwiningStateKey :=
  match k, c with
  | .lenZero b₀ _, (false, false) => .lenZero b₀ (!b₀)
  | .lenZero b₀ b₁, (false, true) => .lenOne b₀ (!b₀) b₁
  | .lenZero b₀ b₁, (true, false) => .lenZero (!b₀) b₁
  | .lenZero b₀ b₁, (true, true) => .lenOne (!b₀) b₁ (!b₁)
  | .lenOne b₀ b₁ _, (false, false) =>
    .lenGeTwo (patOfPair b₀ (!b₀)) (patOfTriple b₀ (!b₀) b₁) (patOfPair b₀ b₁)
  | .lenOne b₀ b₁ b₂, (false, true) =>
    .lenGeTwo (patOfTriple b₀ (!b₀) b₁) (patOfPair b₀ b₁) (patOfTriple b₀ b₁ b₂)
  | .lenOne b₀ b₁ b₂, (true, false) =>
    .lenGeTwo (patOfPair (!b₀) b₁) (patOfTriple (!b₀) b₁ (!b₁)) (patOfTriple b₀ b₁ b₂)
  | .lenOne b₀ b₁ b₂, (true, true) =>
    .lenGeTwo (patOfTriple (!b₀) b₁ (!b₁)) (patOfTriple b₀ b₁ b₂) (patOfTriple b₀ b₁ b₂)
  | .lenGeTwo p₀ p₁ _, (false, false) => .lenGeTwo p₀ p₁ p₁
  | .lenGeTwo _ p₁ p₂, (false, true) | .lenGeTwo _ p₁ p₂, (true, false) => .lenGeTwo p₁ p₁ p₂
  | .lenGeTwo _ p₁ p₂, (true, true) => .lenGeTwo p₁ p₂ p₂

private def keyOutput : IntertwiningStateKey → IntertwiningOutcome
  | .lenZero _ _ => .empty | .lenOne false _ _ => .thueMorseAB
  | .lenOne true _ _ => .thueMorseBA | .lenGeTwo p₀ _ _ => .repeatPat p₀

private lemma combinedStateKey_step (q : Fin 30) (c : Bool × Bool) :
    combinedStateKey (combinedIntertwiningDFAO.step q c) = keyStep (combinedStateKey q) c := by
  revert q c; decide
private lemma output_combinedIntertwiningDFAO_eq (q : Fin 30) :
    combinedIntertwiningDFAO.output q = keyOutput (combinedStateKey q) := by revert q; decide

private lemma seq_infSlice_two (j : ℕ) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse j 2) =
      (patOfPair (thueMorse j) (thueMorse (j + 1))).toSeq := by
  rw [infSlice_two_eq_pair]; cases thueMorse j <;> cases thueMorse (j + 1) <;>
    simp [patOfPair, intertwiningSeq_00, intertwiningSeq_01, intertwiningSeq_10, intertwiningSeq_11]

private lemma seq_infSlice_three (j : ℕ) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse j 3) =
      (patOfTriple (thueMorse j) (thueMorse (j + 1)) (thueMorse (j + 2))).toSeq := by
  have hnc : ¬ (thueMorse j = thueMorse (j + 1) ∧ thueMorse (j + 1) = thueMorse (j + 2)) := by
    rintro ⟨h01, h12⟩; rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at h01; cases thueMorse q <;> simp at h01
    · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
        show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
        thueMorse_two_mul, thueMorse_two_mul_add_one] at h12
      cases thueMorse (q + 1) <;> simp at h12
  rw [infSlice_three_eq_triple]
  cases h0 : thueMorse j <;> cases h1 : thueMorse (j + 1) <;> cases h2 : thueMorse (j + 2) <;>
    first
    | exact False.elim (hnc ⟨h0.trans h1.symm, h1.trans h2.symm⟩)
    | simp [patOfTriple, intertwiningSeq_001, intertwiningSeq_010, intertwiningSeq_011,
        intertwiningSeq_100, intertwiningSeq_101, intertwiningSeq_110]

private lemma holds_keyStep {k : IntertwiningStateKey} {i n : ℕ} (hk : k.holds i n)
    (c : Bool × Bool) : (keyStep k c).holds (2 * i + c.1.toNat) (2 * n + c.2.toNat) := by
  have d2 : thueMorse (2 * i + 2) = thueMorse (i + 1) := by
    simp [show 2 * i + 2 = 2 * (i + 1) by omega]
  have d3 : thueMorse (2 * i + 3) = !thueMorse (i + 1) := by
    simp [show 2 * i + 3 = 2 * (i + 1) + 1 by omega]
  have a1 : 2 * i + 1 + 1 = 2 * i + 2 := by omega
  have a2 : 2 * i + 1 + 2 = 2 * i + 3 := by omega
  cases k with
  | lenZero b₀ b₁ =>
    obtain ⟨rfl, hs⟩ := hk; rw [infSlice_two_eq_pair] at hs
    injection hs with t0 hs'; injection hs' with t1 _
    rcases c with ⟨_ | _, _ | _⟩ <;>
      simp [IntertwiningStateKey.holds, keyStep, infSlice_two_eq_pair, infSlice_three_eq_triple,
        a1, a2, d2, d3, t0, t1]
  | lenOne b₀ b₁ b₂ =>
    obtain ⟨rfl, hs⟩ := hk; rw [infSlice_three_eq_triple] at hs
    injection hs with t0 hs'; injection hs' with t1 hs''; injection hs'' with t2 _
    have ee := intertwiningSeq_infSlice_even_even i (n := 2) (by omega)
    have eo := intertwiningSeq_infSlice_even_odd i (n := 2) (by omega)
    have oe := intertwiningSeq_infSlice_odd_even i (n := 2) (by omega)
    have oo := intertwiningSeq_infSlice_odd_odd i (n := 2) (by omega)
    rcases c with ⟨_ | _, _ | _⟩ <;>
      simp [IntertwiningStateKey.holds, keyStep, ee, eo, oe, oo, seq_infSlice_two,
        seq_infSlice_three, a1, a2, d2, d3, t0, t1, t2]
  | lenGeTwo p₀ p₁ p₂ =>
    obtain ⟨hn, hp0, hp1, hp2⟩ := hk; have hn1 : 2 ≤ n + 1 := by omega
    have e0 : 2 * n + 0 + 2 = 2 * (n + 1) := by omega
    have e1 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    have e2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
    have ee := @intertwiningSeq_infSlice_even_even i
    have eo := @intertwiningSeq_infSlice_even_odd i
    have oe := @intertwiningSeq_infSlice_odd_even i
    have oo := @intertwiningSeq_infSlice_odd_odd i
    rcases c with ⟨_ | _, _ | _⟩
    · exact ⟨by omega, (ee hn).trans hp0, (eo hn).trans hp1, by simpa [e0, hp1] using ee hn1⟩
    · exact ⟨by omega, (eo hn).trans hp1, by simpa [e1, hp1] using ee hn1,
        by simpa [e2, hp2] using eo hn1⟩
    · exact ⟨by omega, (oe hn).trans hp1, (oo hn).trans hp1, by simpa [e0, hp2] using oe hn1⟩
    · exact ⟨by omega, (oo hn).trans hp1, by simpa [e1, hp2] using oe hn1,
        by simpa [e2, hp2] using oo hn1⟩

/-- Inductive state-invariant theorem for `combinedIntertwiningDFAO`. -/
theorem eval_combinedIntertwiningDFAO (w : List (Bool × Bool)) :
    (combinedStateKey (combinedIntertwiningDFAO.eval w)).holds
      (decodePair w).1 (decodePair w).2 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [DFAO.eval_nil]
    exact ⟨rfl, by rw [decodePair_nil, infSlice_two_eq_pair, thueMorse_zero, thueMorse_one]⟩
  | append_singleton xs c ih =>
    rw [DFAO.eval_append_singleton, combinedStateKey_step, decodePair_append_singleton]
    exact holds_keyStep ih c

/-- Universal correctness of `combinedIntertwiningDFAO` over all words `w : List (Bool × Bool)`
(including arbitrary leading `(false, false)` padding). -/
theorem hasIntertwiningOutcome_combinedIntertwiningDFAO (w : List (Bool × Bool)) :
    hasIntertwiningOutcome (decodePair w).1 (decodePair w).2
      (combinedIntertwiningDFAO.output (combinedIntertwiningDFAO.eval w)) := by
  have hinv := eval_combinedIntertwiningDFAO w; rw [output_combinedIntertwiningDFAO_eq]
  cases h : combinedStateKey (combinedIntertwiningDFAO.eval w) with
  | lenZero _ _ => rw [h] at hinv; exact hinv.1
  | lenOne b₀ _ _ =>
    rw [h] at hinv; obtain ⟨hn1, hs⟩ := hinv
    rw [infSlice_three_eq_triple] at hs; injection hs with t0 _
    cases b₀
    · exact (hasIntertwiningOutcome_thueMorseAB_iff _ _).2 ⟨hn1, t0⟩
    · exact (hasIntertwiningOutcome_thueMorseBA_iff _ _).2 ⟨hn1, t0⟩
  | lenGeTwo _ _ _ => rw [h] at hinv; obtain ⟨hn2, hp0, _, _⟩ := hinv; exact ⟨by omega, hp0⟩

/-- Correctness of `combinedIntertwiningDFAO` on `encodePair i n`. -/
theorem hasIntertwiningOutcome_combinedIntertwiningDFAO_encodePair (i n : ℕ) :
    hasIntertwiningOutcome i n
      (combinedIntertwiningDFAO.output (combinedIntertwiningDFAO.eval (encodePair i n))) := by
  simpa using hasIntertwiningOutcome_combinedIntertwiningDFAO (encodePair i n)

/-- Canonical shortest witness words reaching each state of `combinedIntertwiningDFAO`. -/
def combinedWitnessWord (q : Fin 30) : List (Bool × Bool) :=
  let o0 := (false, false); let o1 := (false, true); let i0 := (true, false); let i1 := (true, true)
  match q.val with
  | 0 => [] | 1 => [o1] | 2 => [i0] | 3 => [i1] | 4 => [o1, o0] | 5 => [i0, o0] | 6 => [i0, o1]
  | 7 => [i0, i1] | 8 => [i1, o0] | 9 => [i1, o1] | 10 => [i1, i0] | 11 => [i1, i1]
  | 12 => [i0, o0, o1] | 13 => [i0, o0, i0] | 14 => [i0, o0, i1] | 15 => [i0, o1, o0]
  | 16 => [i0, o1, o1] | 17 => [i0, o1, i1] | 18 => [i0, i1, o1] | 19 => [i0, i1, i1]
  | 20 => [i1, o0, o1] | 21 => [i1, i0, o1] | 22 => [i0, o0, i1, o0] | 23 => [i0, o0, i1, o1]
  | 24 => [i0, o0, i1, i0] | 25 => [i0, o0, i1, i1] | 26 => [i0, o1, i1, o1]
  | 27 => [i0, i1, i1, o1] | 28 => [i0, o0, i1, o0, o1] | _ => [i0, o0, i1, i0, o1]

private lemma dfao_eval_eq_foldl {α σ Δ : Type*} (M : DFAO α σ Δ) (w : List α) :
    M.eval w = w.foldl M.step M.start := by
  induction w using List.reverseRecOn with
  | nil => rw [DFAO.eval_nil, List.foldl_nil]
  | append_singleton xs c ih => rw [DFAO.eval_append_singleton, List.foldl_append, ih]; rfl

/-- Each `combinedWitnessWord q` drives `combinedIntertwiningDFAO` from start state `0` to `q`. -/
theorem eval_combinedWitnessWord (q : Fin 30) :
    combinedIntertwiningDFAO.eval (combinedWitnessWord q) = q := by
  rw [dfao_eval_eq_foldl]; revert q; decide

/-- Every state of `combinedIntertwiningDFAO` is reachable from its initial state. -/
theorem surjective_eval_combinedIntertwiningDFAO :
    Function.Surjective combinedIntertwiningDFAO.eval :=
  fun q ↦ ⟨combinedWitnessWord q, eval_combinedWitnessWord q⟩

private def stateSig (q : Fin 30) :
    IntertwiningOutcome × IntertwiningOutcome × IntertwiningOutcome :=
  let M := combinedIntertwiningDFAO
  (M.output q, M.output (M.step (M.step q (true, true)) (false, true)),
    M.output (M.step q (false, true)))

private lemma idxOf_stateSig (q : Fin 30) :
    ((List.finRange 30).map stateSig).idxOf (stateSig q) = q.val := by revert q; decide

/-- Minimality of `combinedIntertwiningDFAO`: every finite-state `DFAO` over `Bool × Bool`
computing the same output function on all input words has at least `30` states. -/
theorem minimal_combinedIntertwiningDFAO {σ : Type*} [Fintype σ]
    (M : DFAO (Bool × Bool) σ IntertwiningOutcome)
    (hM : ∀ w,
      M.output (M.eval w) = combinedIntertwiningDFAO.output (combinedIntertwiningDFAO.eval w)) :
    30 ≤ Fintype.card σ := by
  have hinj : Function.Injective (fun q : Fin 30 ↦ M.eval (combinedWitnessWord q)) := by
    intro q₁ q₂ hq; dsimp only at hq
    have hsuf : ∀ u : List (Bool × Bool),
        combinedIntertwiningDFAO.output (combinedIntertwiningDFAO.evalFrom q₁ u) =
          combinedIntertwiningDFAO.output (combinedIntertwiningDFAO.evalFrom q₂ u) := fun u ↦ by
      have e : M.eval (combinedWitnessWord q₁ ++ u) = M.eval (combinedWitnessWord q₂ ++ u) := by
        rw [DFAO.eval_append, DFAO.eval_append, hq]
      simpa [DFAO.eval_append, eval_combinedWitnessWord] using
        (hM (combinedWitnessWord q₁ ++ u)).symm.trans
          ((congrArg M.output e).trans (hM (combinedWitnessWord q₂ ++ u)))
    have s0 := hsuf []; have s1 := hsuf [(false, true)]
    have s2 := hsuf [(true, true), (false, true)]
    simp only [DFAO.evalFrom_nil, DFAO.evalFrom_cons] at s0 s1 s2
    have hsig : stateSig q₁ = stateSig q₂ := Prod.ext s0 (Prod.ext s2 s1)
    exact Fin.ext ((idxOf_stateSig q₁).symm.trans (by rw [hsig, idxOf_stateSig]))
  simpa using Fintype.card_le_of_injective _ hinj

/-! ### 4. The Four Pattern DFAs and Quotient Acceptance Equivalence -/

/-- DFA (14 active states plus sink `none`) recognizing MSB-encoded `(i, n)` with `(AB)^ω`. -/
def abpatDFA : DFA (Bool × Bool) (Option (Fin 14)) where
  start := some 0
  accept := {some 6, some 8, some 12, some 13}
  step st :=
    let s : Fin 14 → Option (Fin 14) := some; let z : Option (Fin 14) := none
    let tr (a b d e : Option (Fin 14)) : Bool × Bool → Option (Fin 14)
      | (false, false) => a | (false, true) => b | (true, false) => d | (true, true) => e
    match st with | none => tr z z z z | some q => match q.val with
      | 0 => tr (s 0) (s 2) (s 1) (s 3) | 1 => tr (s 4) z (s 0) (s 5)
      | 2 => tr (s 6) (s 6) (s 6) (s 6) | 3 => tr (s 7) (s 9) (s 8) (s 9)
      | 4 => tr (s 4) z (s 10) (s 11)
      | 5 => tr (s 6) (s 12) (s 12) (s 13) | 6 => tr (s 6) (s 6) (s 6) (s 6)
      | 7 => tr z (s 7) (s 7) (s 9) | 8 => tr (s 13) (s 7) (s 7) (s 9)
      | 9 => tr (s 9) (s 6) (s 6) (s 6) | 10 => tr (s 0) (s 5) (s 4) z | 11 => tr (s 13) z z z
      | 12 => tr (s 6) (s 12) (s 12) (s 13) | _ => tr (s 13) z z z

/-- DFA (14 active states plus sink `none`) recognizing MSB-encoded `(i, n)` with `(BA)^ω`. -/
def bapatDFA : DFA (Bool × Bool) (Option (Fin 14)) where
  start := some 0
  accept := {some 5, some 9, some 10, some 12}
  step st :=
    let s : Fin 14 → Option (Fin 14) := some; let z : Option (Fin 14) := none
    let tr (a b d e : Option (Fin 14)) : Bool × Bool → Option (Fin 14)
      | (false, false) => a | (false, true) => b | (true, false) => d | (true, true) => e
    match st with | none => tr z z z z | some q => match q.val with
      | 0 => tr (s 0) z (s 1) (s 2) | 1 => tr (s 3) (s 4) (s 0) z | 2 => tr (s 5) z z z
      | 3 => tr (s 3) (s 7) (s 6) (s 8) | 4 => tr (s 9) (s 10) (s 10) (s 5) | 5 => tr (s 5) z z z
      | 6 => tr (s 0) z (s 3) (s 4) | 7 => tr (s 9) (s 9) (s 9) (s 9)
      | 8 => tr (s 11) (s 13) (s 12) (s 13) | 9 => tr (s 9) (s 9) (s 9) (s 9)
      | 10 => tr (s 9) (s 10) (s 10) (s 5) | 11 => tr z (s 11) (s 11) (s 13)
      | 12 => tr (s 5) (s 11) (s 11) (s 13) | _ => tr (s 13) (s 9) (s 9) (s 9)

/-- DFA (12 active states plus sink `none`) recognizing MSB-encoded `(i, n)` with `(ABBA)^ω`. -/
def abbapatDFA : DFA (Bool × Bool) (Option (Fin 12)) where
  start := some 0
  accept := {some 6, some 10, some 11}
  step st :=
    let s : Fin 12 → Option (Fin 12) := some; let z : Option (Fin 12) := none
    let tr (a b d e : Option (Fin 12)) : Bool × Bool → Option (Fin 12)
      | (false, false) => a | (false, true) => b | (true, false) => d | (true, true) => e
    match st with | none => tr z z z z | some q => match q.val with
      | 0 => tr (s 0) z (s 1) (s 2) | 1 => tr (s 3) (s 4) (s 0) z | 2 => tr (s 5) (s 6) z z
      | 3 => tr (s 3) z (s 7) (s 8) | 4 => tr z (s 4) (s 4) (s 9)
      | 5 => tr (s 9) (s 10) (s 10) (s 6) | 6 => tr (s 6) z z z | 7 => tr (s 0) z (s 3) (s 4)
      | 8 => tr z z (s 5) (s 6) | 9 => tr (s 9) (s 11) (s 11) (s 11)
      | 10 => tr (s 11) (s 10) (s 10) (s 6) | _ => tr (s 11) (s 11) (s 11) (s 11)

/-- DFA (12 active states plus sink `none`) recognizing MSB-encoded `(i, n)` with `(BAAB)^ω`. -/
def baabpatDFA : DFA (Bool × Bool) (Option (Fin 12)) where
  start := some 0
  accept := {some 6, some 10, some 11}
  step st :=
    let s : Fin 12 → Option (Fin 12) := some; let z : Option (Fin 12) := none
    let tr (a b d e : Option (Fin 12)) : Bool × Bool → Option (Fin 12)
      | (false, false) => a | (false, true) => b | (true, false) => d | (true, true) => e
    match st with | none => tr z z z z | some q => match q.val with
      | 0 => tr (s 0) z (s 1) (s 2) | 1 => tr (s 3) z (s 0) (s 4) | 2 => tr z z (s 5) (s 6)
      | 3 => tr (s 3) z (s 7) (s 8) | 4 => tr z (s 4) (s 4) (s 9)
      | 5 => tr (s 9) (s 10) (s 10) (s 6) | 6 => tr (s 6) z z z | 7 => tr (s 0) (s 4) (s 3) z
      | 8 => tr (s 5) (s 6) z z | 9 => tr (s 9) (s 11) (s 11) (s 11)
      | 10 => tr (s 11) (s 10) (s 10) (s 6) | _ => tr (s 11) (s 11) (s 11) (s 11)

/-- Quotient state homomorphism from `combinedIntertwiningDFAO` onto `abpatDFA`. -/
def abpatHom (q : Fin 30) : Option (Fin 14) := match q.val with
  | 0 => some 0 | 1 => some 2 | 2 => some 1 | 3 => some 3 | 4 => some 6 | 5 => some 4
  | 7 => some 5 | 8 | 20 | 21 => some 7 | 9 | 11 => some 9 | 10 => some 8 | 13 => some 10
  | 14 => some 11 | 18 => some 12 | 19 | 22 => some 13 | _ => none

/-- Quotient state homomorphism from `combinedIntertwiningDFAO` onto `bapatDFA`. -/
def bapatHom (q : Fin 30) : Option (Fin 14) := match q.val with
  | 0 => some 0 | 2 => some 1 | 3 => some 2 | 5 => some 3 | 6 => some 4 | 8 | 17 => some 5
  | 12 => some 7 | 13 => some 6 | 14 => some 8 | 15 => some 9 | 16 => some 10
  | 22 | 28 | 29 => some 11 | 23 | 25 => some 13 | 24 => some 12 | _ => none

/-- Quotient state homomorphism from `combinedIntertwiningDFAO` onto `abbapatDFA`. -/
def abbapatHom (q : Fin 30) : Option (Fin 12) := match q.val with
  | 0 => some 0 | 2 => some 1 | 3 => some 2 | 5 => some 3 | 6 | 16 => some 4
  | 8 | 24 => some 5 | 9 | 25 => some 6 | 13 => some 7 | 14 => some 8 | 17 => some 9
  | 20 | 29 => some 10 | 26 => some 11 | _ => none

/-- Quotient state homomorphism from `combinedIntertwiningDFAO` onto `baabpatDFA`. -/
def baabpatHom (q : Fin 30) : Option (Fin 12) := match q.val with
  | 0 => some 0 | 2 => some 1 | 3 => some 2 | 5 => some 3 | 7 | 18 => some 4
  | 10 | 22 => some 5 | 11 | 23 => some 6 | 13 => some 7 | 14 => some 8 | 19 => some 9
  | 21 | 28 => some 10 | 27 => some 11 | _ => none

private lemma dfa_eval_eq_of_hom {σ : Type*} (D : DFA (Bool × Bool) σ) (h : Fin 30 → σ)
    (hstart : D.start = h combinedIntertwiningDFAO.start)
    (hstep : ∀ q c, D.step (h q) c = h (combinedIntertwiningDFAO.step q c))
    (w : List (Bool × Bool)) : D.eval w = h (combinedIntertwiningDFAO.eval w) := by
  induction w using List.reverseRecOn with
  | nil => rw [DFA.eval_nil, DFAO.eval_nil, hstart]
  | append_singleton xs c ih =>
    rw [DFA.eval_append_singleton, DFAO.eval_append_singleton, ih, hstep]

/-- State evaluation of `abpatDFA` factors through `combinedIntertwiningDFAO` via `abpatHom`. -/
theorem eval_abpatDFA (w : List (Bool × Bool)) :
    abpatDFA.eval w = abpatHom (combinedIntertwiningDFAO.eval w) :=
  dfa_eval_eq_of_hom abpatDFA abpatHom rfl (by decide) w

/-- State evaluation of `bapatDFA` factors through `combinedIntertwiningDFAO` via `bapatHom`. -/
theorem eval_bapatDFA (w : List (Bool × Bool)) :
    bapatDFA.eval w = bapatHom (combinedIntertwiningDFAO.eval w) :=
  dfa_eval_eq_of_hom bapatDFA bapatHom rfl (by decide) w

/-- State evaluation of `abbapatDFA` factors through `combinedIntertwiningDFAO` via `abbapatHom`. -/
theorem eval_abbapatDFA (w : List (Bool × Bool)) :
    abbapatDFA.eval w = abbapatHom (combinedIntertwiningDFAO.eval w) :=
  dfa_eval_eq_of_hom abbapatDFA abbapatHom rfl (by decide) w

/-- State evaluation of `baabpatDFA` factors through `combinedIntertwiningDFAO` via `baabpatHom`. -/
theorem eval_baabpatDFA (w : List (Bool × Bool)) :
    baabpatDFA.eval w = baabpatHom (combinedIntertwiningDFAO.eval w) :=
  dfa_eval_eq_of_hom baabpatDFA baabpatHom rfl (by decide) w

private lemma dfa_accepts_iff_repeatPat {σ : Type*} (D : DFA (Bool × Bool) σ)
    (h : Fin 30 → σ) (p : RepeatPattern)
    (heval : ∀ w, D.eval w = h (combinedIntertwiningDFAO.eval w))
    (hacc : ∀ q, h q ∈ D.accept ↔ combinedIntertwiningDFAO.output q = .repeatPat p)
    (w : List (Bool × Bool)) :
    w ∈ D.accepts ↔ 0 < (decodePair w).2 ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse (decodePair w).1 (decodePair w).2) =
        p.toSeq := by
  rw [DFA.mem_accepts, heval, hacc]
  exact ⟨fun heq ↦ by simpa [heq] using hasIntertwiningOutcome_combinedIntertwiningDFAO w,
    fun hp ↦ hasIntertwiningOutcome_unique (hasIntertwiningOutcome_combinedIntertwiningDFAO w) hp⟩

/-- `abpatDFA` accepts `w` iff `decodePair w` has intertwining sequence `(AB)^ω`. -/
theorem mem_accepts_abpatDFA_iff_intertwiningSeq (w : List (Bool × Bool)) :
    w ∈ abpatDFA.accepts ↔ 0 < (decodePair w).2 ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse (decodePair w).1 (decodePair w).2) =
        patAB := by
  rw [← RepeatPattern.toSeq_AB]; exact dfa_accepts_iff_repeatPat abpatDFA abpatHom .AB eval_abpatDFA
    (fun q ↦ by simp only [abpatDFA, Set.mem_insert_iff, Set.mem_singleton_iff]; revert q; decide) w

/-- `abpatDFA` accepts `w` if and only if `abpat (decodePair w).1 (decodePair w).2` holds. -/
theorem mem_accepts_abpatDFA_iff (w : List (Bool × Bool)) :
    w ∈ abpatDFA.accepts ↔ abpat (decodePair w).1 (decodePair w).2 := by
  rw [mem_accepts_abpatDFA_iff_intertwiningSeq, abpat_iff_intertwiningSeq_eq_patAB]

/-- `abpatDFA` accepts `encodePair i n` if and only if `abpat i n` holds. -/
theorem encodePair_mem_accepts_abpatDFA_iff (i n : ℕ) :
    encodePair i n ∈ abpatDFA.accepts ↔ abpat i n := by
  simpa using mem_accepts_abpatDFA_iff (encodePair i n)

/-- `bapatDFA` accepts `w` iff `decodePair w` has intertwining sequence `(BA)^ω`. -/
theorem mem_accepts_bapatDFA_iff_intertwiningSeq (w : List (Bool × Bool)) :
    w ∈ bapatDFA.accepts ↔ 0 < (decodePair w).2 ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse (decodePair w).1 (decodePair w).2) =
        patBA := by
  rw [← RepeatPattern.toSeq_BA]; exact dfa_accepts_iff_repeatPat bapatDFA bapatHom .BA eval_bapatDFA
    (fun q ↦ by simp only [bapatDFA, Set.mem_insert_iff, Set.mem_singleton_iff]; revert q; decide) w

/-- `bapatDFA` accepts `w` if and only if `bapat (decodePair w).1 (decodePair w).2` holds. -/
theorem mem_accepts_bapatDFA_iff (w : List (Bool × Bool)) :
    w ∈ bapatDFA.accepts ↔ bapat (decodePair w).1 (decodePair w).2 := by
  rw [mem_accepts_bapatDFA_iff_intertwiningSeq, bapat_iff_intertwiningSeq_eq_patBA]

/-- `bapatDFA` accepts `encodePair i n` if and only if `bapat i n` holds. -/
theorem encodePair_mem_accepts_bapatDFA_iff (i n : ℕ) :
    encodePair i n ∈ bapatDFA.accepts ↔ bapat i n := by
  simpa using mem_accepts_bapatDFA_iff (encodePair i n)

/-- `abbapatDFA` accepts `w` iff `decodePair w` has intertwining sequence `(ABBA)^ω`. -/
theorem mem_accepts_abbapatDFA_iff_intertwiningSeq (w : List (Bool × Bool)) :
    w ∈ abbapatDFA.accepts ↔ 0 < (decodePair w).2 ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse (decodePair w).1 (decodePair w).2) =
        patABBA := by
  rw [← RepeatPattern.toSeq_ABBA]
  exact dfa_accepts_iff_repeatPat abbapatDFA abbapatHom .ABBA eval_abbapatDFA (fun q ↦ by
    simp only [abbapatDFA, Set.mem_insert_iff, Set.mem_singleton_iff]; revert q; decide) w

/-- `abbapatDFA` accepts `w` if and only if `abbapat (decodePair w).1 (decodePair w).2` holds. -/
theorem mem_accepts_abbapatDFA_iff (w : List (Bool × Bool)) :
    w ∈ abbapatDFA.accepts ↔ abbapat (decodePair w).1 (decodePair w).2 := by
  rw [mem_accepts_abbapatDFA_iff_intertwiningSeq, abbapat_iff_intertwiningSeq_eq_patABBA]

/-- `abbapatDFA` accepts `encodePair i n` if and only if `abbapat i n` holds. -/
theorem encodePair_mem_accepts_abbapatDFA_iff (i n : ℕ) :
    encodePair i n ∈ abbapatDFA.accepts ↔ abbapat i n := by
  simpa using mem_accepts_abbapatDFA_iff (encodePair i n)

/-- `baabpatDFA` accepts `w` iff `decodePair w` has intertwining sequence `(BAAB)^ω`. -/
theorem mem_accepts_baabpatDFA_iff_intertwiningSeq (w : List (Bool × Bool)) :
    w ∈ baabpatDFA.accepts ↔ 0 < (decodePair w).2 ∧
      intertwiningSeq (InfiniteWord.infSlice thueMorse (decodePair w).1 (decodePair w).2) =
        patBAAB := by
  rw [← RepeatPattern.toSeq_BAAB]
  exact dfa_accepts_iff_repeatPat baabpatDFA baabpatHom .BAAB eval_baabpatDFA (fun q ↦ by
    simp only [baabpatDFA, Set.mem_insert_iff, Set.mem_singleton_iff]; revert q; decide) w

/-- `baabpatDFA` accepts `w` if and only if `baabpat (decodePair w).1 (decodePair w).2` holds. -/
theorem mem_accepts_baabpatDFA_iff (w : List (Bool × Bool)) :
    w ∈ baabpatDFA.accepts ↔ baabpat (decodePair w).1 (decodePair w).2 := by
  rw [mem_accepts_baabpatDFA_iff_intertwiningSeq, baabpat_iff_intertwiningSeq_eq_patBAAB]

/-- `baabpatDFA` accepts `encodePair i n` if and only if `baabpat i n` holds. -/
theorem encodePair_mem_accepts_baabpatDFA_iff (i n : ℕ) :
    encodePair i n ∈ baabpatDFA.accepts ↔ baabpat i n := by
  simpa using mem_accepts_baabpatDFA_iff (encodePair i n)

end Papers.arxiv_2203_02917
