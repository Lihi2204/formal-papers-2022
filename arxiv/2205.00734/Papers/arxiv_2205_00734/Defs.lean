module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Pushdown Compression of Normal Sequences

This module formalizes the foundational definitions from Section 2 of Olivier Carton and
Sylvain Perifel, *Deterministic pushdown automata can compress some normal sequences*
(`arXiv:2205.00734`, `main.tex` lines 145–283):

* Finite-word occurrences, prefix extraction, and normal sequences (`IsNormal`).
* Pushdown transducers (`PushdownTransducer`), determinism (`IsDeterministic`), configurations
  (`Config`), run steps (`RunStep`), finite runs (`FiniteRun`), infinite runs (`InfiniteRun`),
  one-to-one realization (`IsOneToOne`), compression ratio (`InfiniteRun.compressionRatio`),
  and compressibility (`Compresses`).
* The specific deterministic pushdown transducer `transducer k` ($\mathcal{T}_k$) on alphabet
  `Fin k` with output alphabet `OutSym k` ($A \uplus \{\triangle, \square\}$) and stack alphabet
  `StackSym k` ($A \uplus \{\bot\}$).
* The lexicographic concatenation `lexWord k n` ($w_n$), palindrome blocks `blockWord k n`
  ($w_n \widetilde{w}_n$), and target infinite sequence `targetSeq k hk`
  ($w_1 \widetilde{w}_1 w_2 \widetilde{w}_2 \cdots$).
* Maximal constant-symbol blocks (`IsBlock`, `IsUnitBlock`) and unit-block count
  (`unitBlockCount`).
-/

public section

namespace Papers.arxiv_2205_00734

/-! ## Words, Occurrences, and Normal Sequences -/

/-- The finite prefix `x[0..n-1]` of length `n` of an infinite sequence `x : ℕ → A`. -/
def prefixWord {A : Type*} (x : ℕ → A) (n : ℕ) : List A :=
  List.ofFn (fun i : Fin n ↦ x i)

@[simp]
theorem length_prefixWord {A : Type*} (x : ℕ → A) (n : ℕ) :
    (prefixWord x n).length = n := by
  simp [prefixWord]

@[simp]
theorem prefixWord_zero {A : Type*} (x : ℕ → A) :
    prefixWord x 0 = [] := by
  simp [prefixWord]

theorem getElem_prefixWord {A : Type*} (x : ℕ → A) (n i : ℕ) (hi : i < (prefixWord x n).length) :
    (prefixWord x n)[i] = x i := by
  simp [prefixWord]

theorem prefixWord_succ {A : Type*} (x : ℕ → A) (n : ℕ) :
    prefixWord x (n + 1) = prefixWord x n ++ [x n] := by
  apply List.ext_getElem
  · simp [prefixWord]
  · intro i h₁ h₂
    rw [getElem_prefixWord]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [prefixWord, hi]), getElem_prefixWord]
    · have hieq : i = n := by simp [prefixWord] at h₁; omega
      subst hieq
      rw [List.getElem_append_right (by simp [prefixWord])]
      simp [prefixWord]

theorem take_prefixWord {A : Type*} (x : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    (prefixWord x n).take m = prefixWord x m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hmn]
  · intro i h₁ h₂
    simp [prefixWord]

/-- The number `|v|_u` of (possibly overlapping) occurrences of `u` in `v`, counted by starting
indices `i ∈ {0, ..., v.length}` at which `u` is a prefix of `v.drop i`. -/
noncomputable def occurrences {A : Type*} (u v : List A) : ℕ :=
  Nat.card { i : Fin (v.length + 1) // u <+: v.drop i.val }

theorem occurrences_eq_card_filter {A : Type*} [DecidableEq A] (u v : List A) :
    occurrences u v =
      ((Finset.range (v.length + 1)).filter (fun i ↦ u <+: v.drop i)).card := by
  unfold occurrences
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun (i : Fin (v.length + 1)) _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnr, hpre⟩
    exact ⟨⟨n, Finset.mem_range.mp hnr⟩, by simp [hpre], rfl⟩

theorem occurrences_eq_card_range_length {A : Type*} [DecidableEq A] {u v : List A}
    (hu : u ≠ []) :
    occurrences u v = ((Finset.range v.length).filter (fun i ↦ u <+: v.drop i)).card := by
  rw [occurrences_eq_card_filter, Finset.range_add_one, Finset.filter_insert]
  simp [hu]

@[simp]
theorem occurrences_nil {A : Type*} (v : List A) :
    occurrences [] v = v.length + 1 := by
  classical
  rw [occurrences_eq_card_filter]
  simp

theorem occurrences_eq_zero_of_length_lt {A : Type*} {u v : List A} (h : v.length < u.length) :
    occurrences u v = 0 := by
  classical
  rw [occurrences_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hpre
  have hlen := hpre.length_le
  rw [List.length_drop] at hlen
  omega

theorem occurrences_le_length_add_one {A : Type*} (u v : List A) :
    occurrences u v ≤ v.length + 1 := by
  classical
  rw [occurrences_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem occurrences_le_length {A : Type*} {u v : List A} (hu : u ≠ []) :
    occurrences u v ≤ v.length := by
  classical
  rw [occurrences_eq_card_range_length hu]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem occurrences_reverse {A : Type*} (u v : List A) :
    occurrences u.reverse v.reverse = occurrences u v := by
  classical
  rcases eq_or_ne u [] with rfl | hu
  · simp
  have hur : u.reverse ≠ [] := by simp [hu]
  rw [occurrences_eq_card_range_length hur, occurrences_eq_card_range_length hu]
  refine Finset.card_bij
    (fun i _ ↦ v.length - i - u.length) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hpre⟩
    rw [Finset.mem_range, List.length_reverse] at hir
    have hlen : u.length ≤ v.length - i := by
      have := hpre.length_le
      simpa using this
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rcases hpre with ⟨t, ht⟩
    have htake : (v.reverse.drop i).take u.length = u.reverse := by
      have := congrArg (List.take u.length) ht
      simpa [List.take_left'] using this.symm
    have hrev_eq :
        (v.drop (v.length - i - u.length)).take u.length = u := by
      have h1 : ((v.drop (v.length - i - u.length)).take u.length).reverse =
          (v.reverse.drop i).take u.length := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj₁ hj₂
          have hj : j < u.length := by
            simp only [List.length_take, List.length_drop, List.length_reverse] at hj₂
            omega
          simp only [List.getElem_reverse, List.getElem_take, List.getElem_drop,
            List.length_take, List.length_drop]
          congr 1
          omega
      rw [htake] at h1
      simpa using congrArg List.reverse h1
    have happ := List.take_append_drop u.length (v.drop (v.length - i - u.length))
    rw [hrev_eq] at happ
    exact ⟨(v.drop (v.length - i - u.length)).drop u.length, happ⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rcases Finset.mem_filter.mp hi₁ with ⟨hr₁, hp₁⟩
    rcases Finset.mem_filter.mp hi₂ with ⟨hr₂, hp₂⟩
    rw [Finset.mem_range, List.length_reverse] at hr₁ hr₂
    have h₁ : u.length ≤ v.length - i₁ := by simpa using hp₁.length_le
    have h₂ : u.length ≤ v.length - i₂ := by simpa using hp₂.length_le
    omega
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjr, hpre⟩
    rw [Finset.mem_range] at hjr
    have hlen : u.length ≤ v.length - j := by simpa using hpre.length_le
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
    refine ⟨v.length - j - u.length, Finset.mem_filter.mpr ⟨?_, ?_⟩, by omega⟩
    · rw [Finset.mem_range, List.length_reverse]
      omega
    · rcases hpre with ⟨t, ht⟩
      have htake : (v.drop j).take u.length = u := by
        have := congrArg (List.take u.length) ht
        simpa [List.take_left'] using this.symm
      have hrev_eq :
          (v.reverse.drop (v.length - j - u.length)).take u.length = u.reverse := by
        apply List.ext_getElem
        · simp; omega
        · intro r hr₁ hr₂
          have hr : r < u.length := by simpa using hr₂
          simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse]
          have hget := congrArg (fun l ↦ l[u.length - 1 - r]?) htake
          simp only [List.getElem?_eq_getElem
            (show u.length - 1 - r < ((v.drop j).take u.length).length by simp; omega),
            List.getElem?_eq_getElem (show u.length - 1 - r < u.length by omega),
            Option.some.injEq, List.getElem_take, List.getElem_drop] at hget
          rw [← hget]
          congr 1
          omega
      have happ := List.take_append_drop u.length (v.reverse.drop (v.length - j - u.length))
      rw [hrev_eq] at happ
      exact ⟨(v.reverse.drop (v.length - j - u.length)).drop u.length, happ⟩

theorem occurrences_append_ge {A : Type*} {u v₁ v₂ : List A} (hu : u ≠ []) :
    occurrences u v₁ + occurrences u v₂ ≤ occurrences u (v₁ ++ v₂) := by
  classical
  rw [occurrences_eq_card_range_length hu, occurrences_eq_card_range_length hu,
    occurrences_eq_card_range_length hu]
  set S₁ := (Finset.range v₁.length).filter (fun i ↦ u <+: v₁.drop i)
  set S₂ := (Finset.range v₂.length).filter (fun i ↦ u <+: v₂.drop i)
  set T := (Finset.range (v₁ ++ v₂).length).filter (fun i ↦ u <+: (v₁ ++ v₂).drop i)
  have hdisj : Disjoint S₁ (S₂.image (fun j ↦ v₁.length + j)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₂ with ⟨j, _, rfl⟩
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    omega
  have hsub : S₁ ∪ S₂.image (fun j ↦ v₁.length + j) ⊆ T := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · rcases Finset.mem_filter.mp hi₁ with ⟨hir, hpre⟩
      rw [Finset.mem_range] at hir
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), ?_⟩
      rw [List.drop_append_of_le_length hir.le]
      exact hpre.trans (List.prefix_append _ _)
    · rcases Finset.mem_image.mp hi₂ with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjr, hpre⟩
      rw [Finset.mem_range] at hjr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), ?_⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left]
      exact hpre
  calc
    S₁.card + S₂.card
        = S₁.card + (S₂.image (fun j ↦ v₁.length + j)).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    _ = (S₁ ∪ S₂.image (fun j ↦ v₁.length + j)).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

theorem occurrences_append_le {A : Type*} {u v₁ v₂ : List A} (hu : u ≠ []) :
    occurrences u (v₁ ++ v₂) ≤ occurrences u v₁ + occurrences u v₂ + u.length := by
  classical
  rw [occurrences_eq_card_range_length hu, occurrences_eq_card_range_length hu,
    occurrences_eq_card_range_length hu]
  set S₁ := (Finset.range v₁.length).filter (fun i ↦ u <+: v₁.drop i)
  set S₂ := (Finset.range v₂.length).filter (fun i ↦ u <+: v₂.drop i)
  set C := Finset.Ico (v₁.length - u.length) v₁.length
  set T := (Finset.range (v₁ ++ v₂).length).filter (fun i ↦ u <+: (v₁ ++ v₂).drop i)
  have hsub : T ⊆ (S₁ ∪ S₂.image (fun j ↦ v₁.length + j)) ∪ C := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hpre⟩
    rw [Finset.mem_range, List.length_append] at hir
    by_cases hlt : i + u.length ≤ v₁.length
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have : 0 < u.length := List.length_pos_iff.mpr hu; omega), ?_⟩
      have hdrop : (v₁ ++ v₂).drop i = v₁.drop i ++ v₂ := List.drop_append_of_le_length (by omega)
      rw [hdrop] at hpre
      rcases hpre with ⟨t, ht⟩
      have htake : (v₁.drop i).take u.length = u := by
        have h := congrArg (List.take u.length) ht
        rw [List.take_left' rfl, List.take_append_of_le_length (by simp; omega)] at h
        exact h.symm
      have happ := List.take_append_drop u.length (v₁.drop i)
      rw [htake] at happ
      exact ⟨(v₁.drop i).drop u.length, happ⟩
    · by_cases hi1 : i < v₁.length
      · apply Finset.mem_union_right
        exact Finset.mem_Ico.mpr ⟨by omega, hi1⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨i - v₁.length, Finset.mem_filter.mpr ⟨?_, ?_⟩, by omega⟩
        · exact Finset.mem_range.mpr (by omega)
        · rw [List.drop_append] at hpre
          have hnil : v₁.drop i = [] := List.drop_eq_nil_of_le (by omega)
          simpa [hnil] using hpre
  calc
    T.card ≤ ((S₁ ∪ S₂.image (fun j ↦ v₁.length + j)) ∪ C).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂.image (fun j ↦ v₁.length + j)).card + C.card := Finset.card_union_le _ _
    _ ≤ S₁.card + (S₂.image (fun j ↦ v₁.length + j)).card + C.card := by
        gcongr
        exact Finset.card_union_le _ _
    _ = S₁.card + S₂.card + C.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    _ ≤ S₁.card + S₂.card + u.length := by
        have hC : C.card ≤ u.length := by
          simp only [C, Nat.card_Ico]
          omega
        omega

/-- A sequence `x : ℕ → A` over a finite alphabet `A` is *normal* if every word `w : List A`
occurs with limiting frequency `1 / (#A)^|w|` in the prefixes `x[1:n]`. -/
def IsNormal {A : Type*} [Fintype A] (x : ℕ → A) : Prop :=
  ∀ w : List A,
    Filter.Tendsto
      (fun n : ℕ ↦ (occurrences w (prefixWord x n) : ℝ) / (n : ℝ))
      Filter.atTop
      (nhds (1 / ((Fintype.card A : ℝ) ^ w.length)))

theorem isNormal_iff {A : Type*} [Fintype A] (x : ℕ → A) :
    IsNormal x ↔
      ∀ w : List A,
        Filter.Tendsto
          (fun n : ℕ ↦ (occurrences w (prefixWord x n) : ℝ) / (n : ℝ))
          Filter.atTop
          (nhds (1 / ((Fintype.card A : ℝ) ^ w.length))) := Iff.rfl

/-! ## Pushdown Transducers, Runs, and Compression Ratio -/

/-- A single transition `src, pop --(input | output)--> dst, push` of a pushdown transducer. -/
@[ext]
structure Transition (A B Z Q : Type*) where
  /-- Starting state. -/
  src : Q
  /-- Top stack symbol popped by the transition. -/
  pop : Z
  /-- Input symbol consumed. -/
  input : A
  /-- Output word emitted. -/
  output : List B
  /-- Ending state. -/
  dst : Q
  /-- Stack word pushed in place of `pop` (written bottom-up). -/
  push : List Z

/-- A real-time pushdown transducer with input alphabet `A`, output alphabet `B`, stack alphabet
`Z`, state set `Q`, initial state `initState`, bottom stack symbol `initStack`, and a finite set
of transitions (`main.tex` lines 165–176). -/
@[ext]
structure PushdownTransducer (A B Z Q : Type*) where
  /-- Initial state `q₀`. -/
  initState : Q
  /-- Initial stack symbol `z₀`. -/
  initStack : Z
  /-- Set of transitions. -/
  transitions : Set (Transition A B Z Q)
  /-- Finiteness of the transition set. -/
  finite_transitions : transitions.Finite

/-- A configuration `⟨state, stack⟩` of a pushdown transducer, with `stack` written bottom-up
(top symbol at the end of the list; `main.tex` lines 183–187). -/
@[ext]
structure Config (Z Q : Type*) where
  /-- Current control state. -/
  state : Q
  /-- Current stack contents (bottom-up; the top symbol is the last element). -/
  stack : List Z

namespace PushdownTransducer

variable {A B Z Q : Type*}

/-- The starting configuration `⟨q₀, [z₀]⟩`. -/
def initConfig (T : PushdownTransducer A B Z Q) : Config Z Q :=
  ⟨T.initState, [T.initStack]⟩

/-- A pushdown transducer is *deterministic* if for every triple `(p, z, a)` there is at most one
transition with `src = p`, `pop = z`, and `input = a` (`main.tex` lines 175–176). -/
def IsDeterministic (T : PushdownTransducer A B Z Q) : Prop :=
  ∀ t₁ ∈ T.transitions, ∀ t₂ ∈ T.transitions,
    t₁.src = t₂.src → t₁.pop = t₂.pop → t₁.input = t₂.input → t₁ = t₂

theorem isDeterministic_iff (T : PushdownTransducer A B Z Q) :
    T.IsDeterministic ↔
      ∀ t₁ ∈ T.transitions, ∀ t₂ ∈ T.transitions,
        t₁.src = t₂.src → t₁.pop = t₂.pop → t₁.input = t₂.input → t₁ = t₂ := Iff.rfl

/-- A single run step `C --(a | v)--> C'` replacing top stack symbol `z` by `h`
(`main.tex` lines 189–191). -/
def RunStep (T : PushdownTransducer A B Z Q)
    (C : Config Z Q) (a : A) (v : List B) (C' : Config Z Q) : Prop :=
  ∃ t ∈ T.transitions, ∃ w : List Z,
    C = ⟨t.src, w ++ [t.pop]⟩ ∧
    C' = ⟨t.dst, w ++ t.push⟩ ∧
    t.input = a ∧ t.output = v

theorem runStep_iff (T : PushdownTransducer A B Z Q)
    (C : Config Z Q) (a : A) (v : List B) (C' : Config Z Q) :
    T.RunStep C a v C' ↔
      ∃ t ∈ T.transitions, ∃ w : List Z,
        C = ⟨t.src, w ++ [t.pop]⟩ ∧
        C' = ⟨t.dst, w ++ t.push⟩ ∧
        t.input = a ∧ t.output = v := Iff.rfl

theorem RunStep.deterministic {T : PushdownTransducer A B Z Q} (hdet : T.IsDeterministic)
    {C C₁ C₂ : Config Z Q} {a : A} {v₁ v₂ : List B}
    (h₁ : T.RunStep C a v₁ C₁) (h₂ : T.RunStep C a v₂ C₂) :
    v₁ = v₂ ∧ C₁ = C₂ := by
  rcases h₁ with ⟨t₁, ht₁, w₁, hC₁, hC₁', hi₁, ho₁⟩
  rcases h₂ with ⟨t₂, ht₂, w₂, hC₂, hC₂', hi₂, ho₂⟩
  rw [hC₁] at hC₂
  injection hC₂ with hsrc hstk
  have hw : w₁ = w₂ := List.append_inj_left' hstk rfl
  have hpop_list : [t₁.pop] = [t₂.pop] := List.append_inj_right' hstk rfl
  have hpop : t₁.pop = t₂.pop := List.cons.inj hpop_list |>.1
  have ht : t₁ = t₂ := hdet t₁ ht₁ t₂ ht₂ hsrc hpop (hi₁.trans hi₂.symm)
  subst ht
  subst hw
  exact ⟨ho₁.symm.trans ho₂, hC₁'.trans hC₂'.symm⟩

/-- A finite run `C₀ --(w | out)--> Cₙ` of `T` (`main.tex` lines 192–198). -/
inductive FiniteRun (T : PushdownTransducer A B Z Q) :
    Config Z Q → List A → List B → Config Z Q → Prop
  | nil (C : Config Z Q) : FiniteRun T C [] [] C
  | cons {C₀ C₁ C₂ : Config Z Q} {a : A} {as : List A} {v vs : List B} :
      T.RunStep C₀ a v C₁ →
      FiniteRun T C₁ as vs C₂ →
      FiniteRun T C₀ (a :: as) (v ++ vs) C₂

theorem FiniteRun.trans {T : PushdownTransducer A B Z Q}
    {C₀ C₁ C₂ : Config Z Q} {u₁ u₂ : List A} {v₁ v₂ : List B}
    (h₁ : T.FiniteRun C₀ u₁ v₁ C₁) (h₂ : T.FiniteRun C₁ u₂ v₂ C₂) :
    T.FiniteRun C₀ (u₁ ++ u₂) (v₁ ++ v₂) C₂ := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hstep _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons hstep (ih h₂)

theorem FiniteRun.single {T : PushdownTransducer A B Z Q}
    {C₀ C₁ : Config Z Q} {a : A} {v : List B} (h : T.RunStep C₀ a v C₁) :
    T.FiniteRun C₀ [a] v C₁ := by
  simpa using FiniteRun.cons h (FiniteRun.nil C₁)

theorem FiniteRun.deterministic {T : PushdownTransducer A B Z Q} (hdet : T.IsDeterministic)
    {C₀ C₁ C₂ : Config Z Q} {w : List A} {v₁ v₂ : List B}
    (h₁ : T.FiniteRun C₀ w v₁ C₁) (h₂ : T.FiniteRun C₀ w v₂ C₂) :
    v₁ = v₂ ∧ C₁ = C₂ := by
  induction h₁ generalizing v₂ C₂ with
  | nil C =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | cons hstep₁ hrest₁ ih =>
    cases h₂ with
    | cons hstep₂ hrest₂ =>
      obtain ⟨hv, hC⟩ := hstep₁.deterministic hdet hstep₂
      subst hv
      subst hC
      obtain ⟨hvs, hC'⟩ := ih hrest₂
      exact ⟨congrArg _ hvs, hC'⟩

/-- Every `PushdownTransducer` with input and output alphabets in the same universe is a
`Cslib.Automata.Transducer` on finite words via `FiniteRun` starting from `initConfig`. -/
instance instCslibTransducer.{u, v} {A B : Type u} {Z Q : Type v} :
    Cslib.Automata.Transducer (PushdownTransducer A B Z Q) A B where
  Translates T xs ys := ∃ C, T.FiniteRun T.initConfig xs ys C

/-- An infinite run of `T` on an infinite input sequence `x : ℕ → A` starting from `initConfig`
(`main.tex` lines 192–196, 260–264). -/
@[ext]
structure InfiniteRun (T : PushdownTransducer A B Z Q) (x : ℕ → A) where
  /-- Sequence of configurations `C₀, C₁, C₂, ...`. -/
  configs : ℕ → Config Z Q
  /-- Sequence of output words `v₁, v₂, ...` emitted at each step. -/
  outputs : ℕ → List B
  /-- The run starts at `T.initConfig`. -/
  init : configs 0 = T.initConfig
  /-- Consecutive configurations are linked by a run step reading `x i` and writing `outputs i`. -/
  step : ∀ i : ℕ, T.RunStep (configs i) (x i) (outputs i) (configs (i + 1))

theorem InfiniteRun.unique_of_isDeterministic {T : PushdownTransducer A B Z Q}
    (hdet : T.IsDeterministic) {x : ℕ → A} (r₁ r₂ : T.InfiniteRun x) :
    r₁ = r₂ := by
  have hcfg : ∀ i, r₁.configs i = r₂.configs i := by
    intro i
    induction i with
    | zero => exact r₁.init.trans r₂.init.symm
    | succ i ih =>
      have hs₁ := r₁.step i
      rw [ih] at hs₁
      exact (hs₁.deterministic hdet (r₂.step i)).2
  exact InfiniteRun.ext (funext hcfg) (funext fun i ↦ by
    have hs₁ := r₁.step i
    rw [hcfg i] at hs₁
    exact (hs₁.deterministic hdet (r₂.step i)).1)

/-- The concatenated output word `v₁ ⋯ vₙ` written during the first `n` steps of an infinite
run `r`. -/
def InfiniteRun.outputPrefix {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) (n : ℕ) : List B :=
  (List.range n).flatMap r.outputs

@[simp]
theorem InfiniteRun.outputPrefix_zero {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) : r.outputPrefix 0 = [] := by
  simp [InfiniteRun.outputPrefix]

theorem InfiniteRun.outputPrefix_succ {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) (n : ℕ) :
    r.outputPrefix (n + 1) = r.outputPrefix n ++ r.outputs n := by
  simp [InfiniteRun.outputPrefix, List.range_succ]

theorem InfiniteRun.outputPrefix_add {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) (a n : ℕ) :
    r.outputPrefix (a + n) =
      r.outputPrefix a ++ ((List.range n).map (a + ·)).flatMap r.outputs := by
  unfold InfiniteRun.outputPrefix
  rw [List.range_add, List.flatMap_append]

theorem InfiniteRun.outputPrefix_prefix_of_le {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) {m n : ℕ} (hmn : m ≤ n) :
    r.outputPrefix m <+: r.outputPrefix n := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [r.outputPrefix_succ]
    exact ih.trans (List.prefix_append _ _)

theorem InfiniteRun.finiteRun_prefix {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) (n : ℕ) :
    T.FiniteRun T.initConfig (prefixWord x n) (r.outputPrefix n) (r.configs n) := by
  induction n with
  | zero =>
    rw [prefixWord_zero, r.outputPrefix_zero, r.init]
    exact .nil _
  | succ n ih =>
    rw [prefixWord_succ, r.outputPrefix_succ]
    exact ih.trans (FiniteRun.single (r.step n))

theorem InfiniteRun.finiteRun_segment {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) (a n : ℕ) :
    T.FiniteRun (r.configs a)
      (List.ofFn (fun i : Fin n ↦ x (a + i.val)))
      (((List.range n).map (a + ·)).flatMap r.outputs)
      (r.configs (a + n)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.range_zero, List.map_nil, List.flatMap_nil, Nat.add_zero]
    exact .nil _
  | succ m ih =>
    have hofFn : List.ofFn (fun i : Fin (m + 1) ↦ x (a + i.val)) =
        List.ofFn (fun i : Fin m ↦ x (a + i.val)) ++ [x (a + m)] := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        rw [List.getElem_ofFn]
        by_cases him : i < m
        · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
        · have hi_eq : i = m := by
            simp only [List.length_ofFn] at h₁
            omega
          subst hi_eq
          rw [List.getElem_append_right (by simp)]
          simp
    rw [hofFn, List.range_succ, List.map_append, List.map_singleton,
      List.flatMap_append, List.flatMap_singleton, ← Nat.add_assoc]
    exact ih.trans (FiniteRun.single (r.step (a + m)))

/-- The output stream (`ℕ → Option B`, representing an element of `B* ∪ B^ℕ`) produced by an
infinite run `r`: position `k` holds the `k`-th emitted symbol if at least `k + 1` symbols are
eventually output, and `none` otherwise. -/
noncomputable def InfiniteRun.outputSeq {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) (k : ℕ) : Option B := by
  classical
  exact if h : ∃ n : ℕ, k < (r.outputPrefix n).length then
    some ((r.outputPrefix (Nat.find h))[k]'(Nat.find_spec h))
  else
    none

theorem InfiniteRun.outputSeq_eq_some_of_lt {T : PushdownTransducer A B Z Q} {x : ℕ → A}
    (r : T.InfiniteRun x) {n k : ℕ} (hk : k < (r.outputPrefix n).length) :
    r.outputSeq k = some ((r.outputPrefix n)[k]'hk) := by
  classical
  have hex : ∃ m : ℕ, k < (r.outputPrefix m).length := ⟨n, hk⟩
  simp only [InfiniteRun.outputSeq, hex, ↓reduceDIte]
  congr 1
  set m := Nat.find hex
  have hm : k < (r.outputPrefix m).length := Nat.find_spec hex
  have hle : m ≤ n := Nat.find_min' hex hk
  rcases r.outputPrefix_prefix_of_le hle with ⟨t, ht⟩
  have hget := congrArg (fun l ↦ l[k]?) ht
  rw [List.getElem?_append_left hm, List.getElem?_eq_getElem hm,
    List.getElem?_eq_getElem hk] at hget
  exact Option.some.inj hget

/-- A pushdown transducer `T` realizes a *one-to-one* function on infinite sequences if no two
distinct infinite input sequences have infinite runs producing the same output stream
(`main.tex` lines 240, 271–273). -/
def IsOneToOne (T : PushdownTransducer A B Z Q) : Prop :=
  ∀ ⦃x₁ x₂ : ℕ → A⦄ (r₁ : T.InfiniteRun x₁) (r₂ : T.InfiniteRun x₂),
    r₁.outputSeq = r₂.outputSeq → x₁ = x₂

theorem isOneToOne_iff (T : PushdownTransducer A B Z Q) :
    T.IsOneToOne ↔
      ∀ ⦃x₁ x₂ : ℕ → A⦄ (r₁ : T.InfiniteRun x₁) (r₂ : T.InfiniteRun x₂),
        r₁.outputSeq = r₂.outputSeq → x₁ = x₂ := Iff.rfl

/-- The compression ratio `ρ = liminf_{n → ∞} (|v₁ ⋯ vₙ| * log #B) / (n * log #A)` of an infinite
run `r` (`main.tex` lines 261–268). -/
noncomputable def InfiniteRun.compressionRatio [Fintype A] [Fintype B]
    {T : PushdownTransducer A B Z Q} {x : ℕ → A} (r : T.InfiniteRun x) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦
      ((r.outputPrefix n).length : ℝ) * Real.log (Fintype.card B : ℝ) /
        ((n : ℝ) * Real.log (Fintype.card A : ℝ)))
    Filter.atTop

theorem InfiniteRun.compressionRatio_eq_liminf [Fintype A] [Fintype B]
    {T : PushdownTransducer A B Z Q} {x : ℕ → A} (r : T.InfiniteRun x) :
    r.compressionRatio =
      Filter.liminf
        (fun n : ℕ ↦
          ((r.outputPrefix n).length : ℝ) * Real.log (Fintype.card B : ℝ) /
            ((n : ℝ) * Real.log (Fintype.card A : ℝ)))
        Filter.atTop := by
  rfl

/-- A pushdown transducer `T` *compresses* an infinite sequence `x` if the alphabets are
nontrivial (`#A ≥ 2`, `#B ≥ 2` so `log #A > 0` and `log #B > 0`), `T` realizes a one-to-one
function, `T` admits an infinite run on `x`, and every infinite run of `T` on `x` has compression
ratio strictly less than `1` (`main.tex` lines 269–273). -/
def Compresses [Fintype A] [Fintype B]
    (T : PushdownTransducer A B Z Q) (x : ℕ → A) : Prop :=
  2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B ∧ T.IsOneToOne ∧
    Nonempty (T.InfiniteRun x) ∧ ∀ r : T.InfiniteRun x, r.compressionRatio < 1

theorem compresses_iff [Fintype A] [Fintype B]
    (T : PushdownTransducer A B Z Q) (x : ℕ → A) :
    T.Compresses x ↔
      2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B ∧ T.IsOneToOne ∧
        Nonempty (T.InfiniteRun x) ∧ ∀ r : T.InfiniteRun x, r.compressionRatio < 1 := Iff.rfl

end PushdownTransducer

/-! ## The Transducer `𝒯_k` -/

/-- Output alphabet `B = A ⊎ {△, □}` of `𝒯_k` (`main.tex` lines 204–206). -/
inductive OutSym (k : ℕ) where
  /-- An input alphabet symbol `a ∈ {0, ..., k - 1}`. -/
  | sym (a : Fin k)
  /-- The odd-pop marker `△`. -/
  | tri
  /-- The double-pop marker `□`. -/
  | sq
  deriving DecidableEq

/-- Equivalence `OutSym k ≃ Fin k ⊕ Bool` used to endow `OutSym k` with its canonical `Fintype`. -/
def outSymEquiv (k : ℕ) : OutSym k ≃ Fin k ⊕ Bool where
  toFun
    | .sym a => .inl a
    | .tri => .inr false
    | .sq => .inr true
  invFun
    | .inl a => .sym a
    | .inr false => .tri
    | .inr true => .sq
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | (_ | _) <;> rfl

instance (k : ℕ) : Fintype (OutSym k) :=
  Fintype.ofEquiv (Fin k ⊕ Bool) (outSymEquiv k).symm

@[simp]
theorem card_outSym (k : ℕ) : Fintype.card (OutSym k) = k + 2 := by
  rw [Fintype.card_congr (outSymEquiv k), Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

/-- Stack alphabet `Z = A ⊎ {⊥}` of `𝒯_k` (`main.tex` lines 224–225). -/
inductive StackSym (k : ℕ) where
  /-- The bottom-of-stack sentinel `⊥`. -/
  | bot
  /-- A symbol `a ∈ {0, ..., k - 1}` stored on the stack. -/
  | sym (a : Fin k)
  deriving DecidableEq

/-- Equivalence `StackSym k ≃ Option (Fin k)` for canonical `Fintype`. -/
def stackSymEquiv (k : ℕ) : StackSym k ≃ Option (Fin k) where
  toFun
    | .bot => none
    | .sym a => some a
  invFun
    | none => .bot
    | some a => .sym a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (k : ℕ) : Fintype (StackSym k) :=
  Fintype.ofEquiv (Option (Fin k)) (stackSymEquiv k).symm

@[simp]
theorem card_stackSym (k : ℕ) : Fintype.card (StackSym k) = k + 1 := by
  rw [Fintype.card_congr (stackSymEquiv k), Fintype.card_option, Fintype.card_fin]

/-- The deterministic transition function producing the unique transition of `𝒯_k` for each
triple `(p, z, a) ∈ Fin 2 × StackSym k × Fin k` (`main.tex` lines 230–239). -/
def transducerTransition {k : ℕ} (p : Fin 2) (z : StackSym k) (a : Fin k) :
    Transition (Fin k) (OutSym k) (StackSym k) (Fin 2) :=
  if z = .sym a then
    if p = 0 then
      ⟨0, z, a, [], 1, []⟩
    else
      ⟨1, z, a, [.sq], 0, []⟩
  else
    if p = 0 then
      ⟨0, z, a, [.sym a], 0, [z, .sym a]⟩
    else
      ⟨1, z, a, [.tri, .sym a], 0, [z, .sym a]⟩

/-- The deterministic pushdown transducer `𝒯_k` with state set `{0, 1}`, initial state `0`,
stack alphabet `Fin k ⊎ {⊥}`, bottom symbol `⊥`, output alphabet `Fin k ⊎ {△, □}`, and
transition set `E` (`main.tex` lines 204–239). -/
def transducer (k : ℕ) : PushdownTransducer (Fin k) (OutSym k) (StackSym k) (Fin 2) where
  initState := 0
  initStack := .bot
  transitions := Set.range (fun t : Fin 2 × StackSym k × Fin k ↦
    transducerTransition t.1 t.2.1 t.2.2)
  finite_transitions := Set.finite_range _

theorem transducer_initConfig (k : ℕ) :
    (transducer k).initConfig = ⟨0, [StackSym.bot]⟩ := by rfl

theorem transducer_mem_transitions_iff {k : ℕ}
    (t : Transition (Fin k) (OutSym k) (StackSym k) (Fin 2)) :
    t ∈ (transducer k).transitions ↔ ∃ p z a, transducerTransition p z a = t := by
  constructor
  · rintro ⟨⟨p, z, a⟩, rfl⟩
    exact ⟨p, z, a, rfl⟩
  · rintro ⟨p, z, a, rfl⟩
    exact ⟨(p, z, a), rfl⟩

theorem transducerTransition_src {k : ℕ} (p : Fin 2) (z : StackSym k) (a : Fin k) :
    (transducerTransition p z a).src = p := by
  unfold transducerTransition
  fin_cases p <;> simp <;> split_ifs <;> rfl

theorem transducerTransition_pop {k : ℕ} (p : Fin 2) (z : StackSym k) (a : Fin k) :
    (transducerTransition p z a).pop = z := by
  unfold transducerTransition
  split_ifs <;> rfl

theorem transducerTransition_input {k : ℕ} (p : Fin 2) (z : StackSym k) (a : Fin k) :
    (transducerTransition p z a).input = a := by
  unfold transducerTransition
  split_ifs <;> rfl

theorem transducerTransition_bot_zero {k : ℕ} (a : Fin k) :
    transducerTransition 0 .bot a = ⟨0, .bot, a, [.sym a], 0, [.bot, .sym a]⟩ := by
  simp [transducerTransition]

theorem transducerTransition_bot_one {k : ℕ} (a : Fin k) :
    transducerTransition 1 .bot a = ⟨1, .bot, a, [.tri, .sym a], 0, [.bot, .sym a]⟩ := by
  simp [transducerTransition]

theorem transducerTransition_sym_eq_zero {k : ℕ} (a : Fin k) :
    transducerTransition 0 (.sym a) a = ⟨0, .sym a, a, [], 1, []⟩ := by
  simp [transducerTransition]

theorem transducerTransition_sym_eq_one {k : ℕ} (a : Fin k) :
    transducerTransition 1 (.sym a) a = ⟨1, .sym a, a, [.sq], 0, []⟩ := by
  simp [transducerTransition]

theorem transducerTransition_sym_ne_zero {k : ℕ} {b a : Fin k} (h : b ≠ a) :
    transducerTransition 0 (.sym b) a =
      ⟨0, .sym b, a, [.sym a], 0, [.sym b, .sym a]⟩ := by
  have hne : StackSym.sym b ≠ StackSym.sym a := fun heq ↦ h (StackSym.sym.inj heq)
  simp [transducerTransition, hne]

theorem transducerTransition_sym_ne_one {k : ℕ} {b a : Fin k} (h : b ≠ a) :
    transducerTransition 1 (.sym b) a =
      ⟨1, .sym b, a, [.tri, .sym a], 0, [.sym b, .sym a]⟩ := by
  have hne : StackSym.sym b ≠ StackSym.sym a := fun heq ↦ h (StackSym.sym.inj heq)
  simp [transducerTransition, hne]

/-! ## Lexicographic Words `w_n`, Palindrome Blocks `w_n w̃_n`, and Sequence `x` -/

/-- The list of all words of length `n` over `Fin k`, in strict lexicographic order. -/
def allWordsLex (k : ℕ) : ℕ → List (List (Fin k))
  | 0 => [[]]
  | n + 1 => (List.finRange k).flatMap (fun a ↦ (allWordsLex k n).map (a :: ·))

@[simp]
theorem allWordsLex_zero (k : ℕ) : allWordsLex k 0 = [[]] := by rfl

theorem allWordsLex_succ (k n : ℕ) :
    allWordsLex k (n + 1) = (List.finRange k).flatMap (fun a ↦ (allWordsLex k n).map (a :: ·)) := by
  rfl

theorem length_allWordsLex (k n : ℕ) : (allWordsLex k n).length = k ^ n := by
  induction n with
  | zero => simp [allWordsLex]
  | succ n ih =>
    simp [allWordsLex, List.length_flatMap, ih, pow_succ']

theorem mem_allWordsLex_iff {k n : ℕ} {w : List (Fin k)} :
    w ∈ allWordsLex k n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allWordsLex]
  | succ n ih =>
    cases w with
    | nil =>
      simp [allWordsLex]
    | cons a ws =>
      simp [allWordsLex, ih]

theorem pairwise_lex_allWordsLex (k n : ℕ) :
    (allWordsLex k n).Pairwise (List.Lex (· < ·)) := by
  induction n with
  | zero => simp [allWordsLex]
  | succ n ih =>
    rw [allWordsLex_succ, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact ih.imp (fun h ↦ List.Lex.cons h)
    · have hfin : (List.finRange k).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simpa using hij
      exact hfin.imp fun {a b} hab u hu v hv ↦ by
        rcases List.mem_map.mp hu with ⟨u', _, rfl⟩
        rcases List.mem_map.mp hv with ⟨v', _, rfl⟩
        exact List.Lex.rel hab

/-- The word `w_n`: concatenation in lexicographic order of all words of length `n` over
`{0, ..., k - 1}` (`main.tex` lines 279–280). -/
def lexWord (k n : ℕ) : List (Fin k) :=
  (allWordsLex k n).flatten

theorem lexWord_eq_flatten (k n : ℕ) : lexWord k n = (allWordsLex k n).flatten := by rfl

theorem length_lexWord (k n : ℕ) : (lexWord k n).length = n * k ^ n := by
  unfold lexWord
  rw [List.length_flatten]
  have hmap : (allWordsLex k n).map List.length =
      List.replicate (allWordsLex k n).length n := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro l hl
    rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
    exact mem_allWordsLex_iff.mp hw
  rw [hmap, List.sum_replicate, smul_eq_mul, length_allWordsLex, mul_comm]

/-- The palindrome block `w_n w̃_n` of length `2 n k^n` (`main.tex` line 282). -/
def blockWord (k n : ℕ) : List (Fin k) :=
  lexWord k n ++ (lexWord k n).reverse

theorem blockWord_eq_append_reverse (k n : ℕ) :
    blockWord k n = lexWord k n ++ (lexWord k n).reverse := by rfl

theorem length_blockWord (k n : ℕ) : (blockWord k n).length = 2 * n * k ^ n := by
  simp only [blockWord, List.length_append, List.length_reverse, length_lexWord]
  ring

/-- Cumulative length `∑_{j=1}^{m} |w_j w̃_j|` of the first `m` palindrome blocks. -/
def cumBlockLen (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumBlockLen k m + (blockWord k (m + 1)).length

@[simp]
theorem cumBlockLen_zero (k : ℕ) : cumBlockLen k 0 = 0 := by rfl

theorem cumBlockLen_succ (k m : ℕ) :
    cumBlockLen k (m + 1) = cumBlockLen k m + (blockWord k (m + 1)).length := by rfl

theorem cumBlockLen_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (cumBlockLen k) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [cumBlockLen_succ, length_blockWord]
  have hpow : 0 < k ^ (m + 1) := pow_pos hk (m + 1)
  have hpos : 0 < 2 * (m + 1) * k ^ (m + 1) := by positivity
  omega

theorem cumBlockLen_ge_id {k : ℕ} (hk : 0 < k) (m : ℕ) : m ≤ cumBlockLen k m :=
  (cumBlockLen_strictMono hk).id_le m

private theorem exists_lt_cumBlockLen {k : ℕ} (hk : 0 < k) (i : ℕ) :
    ∃ m : ℕ, i < cumBlockLen k (m + 1) :=
  ⟨i, lt_of_le_of_lt (cumBlockLen_ge_id hk i)
    (cumBlockLen_strictMono hk (Nat.lt_succ_self i))⟩

/-- The block index `m` (0-based, corresponding to block `w_{m+1} w̃_{m+1}`) containing
position `i` in the infinite sequence `w₁ w̃₁ w₂ w̃₂ ⋯`. -/
def blockIndex (k : ℕ) (hk : 0 < k) (i : ℕ) : ℕ :=
  Nat.find (exists_lt_cumBlockLen hk i)

theorem lt_cumBlockLen_blockIndex_succ {k : ℕ} (hk : 0 < k) (i : ℕ) :
    i < cumBlockLen k (blockIndex k hk i + 1) := by
  unfold blockIndex
  exact Nat.find_spec (exists_lt_cumBlockLen hk i)

theorem cumBlockLen_blockIndex_le {k : ℕ} (hk : 0 < k) (i : ℕ) :
    cumBlockLen k (blockIndex k hk i) ≤ i := by
  cases hm : blockIndex k hk i with
  | zero => simp
  | succ m =>
    have hlt : m < Nat.find (exists_lt_cumBlockLen hk i) := by
      change m < blockIndex k hk i
      omega
    have hnot : ¬ (i < cumBlockLen k (m + 1)) := Nat.find_min (exists_lt_cumBlockLen hk i) hlt
    omega

theorem blockIndex_eq_of_bounds {k : ℕ} (hk : 0 < k) {i m : ℕ}
    (hlo : cumBlockLen k m ≤ i) (hhi : i < cumBlockLen k (m + 1)) :
    blockIndex k hk i = m := by
  apply le_antisymm
  · unfold blockIndex
    exact Nat.find_min' (exists_lt_cumBlockLen hk i) hhi
  · by_contra hlt
    push Not at hlt
    have h1 : blockIndex k hk i + 1 ≤ m := hlt
    have h2 : cumBlockLen k (blockIndex k hk i + 1) ≤ cumBlockLen k m :=
      (cumBlockLen_strictMono hk).monotone h1
    have h3 := lt_cumBlockLen_blockIndex_succ hk i
    omega

/-- The infinite sequence `x = w₁ w̃₁ w₂ w̃₂ w₃ w̃₃ ⋯` over `Fin k` (`main.tex` line 282). -/
def targetSeq (k : ℕ) (hk : 0 < k) (i : ℕ) : Fin k :=
  (blockWord k (blockIndex k hk i + 1))[i - cumBlockLen k (blockIndex k hk i)]'(by
    have hlo := cumBlockLen_blockIndex_le hk i
    have hhi := lt_cumBlockLen_blockIndex_succ hk i
    rw [cumBlockLen_succ] at hhi
    omega)

theorem targetSeq_eq_blockWord_getElem {k : ℕ} (hk : 0 < k) {m j : ℕ}
    (hj : j < (blockWord k (m + 1)).length) :
    targetSeq k hk (cumBlockLen k m + j) = (blockWord k (m + 1))[j]'hj := by
  have hbi : blockIndex k hk (cumBlockLen k m + j) = m :=
    blockIndex_eq_of_bounds hk (Nat.le_add_right _ _) (by rw [cumBlockLen_succ]; omega)
  unfold targetSeq
  simp only [hbi, Nat.add_sub_cancel_left]

theorem prefixWord_targetSeq_cumBlockLen_succ {k : ℕ} (hk : 0 < k) (m : ℕ) :
    prefixWord (targetSeq k hk) (cumBlockLen k (m + 1)) =
      prefixWord (targetSeq k hk) (cumBlockLen k m) ++ blockWord k (m + 1) := by
  apply List.ext_getElem
  · simp [cumBlockLen_succ]
  · intro i h₁ h₂
    rw [getElem_prefixWord]
    by_cases hi : i < cumBlockLen k m
    · rw [List.getElem_append_left (by simpa using hi), getElem_prefixWord]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hi)]
      have hlen : i - cumBlockLen k m < (blockWord k (m + 1)).length := by
        simp only [length_prefixWord, cumBlockLen_succ] at h₁
        omega
      have heq : i = cumBlockLen k m + (i - cumBlockLen k m) := by omega
      conv_lhs => rw [heq]
      simpa using targetSeq_eq_blockWord_getElem hk hlen

theorem segment_targetSeq_eq_blockWord {k : ℕ} (hk : 0 < k) (m : ℕ) :
    List.ofFn (fun i : Fin (blockWord k (m + 1)).length ↦
      targetSeq k hk (cumBlockLen k m + i.val)) = blockWord k (m + 1) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    exact targetSeq_eq_blockWord_getElem hk h₂

/-! ## Maximal Constant-Symbol Blocks and Blocks of Length 1 -/

/-- A maximal constant-symbol block `[i, j]` in a finite word `w` (`main.tex` lines 416–421). -/
def IsBlock {A : Type*} (w : List A) (i j : ℕ) : Prop :=
  i ≤ j ∧ j < w.length ∧
    (∀ t, i ≤ t → t ≤ j → w[t]? = w[i]?) ∧
    (0 < i → w[i - 1]? ≠ w[i]?) ∧
    (j + 1 < w.length → w[j]? ≠ w[j + 1]?)

/-- Position `i` forms a block of length `1` in `w`: distinct from its immediate left and right
neighbors whenever they exist (`main.tex` lines 416–421). -/
def IsUnitBlock {A : Type*} (w : List A) (i : Fin w.length) : Prop :=
  (0 < i.val → w[i.val - 1]? ≠ w[i.val]?) ∧
  (i.val + 1 < w.length → w[i.val]? ≠ w[i.val + 1]?)

theorem isUnitBlock_iff {A : Type*} (w : List A) (i : Fin w.length) :
    IsUnitBlock w i ↔
      (0 < i.val → w[i.val - 1]? ≠ w[i.val]?) ∧
      (i.val + 1 < w.length → w[i.val]? ≠ w[i.val + 1]?) := Iff.rfl

instance instDecidableIsUnitBlock {A : Type*} [DecidableEq A] (w : List A) (i : Fin w.length) :
    Decidable (IsUnitBlock w i) :=
  decidable_of_iff _ (isUnitBlock_iff w i).symm

theorem isUnitBlock_iff_isBlock {A : Type*} (w : List A) (i : Fin w.length) :
    IsUnitBlock w i ↔ IsBlock w i.val i.val := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨le_rfl, i.isLt, ?_, hL, hR⟩
    intro t h₁ h₂
    have hti : t = i.val := by omega
    subst hti
    rfl
  · rintro ⟨_, _, _, hL, hR⟩
    exact ⟨hL, hR⟩

/-- The number of blocks of length `1` in a finite word `w`. -/
noncomputable def unitBlockCount {A : Type*} (w : List A) : ℕ :=
  Nat.card { i : Fin w.length // IsUnitBlock w i }

theorem unitBlockCount_eq_card_filter {A : Type*} [DecidableEq A] (w : List A) :
    unitBlockCount w =
      ((Finset.univ : Finset (Fin w.length)).filter (fun i ↦ IsUnitBlock w i)).card := by
  unfold unitBlockCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Papers.arxiv_2205_00734
