module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Decoupled
   Fitness Criteria for Reactive Systems", arXiv:2212.12455, https://arxiv.org/abs/2212.12455.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2212_12455.Framework

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

/-!
# Decoupled Fitness Criteria: Syntactic Instantiation (LTS, DFA, Compatibility)

This module formalizes Section 3.2 of Derek Egolf and Stavros Tripakis, *Decoupled Fitness
Criteria for Reactive Systems* (`arXiv:2212.12455`), built directly on `Cslib.Automata.NA`
(finite labeled transition systems), `Cslib.LTS.Execution` (finite paths), and
`Cslib.Automata.DA.FinAcc` (deterministic finite automata).

## Main definitions

- `Papers.arxiv_2212_12455.ltsPathRel`: the path relation `Δ̂ ⊆ Q* × Σ*` of an LTS via
  `Cslib.LTS.Execution` (Section 3.2).
- `Papers.arxiv_2212_12455.LtsRun` and `Papers.arxiv_2212_12455.ltsDenotation`: length-`n`
  runs and the abstract denotation `(M_n)_{n ∈ ℕ}` of a finite LTS `M` (Section 3.2).
- `Papers.arxiv_2212_12455.dfaRunStates`, `Papers.arxiv_2212_12455.dfaFitness`, and
  `Papers.arxiv_2212_12455.dfaTupleFitness`: state-visit sequence and accepting-state count
  fitness function represented by a tuple of DFAs (Section 3.2).
- `Papers.arxiv_2212_12455.IsCompatible`: compatibility of a conditional representation `h` and
  a fitness function `f` across all finite LTSs (Definition `defcondcomposep`).
- `Papers.arxiv_2212_12455.FitnessEvaluationInstance`: inputs to Problem 1 (`prob_`).

## Main results

- `Papers.arxiv_2212_12455.count_ltsDenotation_eq_card_paths`: exact multiplicity formula
  `w ∈_c M_n ↔ c = |{ q̂ ∈ Q* | (q̂, w) ∈ Δ̂ }|` (Section 3.2).
- `Papers.arxiv_2212_12455.isAbstractSystem_ltsDenotation`: every finite LTS denotation
  satisfies the prefix-closed abstract system axioms (Section 2 & 3.2).
- `Papers.arxiv_2212_12455.psiRate_map_rateDollar_ltsDenotation` and
  `Papers.arxiv_2212_12455.isCompatible_rateDollar_avgRate`: Lemma 2 (`thm_rate_sat_pred`).
- `Papers.arxiv_2212_12455.not_isCompatible_rateDollarPerZero`: witness that `(#_$, #_0)` is
  not compatible with `@_avg` via `Ψ_rate` (Section 3.2 remark).
-/

public section

open Cslib Cslib.Automata

namespace Papers.arxiv_2212_12455

/-! ### Finite LTS Path Relation and Denotation -/

/-- The path relation `Δ̂ ⊆ Q* × Σ*` of a labeled transition system `M` (Section 3.2):
`(ss, w) ∈ Δ̂` iff `ss` is a finite execution of `M` on label word `w` starting from some
`q₀ ∈ M.start`. -/
def ltsPathRel {Q Sym : Type*} (M : NA Q Sym) (ss : List Q) (w : List Sym) : Prop :=
  ∃ s ∈ M.start, ∃ t : Q, M.Execution s w t ss

/-- Indexed characterization of `ltsPathRel` matching conditions (1) and (2) of Section 3.2:
`ss.length = w.length + 1`, `ss[0] ∈ M.start`, and `M.Tr ss[k] w[k] ss[k + 1]` for all
`k < w.length`. -/
theorem ltsPathRel_iff_index {Q Sym : Type*} (M : NA Q Sym) (ss : List Q) (w : List Sym) :
    ltsPathRel M ss w ↔
      ∃ (hl : ss.length = w.length + 1),
        ss[0]'(hl ▸ Nat.zero_lt_succ w.length) ∈ M.start ∧
        ∀ k (hk : k < w.length),
          M.Tr (ss[k]'(by omega)) (w[k]'hk) (ss[k + 1]'(by omega)) := by
  constructor
  · rintro ⟨s, hs, t, hex⟩
    refine ⟨hex.length, ?_, fun k hk => hex.trans k hk⟩
    rwa [hex.start]
  · rintro ⟨hl, hs, htr⟩
    refine ⟨ss[0]'(hl ▸ Nat.zero_lt_succ w.length), hs,
      ss[ss.length - 1]'(by omega), ?_⟩
    exact LTS.Execution.mk hl rfl rfl htr

/-- Characterization of empty-word paths (Section 3.2 note): `(ss, ε) ∈ Δ̂` iff `ss = [q₀]` for
some initial state `q₀ ∈ M.start`. -/
theorem ltsPathRel_nil_iff {Q Sym : Type*} (M : NA Q Sym) (ss : List Q) :
    ltsPathRel M ss [] ↔ ∃ q₀ ∈ M.start, ss = [q₀] := by
  constructor
  · rintro ⟨s, hs, t, hex⟩
    cases hex with
    | refl => exact ⟨s, hs, rfl⟩
  · rintro ⟨q₀, hq₀, rfl⟩
    exact ⟨q₀, hq₀, q₀, LTS.Execution.refl q₀⟩

/-- A finite run of length `n` in an LTS `M`: an indexed word `word : Fin n → Sym` and an indexed
state sequence `states : Fin (n + 1) → Q` starting in `M.start` and obeying `M.Tr` at each step.
-/
@[ext]
structure LtsRun {Q Sym : Type*} (M : NA Q Sym) (n : ℕ) where
  /-- The sequence of `n` transition labels. -/
  word : Fin n → Sym
  /-- The sequence of `n + 1` visited states. -/
  states : Fin (n + 1) → Q
  /-- The initial state lies in `M.start`. -/
  start_mem : states 0 ∈ M.start
  /-- Every consecutive transition belongs to `M.Tr`. -/
  step_tr : ∀ i : Fin n, M.Tr (states i.castSucc) (word i) (states i.succ)

instance instFiniteLtsRun {Q Sym : Type*} [Finite Q] [Finite Sym] (M : NA Q Sym) (n : ℕ) :
    Finite (LtsRun M n) :=
  Finite.of_injective
    (fun r : LtsRun M n => (r.word, r.states))
    (fun r₁ r₂ h => by
      have hw : r₁.word = r₂.word := congrArg Prod.fst h
      have hs : r₁.states = r₂.states := congrArg Prod.snd h
      exact LtsRun.ext hw hs)

/-- Every `LtsRun M n` corresponds to a pair in `ltsPathRel M`. -/
theorem LtsRun.toPathRel {Q Sym : Type*} {M : NA Q Sym} {n : ℕ} (r : LtsRun M n) :
    ltsPathRel M (List.ofFn r.states) (List.ofFn r.word) := by
  rw [ltsPathRel_iff_index]
  refine ⟨by simp only [List.length_ofFn], ?_, ?_⟩
  · simp only [List.getElem_ofFn]
    exact r.start_mem
  · intro k hk
    have hk' : k < n := by simpa only [List.length_ofFn] using hk
    simp only [List.getElem_ofFn]
    exact r.step_tr ⟨k, hk'⟩

/-- Equivalence between `LtsRun M n` and length-`n` pairs `(ss, w)` in the path relation `Δ̂`. -/
def ltsRunEquivPathRel {Q Sym : Type*} (M : NA Q Sym) (n : ℕ) :
    LtsRun M n ≃ { p : List Q × List Sym // p.2.length = n ∧ ltsPathRel M p.1 p.2 } where
  toFun r := ⟨(List.ofFn r.states, List.ofFn r.word), List.length_ofFn, r.toPathRel⟩
  invFun p :=
    have hidx := (ltsPathRel_iff_index M p.1.1 p.1.2).mp p.2.2
    have hlen1 : p.1.1.length = n + 1 := hidx.1.trans (congrArg (· + 1) p.2.1)
    { word := fun i => p.1.2[i.val]'(p.2.1.symm ▸ i.isLt)
      states := fun i => p.1.1[i.val]'(hlen1.symm ▸ i.isLt)
      start_mem := hidx.2.1
      step_tr := fun i => hidx.2.2 i.val (p.2.1.symm ▸ i.isLt) }
  left_inv r := by
    ext i <;> simp only [List.getElem_ofFn]
  right_inv p := by
    apply Subtype.ext
    have hidx := (ltsPathRel_iff_index M p.1.1 p.1.2).mp p.2.2
    have hlen1 : p.1.1.length = n + 1 := hidx.1.trans (congrArg (· + 1) p.2.1)
    have hlen2 : p.1.2.length = n := p.2.1
    apply Prod.ext
    · apply List.ext_getElem (by simp only [List.length_ofFn, hlen1])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
    · apply List.ext_getElem (by simp only [List.length_ofFn, hlen2])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn]

/-- For a fixed word `w` of length `n`, the runs of `M` whose label word is `w` are in bijection
with `{ ss : List Q // ltsPathRel M ss w }`. -/
def ltsRunWordEquivPaths {Q Sym : Type*} (M : NA Q Sym) (n : ℕ) (w : List Sym)
    (hw : w.length = n) :
    { r : LtsRun M n // List.ofFn r.word = w } ≃ { ss : List Q // ltsPathRel M ss w } where
  toFun r := ⟨List.ofFn r.1.states, by have h := r.1.toPathRel; rwa [r.2] at h⟩
  invFun ss :=
    have hidx := (ltsPathRel_iff_index M ss.1 w).mp ss.2
    have hlen1 : ss.1.length = n + 1 := hidx.1.trans (congrArg (· + 1) hw)
    ⟨{ word := fun i => w[i.val]'(hw.symm ▸ i.isLt)
       states := fun i => ss.1[i.val]'(hlen1.symm ▸ i.isLt)
       start_mem := hidx.2.1
       step_tr := fun i => hidx.2.2 i.val (hw.symm ▸ i.isLt) },
      by
        apply List.ext_getElem (by simp only [List.length_ofFn, hw])
        intro k hk₁ hk₂
        simp only [List.getElem_ofFn]⟩
  left_inv r := by
    apply Subtype.ext
    ext i
    · dsimp only
      have hi : i.val < (List.ofFn r.1.word).length := by simp only [List.length_ofFn]; exact i.isLt
      have hget : w[i.val]'(hw.symm ▸ i.isLt) = (List.ofFn r.1.word)[i.val]'hi := by
        congr 1
        exact r.2.symm
      rw [hget]
      simp only [List.getElem_ofFn]
    · simp only [List.getElem_ofFn]
  right_inv ss := by
    apply Subtype.ext
    have hidx := (ltsPathRel_iff_index M ss.1 w).mp ss.2
    have hlen1 : ss.1.length = n + 1 := hidx.1.trans (congrArg (· + 1) hw)
    apply List.ext_getElem (by simp only [List.length_ofFn, hlen1])
    intro k hk₁ hk₂
    simp only [List.getElem_ofFn]

/-- The abstract denotation `(M_n)_{n ∈ ℕ}` of a finite LTS `M` (Section 3.2): `M_n` is the
multiset of label words of all length-`n` runs of `M`. -/
noncomputable def ltsDenotation {Q Sym : Type*} [Finite Q] [Finite Sym] (M : NA Q Sym) :
    AbstractDenotation Sym :=
  fun n =>
    let _ : Fintype (LtsRun M n) := Fintype.ofFinite (LtsRun M n)
    (Finset.univ : Finset (LtsRun M n)).val.map (fun r => List.ofFn r.word)

/-- Every word occurring in `ltsDenotation M n` has length `n`. -/
theorem length_eq_of_mem_ltsDenotation {Q Sym : Type*} [Finite Q] [Finite Sym]
    (M : NA Q Sym) {n : ℕ} {w : List Sym} (hw : w ∈ ltsDenotation M n) :
    w.length = n := by
  unfold ltsDenotation at hw
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hw
  exact List.length_ofFn

/-- Exact multiplicity characterization of `ltsDenotation` (Section 3.2): for every `w` of length
`n`, the multiplicity of `w` in `M_n` equals `|{ q̂ ∈ Q* | (q̂, w) ∈ Δ̂ }|`. -/
theorem count_ltsDenotation_eq_card_paths {Q Sym : Type*} [Finite Q] [Finite Sym] [DecidableEq Sym]
    (M : NA Q Sym) (n : ℕ) (w : List Sym) (hw : w.length = n) :
    (ltsDenotation M n).count w = Nat.card { ss : List Q // ltsPathRel M ss w } := by
  classical
  let _ : Fintype (LtsRun M n) := Fintype.ofFinite (LtsRun M n)
  have h1 : (ltsDenotation M n).count w =
      ((Finset.univ : Finset (LtsRun M n)).filter (fun r => List.ofFn r.word = w)).card := by
    unfold ltsDenotation
    rw [count_map_eq_card_multisetRestrict, card_multisetRestrict_finset]
  rw [h1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (ltsRunWordEquivPaths M n w hw)

/-- Membership of a run's label word in `ltsDenotation M n`. -/
theorem mem_ltsDenotation_of_run {Q Sym : Type*} [Finite Q] [Finite Sym]
    (M : NA Q Sym) {n : ℕ} (r : LtsRun M n) :
    List.ofFn r.word ∈ ltsDenotation M n := by
  unfold ltsDenotation
  let _ : Fintype (LtsRun M n) := Fintype.ofFinite (LtsRun M n)
  exact Multiset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩

/-- Every finite LTS denotation `(M_n)_{n ∈ ℕ}` satisfies the abstract system axioms
(Section 2 Definitions *Abstract Denotation* & *System* and Section 3.2). -/
theorem isAbstractSystem_ltsDenotation {Q Sym : Type*} [Finite Q] [Finite Sym] (M : NA Q Sym) :
    IsAbstractSystem (ltsDenotation M) := by
  rw [isAbstractSystem_iff]
  refine ⟨fun n w hw => length_eq_of_mem_ltsDenotation M hw, fun π π' hpref hnot hmem' => ?_⟩
  apply hnot
  unfold ltsDenotation at hmem'
  obtain ⟨r', _, hr'⟩ := Multiset.mem_map.mp hmem'
  have hle : π.length ≤ π'.length := hpref.length_le
  have htake : π'.take π.length = π := by
    obtain ⟨t, rfl⟩ := hpref
    simp
  let r : LtsRun M π.length :=
    { word := fun i => r'.word ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
      states := fun i => r'.states
        ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hle)⟩
      start_mem := r'.start_mem
      step_tr := fun i => r'.step_tr ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ }
  have hword : List.ofFn r.word = π := by
    calc
      List.ofFn r.word = (List.ofFn r'.word).take π.length := by
        apply List.ext_getElem (by simp only [List.length_ofFn, List.length_take, min_eq_left hle])
        intro k hk₁ hk₂
        simp only [r, List.getElem_ofFn, List.getElem_take]
      _ = π'.take π.length := by rw [hr']
      _ = π := htake
  have hmem := mem_ltsDenotation_of_run M r
  rwa [hword] at hmem

/-- Coordinate sum over `f ⊙ M_n` equals the sum of `f(w)_i` over all length-`n` runs of `M`. -/
theorem multisetCoordSum_map_ltsDenotation {Q Sym : Type*} [Finite Q] [Finite Sym] {d : ℕ}
    (M : NA Q Sym) (f : List Sym → (Fin d → ℕ)) (n : ℕ) (i : Fin d)
    [Fintype (LtsRun M n)] :
    multisetCoordSum ((ltsDenotation M n).map f) i =
      ∑ r : LtsRun M n, f (List.ofFn r.word) i := by
  unfold ltsDenotation
  rw [multisetCoordSum_map_finset]
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl

/-! ### DFA State-Visit Sequence and Counting Fitness Function -/

/-- Sequence of states visited by a DFA `A` starting from state `q` while reading word `w`. -/
def dfaRunStatesFrom {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) : Q_f → List Sym → List Q_f
  | q, [] => [q]
  | q, a :: w => q :: dfaRunStatesFrom A (A.tr q a) w

/-- Sequence of states `q̂ = q⁰, q¹, ..., qᵐ` visited by a DFA `A` on input `w` (Section 3.2). -/
def dfaRunStates {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) (w : List Sym) : List Q_f :=
  dfaRunStatesFrom A A.start w

@[simp]
theorem dfaRunStatesFrom_length {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) (q : Q_f)
    (w : List Sym) : (dfaRunStatesFrom A q w).length = w.length + 1 := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [dfaRunStatesFrom, ih]

@[simp]
theorem dfaRunStates_length {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) (w : List Sym) :
    (dfaRunStates A w).length = w.length + 1 :=
  dfaRunStatesFrom_length A A.start w

/-- Appending a symbol `a` appends the next DFA state `A.mtr q (w ++ [a])` to the visited state
sequence. -/
theorem dfaRunStatesFrom_append_singleton {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym)
    (q : Q_f) (w : List Sym) (a : Sym) :
    dfaRunStatesFrom A q (w ++ [a]) = dfaRunStatesFrom A q w ++ [A.mtr q (w ++ [a])] := by
  induction w generalizing q with
  | nil => simp [dfaRunStatesFrom, FLTS.mtr]
  | cons b w ih =>
    simp only [List.cons_append, dfaRunStatesFrom, FLTS.mtr, List.foldl_cons] at ih ⊢
    rw [ih]

/-- The `k`-th entry of `dfaRunStatesFrom A q w` is `A.mtr q (w.take k)`. -/
theorem dfaRunStatesFrom_getElem {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym)
    (q : Q_f) (w : List Sym) (k : ℕ) (hk : k < (dfaRunStatesFrom A q w).length) :
    (dfaRunStatesFrom A q w)[k]'hk = A.mtr q (w.take k) := by
  induction w generalizing q k with
  | nil =>
    have hk0 : k = 0 := by
      simp only [dfaRunStatesFrom, List.length_singleton] at hk
      omega
    subst hk0
    simp [dfaRunStatesFrom]
  | cons a w ih =>
    cases k with
    | zero => simp [dfaRunStatesFrom]
    | succ k =>
      simp only [dfaRunStatesFrom, List.getElem_cons_succ, List.take_succ_cons]
      rw [ih (A.tr q a) k (by simpa [dfaRunStatesFrom] using hk)]
      rfl

/-- The `k`-th entry of `dfaRunStates A w` is `A.mtr A.start (w.take k)`. -/
theorem dfaRunStates_getElem {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym)
    (w : List Sym) (k : ℕ) (hk : k < (dfaRunStates A w).length) :
    (dfaRunStates A w)[k]'hk = A.mtr A.start (w.take k) :=
  dfaRunStatesFrom_getElem A A.start w k hk

/-- The counting fitness function `f_i : Σ* → ℕ` represented by a DFA `A` (Section 3.2):
`dfaFitness A w` is the number of times an accepting state in `A.accept` is visited in
`dfaRunStates A w`. -/
noncomputable def dfaFitness {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) (w : List Sym) : ℕ :=
  let _ : DecidablePred (· ∈ A.accept) := Classical.decPred (· ∈ A.accept)
  (dfaRunStates A w).countP (fun q => decide (q ∈ A.accept))

/-- Value of `dfaFitness A []` when `A.start` is accepting. -/
theorem dfaFitness_nil_of_mem {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) (h : A.start ∈ A.accept) :
    dfaFitness A [] = 1 := by
  unfold dfaFitness dfaRunStates dfaRunStatesFrom
  simp [h]

/-- Value of `dfaFitness A []` when `A.start` is not accepting. -/
theorem dfaFitness_nil_of_notMem {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym)
    (h : A.start ∉ A.accept) :
    dfaFitness A [] = 0 := by
  unfold dfaFitness dfaRunStates dfaRunStatesFrom
  simp [h]

/-- One-step recursion for `dfaFitness A (w ++ [a])` when the reached state is accepting. -/
theorem dfaFitness_append_singleton_of_mem {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym)
    (w : List Sym) (a : Sym) (h : A.mtr A.start (w ++ [a]) ∈ A.accept) :
    dfaFitness A (w ++ [a]) = dfaFitness A w + 1 := by
  unfold dfaFitness dfaRunStates
  rw [dfaRunStatesFrom_append_singleton, List.countP_append, List.countP_singleton]
  rw [FLTS.mtr_concat_eq] at h
  simp [h]

/-- One-step recursion for `dfaFitness A (w ++ [a])` when the reached state is not accepting. -/
theorem dfaFitness_append_singleton_of_notMem {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym)
    (w : List Sym) (a : Sym) (h : A.mtr A.start (w ++ [a]) ∉ A.accept) :
    dfaFitness A (w ++ [a]) = dfaFitness A w := by
  unfold dfaFitness dfaRunStates
  rw [dfaRunStatesFrom_append_singleton, List.countP_append, List.countP_singleton]
  rw [FLTS.mtr_concat_eq] at h
  simp [h]

/-- Number of accepting states visited in `dfaRunStates A w` equals the number of indices
`k : Fin (w.length + 1)` with `A.mtr A.start (w.take k.val) ∈ A.accept`. -/
theorem dfaFitness_eq_card_fin {Q_f Sym : Type*} (A : DA.FinAcc Q_f Sym) (w : List Sym) :
    dfaFitness A w =
      let _ : DecidablePred (· ∈ A.accept) := Classical.decPred (· ∈ A.accept)
      ((Finset.univ : Finset (Fin (w.length + 1))).filter
        (fun k => A.mtr A.start (w.take k.val) ∈ A.accept)).card := by
  classical
  have hlen : (dfaRunStates A w).length = w.length + 1 := dfaRunStates_length A w
  have haux : ∀ (l : List Q_f) (p : Q_f → Prop) [DecidablePred p],
      l.countP (fun q => decide (p q)) =
        ((Finset.univ : Finset (Fin l.length)).filter (fun k => p l[k.val])).card := by
    intro l p _
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.countP_cons, ih]
      have hsplit : ((Finset.univ : Finset (Fin (xs.length + 1))).filter
          (fun k => p (x :: xs)[k.val])).card =
          (if p x then 1 else 0) +
          ((Finset.univ : Finset (Fin xs.length)).filter (fun k => p xs[k.val])).card := by
        rw [Fin.univ_succ, Finset.filter_cons]
        have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩).filter
            (fun k => p (x :: xs)[k.val])).card =
            ((Finset.univ : Finset (Fin xs.length)).filter (fun k => p xs[k.val])).card := by
          rw [Finset.filter_map, Finset.card_map]
          rfl
        by_cases hx : p x
        · simp [hx, hmap, add_comm]
        · simp [hx, hmap]
      change ((Finset.univ : Finset (Fin xs.length)).filter (fun k => p xs[k.val])).card +
          (if decide (p x) = true then 1 else 0) =
          ((Finset.univ : Finset (Fin (xs.length + 1))).filter
            (fun k => p (x :: xs)[k.val])).card
      rw [hsplit]
      by_cases hx : p x <;> simp [hx, add_comm]
  unfold dfaFitness
  rw [haux (dfaRunStates A w) (· ∈ A.accept)]
  refine Finset.card_bij (fun k _ => ⟨k.val, hlen ▸ k.isLt⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [← dfaRunStates_getElem A w k.val k.isLt]
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dfaRunStates_getElem A w k.val (hlen.symm ▸ k.isLt)]
    exact hk

/-- Fitness function `f(w) = (f_1(w), ..., f_d(w))` represented by a `d`-tuple of DFAs
(Section 3.2). -/
noncomputable def dfaTupleFitness {Sym : Type*} {d : ℕ} {Q_f : Fin d → Type*}
    (fs : ∀ i : Fin d, DA.FinAcc (Q_f i) Sym) (w : List Sym) : Fin d → ℕ :=
  fun i => dfaFitness (fs i) w

@[simp]
theorem dfaTupleFitness_apply {Sym : Type*} {d : ℕ} {Q_f : Fin d → Type*}
    (fs : ∀ i : Fin d, DA.FinAcc (Q_f i) Sym) (w : List Sym) (i : Fin d) :
    dfaTupleFitness fs w i = dfaFitness (fs i) w := by
  simp [dfaTupleFitness]

/-! ### Compatibility and Lemma 2 (`thm_rate_sat_pred`) -/

/-- Compatibility of a conditional representation `h` (a scalar arithmetic function representing `@`
subject to `Ψ`) and a fitness function `f` (Definition `defcondcomposep`): `h` conditionally
represents `@` subject to `Ψ` (in particular `IsScalarArithFunc h`), and `Ψ(f ⊙ M_n)` holds for
every finite LTS `M` (over any finite state space in universe `u`) and every `n ∈ ℕ`. -/
def IsCompatible.{u, v} {Sym : Type v} [Finite Sym] {d d' : ℕ}
    (Ψ : Multiset (Fin d → ℕ) → Prop)
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (h : (Fin d → ℕ) → (Fin d' → ℚ))
    (f : List Sym → (Fin d → ℕ)) : Prop :=
  IsConditionalRepr Ψ agg h ∧
    ∀ (Q : Type u) [Finite Q] (M : NA Q Sym) (n : ℕ),
      Ψ ((ltsDenotation M n).map f)

/-- Unfolding characterization of `IsCompatible`. -/
theorem isCompatible_iff.{u, v} {Sym : Type v} [Finite Sym] {d d' : ℕ}
    (Ψ : Multiset (Fin d → ℕ) → Prop)
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (h : (Fin d → ℕ) → (Fin d' → ℚ))
    (f : List Sym → (Fin d → ℕ)) :
    IsCompatible.{u} Ψ agg h f ↔
      IsConditionalRepr Ψ agg h ∧
        ∀ (Q : Type u) [Finite Q] (M : NA Q Sym) (n : ℕ),
          Ψ ((ltsDenotation M n).map f) :=
  Iff.rfl

/-- **Lemma 2 (`thm_rate_sat_pred`, predicate part)**: For all `n ∈ ℕ` and all finite LTSs `M` over
`DollarSym`, `Ψ_rate(rate_$ ⊙ M_n)` holds. -/
theorem psiRate_map_rateDollar_ltsDenotation.{u} (Q : Type u) [Finite Q]
    (M : NA Q DollarSym) (n : ℕ) :
    psiRate ((ltsDenotation M n).map rateDollar) := by
  rw [psiRate_iff]
  intro x hx y hy
  obtain ⟨w₁, hw₁, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨w₂, hw₂, rfl⟩ := Multiset.mem_map.mp hy
  rw [rateDollar_one, rateDollar_one,
    length_eq_of_mem_ltsDenotation M hw₁, length_eq_of_mem_ltsDenotation M hw₂]

/-- **Lemma 2 (`thm_rate_sat_pred`, compatibility form)**: `rate_$` and `h(x_1, x_2) = x_1 / x_2`
(conditionally representing `@_avg` subject to `Ψ_rate`) are compatible. -/
theorem isCompatible_rateDollar_avgRate.{u} :
    IsCompatible.{u} psiRate avgRateAgg rateRatioAgg rateDollar :=
  ⟨isConditionalRepr_avgRate, fun Q _ M n => psiRate_map_rateDollar_ltsDenotation Q M n⟩

/-- Non-compatible fitness function `f(w) = (#_$(w), #_0(w))` from Section 3.2 (measuring `$` per
`0`). -/
def rateDollarPerZero (w : List DollarSym) : Fin 2 → ℕ :=
  ![countDollar w, w.count DollarSym.zero]

/-- Section 3.2 remark: `f(w) = (#_$(w), #_0(w))` does not satisfy `Ψ_rate` on all finite LTSs,
hence is not compatible with `@_avg` via `Ψ_rate`. -/
theorem not_isCompatible_rateDollarPerZero :
    ¬ IsCompatible.{0} psiRate avgRateAgg rateRatioAgg rateDollarPerZero := by
  intro hcompat
  let M : NA Unit DollarSym :=
    { Tr := fun _ _ _ => True
      start := Set.univ }
  have hpsi := (psiRate_iff _).mp (hcompat.2 Unit M 1)
  let rZero : LtsRun M 1 := ⟨fun _ => DollarSym.zero, fun _ => (), trivial, fun _ => trivial⟩
  let rDollar : LtsRun M 1 := ⟨fun _ => DollarSym.dollar, fun _ => (), trivial, fun _ => trivial⟩
  have hmem_zero : [DollarSym.zero] ∈ ltsDenotation M 1 := by
    simpa [rZero] using mem_ltsDenotation_of_run M rZero
  have hmem_dollar : [DollarSym.dollar] ∈ ltsDenotation M 1 := by
    simpa [rDollar] using mem_ltsDenotation_of_run M rDollar
  have heq := hpsi (rateDollarPerZero [DollarSym.zero])
    (Multiset.mem_map_of_mem _ hmem_zero)
    (rateDollarPerZero [DollarSym.dollar])
    (Multiset.mem_map_of_mem _ hmem_dollar)
  simp [rateDollarPerZero] at heq

/-! ### Problem 1: Fitness Evaluation Problem -/

/-- An instance of the Fitness Evaluation Problem (Section 3.2, Problem 1 `prob_`):
a finite LTS `M`, a `d`-tuple of DFAs `fs`, an aggregate function `agg`, a predicate `Ψ`, a
scalar arithmetic representation `h`, and a proof that `h` and `f` are compatible (which includes
`IsScalarArithFunc h`). -/
structure FitnessEvaluationInstance.{u, v, w} (Sym : Type v) [Finite Sym] (d d' : ℕ) where
  /-- State space of the finite LTS. -/
  State : Type u
  /-- Finiteness of the LTS state space. -/
  finite_state : Finite State
  /-- The finite labeled transition system `M`. -/
  lts : NA State Sym
  /-- State spaces of the component DFAs `f_1, ..., f_d`. -/
  DfaState : Fin d → Type w
  /-- Finiteness of each DFA state space. -/
  finite_dfaState : ∀ i, Finite (DfaState i)
  /-- Component DFAs representing the fitness function `f = ⟨f_1, ..., f_d⟩`. -/
  dfas : ∀ i : Fin d, DA.FinAcc (DfaState i) Sym
  /-- Aggregate function `@ : M(ℕ^d) → ℚ^{d'}`. -/
  agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ)
  /-- Conditional representation predicate `Ψ ⊆ M(ℕ^d)`. -/
  pred : Set (Multiset (Fin d → ℕ))
  /-- Scalar arithmetic representation `h : ℕ^d → ℚ^{d'}`. -/
  repr : (Fin d → ℕ) → (Fin d' → ℚ)
  /-- Compatibility of `h` (representing `agg` subject to `pred`) with `dfaTupleFitness dfas`,
  including `IsScalarArithFunc repr`. -/
  compatible : IsCompatible.{u} (· ∈ pred) agg repr (dfaTupleFitness dfas)

/-- The representation `inst.repr` of a `FitnessEvaluationInstance` is a scalar arithmetic
function (`IsScalarArithFunc`). -/
theorem FitnessEvaluationInstance.isScalarArithFunc_repr.{u, v, w}
    {Sym : Type v} [Finite Sym] {d d' : ℕ}
    (inst : FitnessEvaluationInstance.{u, v, w} Sym d d') :
    IsScalarArithFunc inst.repr :=
  ((isConditionalRepr_iff _ _ _).mp inst.compatible.1).1

end Papers.arxiv_2212_12455
