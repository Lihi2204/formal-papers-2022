module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hammer, Zbyněk Křivka, "Practical
   Aspects of Membership Problem of Watson-Crick Context-free Grammars", arXiv:2209.03655,
   https://arxiv.org/abs/2209.03655, DOI: https://doi.org/10.4204/EPTCS.367.7. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03655.Pruning
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith

/-!
# State-Space Search Algorithm, Node Precedence Heuristics, and Complexity

Formalization of the state-space search algorithm from Section 4.1 (`main.tex:117-159`),
all 12 node precedence heuristics from Section 4.3 (`main.tex:209-232`) and Section 5
(`main.tex:242-256`), the theoretical `O(b^d)` BFS complexity bound from Section 4.4
(`main.tex:234-237`), and full soundness, completeness, and termination of priority-queue
state-space search with visited-set deduplication and TL-subsuming pruning on `λ`-free
WK-CFGs of Hammer and Křivka (`arXiv:2209.03655`).

## Main definitions

* `minRuleDist`, `wntaScore`, `ntaScore`: minimum non-terminal derivation distances and the
  `NTA` / `WNTA` node evaluations (`main.tex:219-220, 255-256`).
* `NodeHeuristic`, `tm1Score`, `tm2Score`, `tm3Score`, `evalNodeHeuristic`: all 12 node
  precedence heuristics (`NONE`, `NTA`, `WNTA`, `TM1`–`TM3`, and the 6 combinations,
  `main.tex:217-231`).
* `splitFirstNT`, `leftmostSuccessors`, `pickMinBy`, `searchLoop`, `stateSpaceSearch`:
  computable leftmost merged successor generation and visited-set priority-queue search
  (`main.tex:126, 145-158, 247-250`).
* `DerivesLeftmostMergedIn`, `bfsTreeLayer`, `bfsFindDepth`: exact depth-indexed BFS search
  and shortest-derivation characterization (`main.tex:123`).
* `branchingFactor`: maximum number of rules sharing a left-hand side (`main.tex:235`).

## Main results

* `wntaScore_le_derivesIn`, `nta_le_wnta`: admissibility of `WNTA` and dominance over `NTA`.
* `card_nodeHeuristic`: there are exactly 12 node precedence heuristics (`main.tex:231`).
* `stateSpaceSearch_sound`: soundness for arbitrary heuristics, pruning predicates, and fuel.
* `stateSpaceSearch_complete_of_finite_pruned`, `stateSpaceSearch_iff_mem_language_of_isLambdaFree`:
  completeness and terminating decision procedure for `λ`-free WK-CFGs under any sound pruning
  predicate implying TL and any of the 12 node precedence heuristics (`main.tex:184, 211-213`).
* `bfsFindDepth_eq_some_iff`: unpruned BFS finds the shortest leftmost merged derivation depth
  (`main.tex:123`).
* `leftmostSuccessors_length_le_branchingFactor`, `bfsTreeLayer_length_le_pow`: `O(b^d)` BFS
  tree size bound (`main.tex:235`).
* `stateSpaceSearch_nonvacuity_witness`: concrete execution on a non-trivial `λ`-free WK-CFG.
-/

public section

namespace Papers.arxiv_2209_03655

/-! ### 1. Non-terminal distances, NTA, and WNTA (`main.tex:219-220, 255-256`) -/

/-- Minimum number of rule applications required to derive a terminal WK-word from non-terminal `A`
(`main.tex:220, 256`), taking value `⊤` if `A` cannot derive any terminal WK-word. -/
noncomputable def minRuleDist {T : Type*} (G : WKCFG T) (A : G.NT) : ℕ∞ :=
  ⨅ k : ℕ, ⨅ (_ : ∃ ds : List (DSString T), G.DerivesIn k [.nonterminal A] (ds.map .terminal)),
    (k : ℕ∞)

/-- Aversion to non-terminals (`NTA`): the count of non-terminals in a WK-word (`main.tex:219`). -/
@[expose] def ntaScore {T : Type*} {N : Type*} (ω : WKWord T N) : ℕ :=
  ntCount ω

/-- Weighted aversion to non-terminals (`WNTA`): the sum of `minRuleDist G A` over all
non-terminals occurring in `ω` (`main.tex:220`). -/
noncomputable def wntaScore {T : Type*} (G : WKCFG T) : WKWord T G.NT → ℕ∞
  | [] => 0
  | .terminal _ :: rest => wntaScore G rest
  | .nonterminal A :: rest => minRuleDist G A + wntaScore G rest

@[simp] theorem wntaScore_nil {T : Type*} (G : WKCFG T) : wntaScore G [] = 0 := by rfl

@[simp] theorem wntaScore_cons_terminal {T : Type*} (G : WKCFG T) (p : DSString T)
    (ω : WKWord T G.NT) : wntaScore G (.terminal p :: ω) = wntaScore G ω := by rfl

@[simp] theorem wntaScore_cons_nonterminal {T : Type*} (G : WKCFG T) (A : G.NT)
    (ω : WKWord T G.NT) :
    wntaScore G (.nonterminal A :: ω) = minRuleDist G A + wntaScore G ω := by rfl

@[simp] theorem wntaScore_append {T : Type*} (G : WKCFG T) (u v : WKWord T G.NT) :
    wntaScore G (u ++ v) = wntaScore G u + wntaScore G v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih, add_assoc]

private theorem wntaScore_eq_ntList_foldr {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) :
    wntaScore G ω = (ntList ω).foldr (fun A acc => minRuleDist G A + acc) 0 := by
  induction ω with
  | nil => rfl
  | cons x ω ih => cases x <;> simp [ih]

@[simp] theorem wntaScore_consDS {T : Type*} (G : WKCFG T) (p : DSString T) (ω : WKWord T G.NT) :
    wntaScore G (WKCFG.consDS p ω) = wntaScore G ω := by
  rw [wntaScore_eq_ntList_foldr, wntaScore_eq_ntList_foldr, WKCFG.ntList_consDS]

@[simp] theorem wntaScore_normalizeWK {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) :
    wntaScore G (WKCFG.normalizeWK ω) = wntaScore G ω := by
  rw [wntaScore_eq_ntList_foldr, wntaScore_eq_ntList_foldr, WKCFG.ntList_normalizeWK]

/-- Every non-terminal requires at least one rule application to derive a terminal WK-word. -/
theorem one_le_minRuleDist {T : Type*} (G : WKCFG T) (A : G.NT) :
    (1 : ℕ∞) ≤ minRuleDist G A := by
  unfold minRuleDist
  apply le_iInf₂
  intro k hk
  obtain ⟨ds, hder⟩ := hk
  generalize ht : ds.map Symbol.terminal = t at hder
  cases hder with
  | refl =>
    obtain ⟨p, -, hp⟩ := List.map_eq_singleton_iff.mp ht
    cases hp
  | head _ _ =>
    exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le _))

/-- `WNTA` dominates `NTA`: `ntaScore ω ≤ wntaScore G ω`. -/
theorem nta_le_wnta {T : Type*} (G : WKCFG T) (ω : WKWord T G.NT) :
    (ntaScore ω : ℕ∞) ≤ wntaScore G ω := by
  unfold ntaScore
  induction ω with
  | nil => simp
  | cons x rest ih =>
    cases x with
    | terminal p => simpa using ih
    | nonterminal A =>
      simp only [ntCount_cons_nonterminal, Nat.cast_add, Nat.cast_one, wntaScore_cons_nonterminal]
      rw [add_comm]
      exact add_le_add (one_le_minRuleDist G A) ih

/-- **Admissibility of WNTA (`main.tex:220, 256`)**: if `ω` derives a terminal WK-word in `k`
steps, then `wntaScore G ω ≤ k`. -/
theorem wntaScore_le_derivesIn {T : Type*} {G : WKCFG T} {k : ℕ} {ω : WKWord T G.NT}
    {ds : List (DSString T)} (h : G.DerivesIn k ω (ds.map .terminal)) :
    wntaScore G ω ≤ (k : ℕ∞) := by
  induction ω generalizing k ds with
  | nil => simp
  | cons x rest ih =>
    cases x with
    | terminal p =>
      have hsplit := h.append_split (u := [.terminal p]) (v := rest)
      obtain ⟨k₁, k₂, x', y', hsum, hx', hy', hxy⟩ := hsplit
      have hxder := WKCFG.derivesIn_iff_derives.mp ⟨k₁, hx'⟩
      have hx_eq : x' = [.terminal p] :=
        (ContextFreeGrammar.derives_map_terminal_iff (g := G.cfg) (w := [p])).mp hxder
      subst hx_eq
      cases ds with
      | nil => simp at hxy
      | cons p' ds' =>
        simp only [List.map_cons, List.singleton_append, List.cons.injEq] at hxy
        obtain ⟨-, hrest_eq⟩ := hxy
        rw [← hrest_eq] at hy'
        calc
          wntaScore G (.terminal p :: rest) = wntaScore G rest := rfl
          _ ≤ (k₂ : ℕ∞) := ih hy'
          _ ≤ (k : ℕ∞) := Nat.cast_le.mpr (by omega)
    | nonterminal A =>
      have hsplit := h.append_split (u := [.nonterminal A]) (v := rest)
      obtain ⟨k₁, k₂, x', y', hsum, hx', hy', hxy⟩ := hsplit
      obtain ⟨ds₁, ds₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      have hA : minRuleDist G A ≤ (k₁ : ℕ∞) := by
        unfold minRuleDist
        exact iInf₂_le k₁ ⟨ds₁, hx'⟩
      have hrest : wntaScore G rest ≤ (k₂ : ℕ∞) := ih hy'
      calc
        wntaScore G (.nonterminal A :: rest) = minRuleDist G A + wntaScore G rest := rfl
        _ ≤ (k₁ : ℕ∞) + (k₂ : ℕ∞) := add_le_add hA hrest
        _ = (k : ℕ∞) := by rw [← Nat.cast_add, hsum]

/-! ### 2. All 12 node precedence heuristics (`main.tex:215-231`) -/

/-- The 12 node precedence heuristics evaluated in Section 4.3 (`main.tex:217-231`):
`NONE`, `NTA`, `WNTA`, `TM1`, `TM2`, `TM3`, and the 6 combinations `NTA+TM1..3`, `WNTA+TM1..3`. -/
inductive NodeHeuristic : Type
  /-- No heuristic (`NONE`): constant evaluation `0` (`main.tex:218`). -/
  | none
  /-- Aversion to non-terminals (`NTA`, `main.tex:219`). -/
  | nta
  /-- Weighted aversion to non-terminals (`WNTA`, `main.tex:220`). -/
  | wnta
  /-- Terminal matching variant 1 (`TM1`, `main.tex:223`). -/
  | tm1
  /-- Terminal matching variant 2 (`TM2`, `main.tex:224`). -/
  | tm2
  /-- Terminal matching variant 3 (`TM3`, `main.tex:225`). -/
  | tm3
  /-- Combined `NTA + TM1` (`main.tex:228`). -/
  | ntaTm1
  /-- Combined `NTA + TM2` (`main.tex:228`). -/
  | ntaTm2
  /-- Combined `NTA + TM3` (`main.tex:228`). -/
  | ntaTm3
  /-- Combined `WNTA + TM1` (`main.tex:228`). -/
  | wntaTm1
  /-- Combined `WNTA + TM2` (`main.tex:228`). -/
  | wntaTm2
  /-- Combined `WNTA + TM3` (`main.tex:228`). -/
  | wntaTm3
  deriving DecidableEq

/-- Explicit list of all 12 node precedence heuristics. -/
@[expose] def allNodeHeuristics : List NodeHeuristic :=
  [ .none, .nta, .wnta, .tm1, .tm2, .tm3,
    .ntaTm1, .ntaTm2, .ntaTm3, .wntaTm1, .wntaTm2, .wntaTm3 ]

/-- `Fintype` instance for `NodeHeuristic`. -/
instance : Fintype NodeHeuristic where
  elems := allNodeHeuristics.toFinset
  complete h := by
    cases h <;> simp [allNodeHeuristics]

/-- **Count of node precedence heuristics (`main.tex:231`)**: there are exactly 12 node
precedence heuristics in total. -/
theorem card_nodeHeuristic : Fintype.card NodeHeuristic = 12 := by
  decide

/-- Auxiliary prefix-matching score for `TM1` (`main.tex:223`): decreases by `1` for each
matching symbol from the left and stops at the first mismatch. -/
@[expose] def tm1Aux {T : Type*} [DecidableEq T] : List T → List T → ℤ
  | a :: w, b :: u => if a = b then -1 + tm1Aux w u else 0
  | _, _ => 0

/-- `TM1` heuristic (`main.tex:223`): compares upper-strand terminals (ignoring non-terminals)
against `w` from the left, decreasing evaluation by `1` per match until the first mismatch. -/
@[expose] def tm1Score {T : Type*} {N : Type*} [DecidableEq T]
    (w : List T) (ω : WKWord T N) : ℤ :=
  tm1Aux w (evalTerminal ω).1

/-- Auxiliary symbol-by-symbol score for `TM2` (`main.tex:224`): decreases by `1` on each match
and increases by `1` on each mismatch without stopping early. -/
@[expose] def tm2Aux {T : Type*} [DecidableEq T] : List T → List T → ℤ
  | a :: w, b :: u => (if a = b then -1 else 1) + tm2Aux w u
  | _, _ => 0

/-- `TM2` heuristic (`main.tex:224`): compares upper-strand terminals (ignoring non-terminals)
against `w`, rewarding matches (`-1`) and penalizing mismatches (`+1`). -/
@[expose] def tm2Score {T : Type*} {N : Type*} [DecidableEq T]
    (w : List T) (ω : WKWord T N) : ℤ :=
  tm2Aux w (evalTerminal ω).1

/-- `TM3` heuristic (`main.tex:225`): evaluates only the first item of the WK-word using prefix
matching on its upper strand, returning `0` if the first item is a non-terminal (or empty). -/
@[expose] def tm3Score {T : Type*} {N : Type*} [DecidableEq T]
    (w : List T) : WKWord T N → ℤ
  | .terminal p :: _ => tm1Aux w p.1
  | _ => 0

/-- Finite-table `WNTA` score computed from a pre-calculated non-terminal distance function
`dist : N → ℕ` (`main.tex:220, 256`). -/
@[expose] def wntaTable {T : Type*} {N : Type*} (dist : N → ℕ) (ω : WKWord T N) : ℕ :=
  (ntList ω).foldl (fun acc A => acc + dist A) 0

/-- Evaluate any of the 12 node precedence heuristics (`main.tex:217-231`); lower value means
higher priority (`main.tex:211, 248`). -/
@[expose] def evalNodeHeuristic {T : Type*} {N : Type*} [DecidableEq T]
    (dist : N → ℕ) (h : NodeHeuristic) (w : List T) (ω : WKWord T N) : ℤ :=
  match h with
  | .none => 0
  | .nta => (ntaScore ω : ℤ)
  | .wnta => (wntaTable dist ω : ℤ)
  | .tm1 => tm1Score w ω
  | .tm2 => tm2Score w ω
  | .tm3 => tm3Score w ω
  | .ntaTm1 => (ntaScore ω : ℤ) + tm1Score w ω
  | .ntaTm2 => (ntaScore ω : ℤ) + tm2Score w ω
  | .ntaTm3 => (ntaScore ω : ℤ) + tm3Score w ω
  | .wntaTm1 => (wntaTable dist ω : ℤ) + tm1Score w ω
  | .wntaTm2 => (wntaTable dist ω : ℤ) + tm2Score w ω
  | .wntaTm3 => (wntaTable dist ω : ℤ) + tm3Score w ω

/-- `NONE` always evaluates to `0` (`main.tex:218`). -/
@[simp] theorem evalNodeHeuristic_none {T : Type*} {N : Type*} [DecidableEq T]
    (dist : N → ℕ) (w : List T) (ω : WKWord T N) :
    evalNodeHeuristic dist .none w ω = 0 := rfl

private theorem tm1Aux_le_zero {T : Type*} [DecidableEq T] (w u : List T) :
    tm1Aux w u ≤ 0 := by
  induction w generalizing u with
  | nil => simp [tm1Aux]
  | cons a w ih =>
    cases u with
    | nil => simp [tm1Aux]
    | cons b u =>
      unfold tm1Aux
      split_ifs
      · have := ih u; omega
      · omega

/-- `TM1` never produces a positive score (`tm1Score w ω ≤ 0`). -/
theorem tm1Score_le_zero {T : Type*} {N : Type*} [DecidableEq T]
    (w : List T) (ω : WKWord T N) : tm1Score w ω ≤ 0 :=
  tm1Aux_le_zero w (evalTerminal ω).1

/-- `TM3` never produces a positive score (`tm3Score w ω ≤ 0`). -/
theorem tm3Score_le_zero {T : Type*} {N : Type*} [DecidableEq T]
    (w : List T) (ω : WKWord T N) : tm3Score w ω ≤ 0 := by
  cases ω with
  | nil => simp [tm3Score]
  | cons x rest =>
    cases x with
    | terminal p => exact tm1Aux_le_zero w p.1
    | nonterminal A => simp [tm3Score]

/-- `TM3` returns `0` whenever the first symbol is a non-terminal (`main.tex:225`). -/
@[simp] theorem tm3Score_cons_nonterminal {T : Type*} {N : Type*} [DecidableEq T]
    (w : List T) (A : N) (rest : WKWord T N) :
    tm3Score w (.nonterminal A :: rest) = 0 := rfl

/-! ### 3. Computable leftmost merged successors and priority-queue search (`main.tex:117-159`) -/

/-- Split a WK-word at its leftmost non-terminal, returning `(leadingTerminals, A, suffix)` or
`none` if the word is purely terminal (`main.tex:126`). -/
@[expose] def splitFirstNT {T : Type*} {N : Type*} :
    WKWord T N → Option (List (DSString T) × N × WKWord T N)
  | [] => none
  | .nonterminal A :: rest => some ([], A, rest)
  | .terminal p :: rest =>
    match splitFirstNT rest with
    | none => none
    | some (ts, A, q) => some (p :: ts, A, q)

/-- `splitFirstNT ω = none` iff `ω` is a terminal WK-word. -/
theorem splitFirstNT_eq_none_iff {T : Type*} {N : Type*} (ω : WKWord T N) :
    splitFirstNT ω = none ↔ isTerminalWord ω := by
  induction ω with
  | nil => simp [splitFirstNT, isTerminalWord_nil]
  | cons x rest ih =>
    cases x with
    | nonterminal A => simp [splitFirstNT]
    | terminal p =>
      simp only [splitFirstNT, isTerminalWord_cons_terminal]
      cases h : splitFirstNT rest with
      | none => exact ⟨fun _ => ih.mp h, fun _ => rfl⟩
      | some v =>
        simp only [Option.some_ne_none, false_iff]
        intro hterm
        rw [ih.mpr hterm] at h
        cases h

/-- `splitFirstNT ω = some (ts, A, q)` iff `ω = ts.map .terminal ++ [.nonterminal A] ++ q`. -/
theorem splitFirstNT_eq_some_iff {T : Type*} {N : Type*} {ω : WKWord T N}
    {ts : List (DSString T)} {A : N} {q : WKWord T N} :
    splitFirstNT ω = some (ts, A, q) ↔
      ω = ts.map .terminal ++ [.nonterminal A] ++ q := by
  induction ω generalizing ts A q with
  | nil =>
    simp only [splitFirstNT, reduceCtorEq, false_iff]
    intro h
    have := congrArg List.length h
    simp at this
  | cons x rest ih =>
    cases x with
    | nonterminal B =>
      simp only [splitFirstNT, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        simp
      · intro h
        cases ts with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at h
          exact ⟨rfl, h.1, h.2⟩
        | cons p ts' =>
          simp at h
    | terminal p =>
      simp only [splitFirstNT]
      constructor
      · intro h
        cases hrest : splitFirstNT rest with
        | none => rw [hrest] at h; cases h
        | some v =>
          rcases v with ⟨ts', B, q'⟩
          rw [hrest] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := ih.mp hrest
          simp [this]
      · intro h
        cases ts with
        | nil => simp at h
        | cons p' ts' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq,
            Symbol.terminal.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          rw [ih.mpr hrest]

/-- Generate all leftmost merged successors of `ω` using rule list `rules` (`main.tex:126, 145`). -/
@[expose] def leftmostSuccessors {T : Type*} {N : Type*} [DecidableEq N]
    (rules : List (ContextFreeRule (DSString T) N)) (ω : WKWord T N) : List (WKWord T N) :=
  match splitFirstNT ω with
  | none => []
  | some (ts, A, q) =>
    (rules.filter (fun r => decide (r.input = A))).map fun r =>
      WKCFG.normalizeWK (ts.map .terminal ++ r.output ++ q)

/-- Exact correspondence between `leftmostSuccessors` and `WKCFG.ProducesLeftmostMerged`. -/
theorem mem_leftmostSuccessors_iff {T : Type*} (G : WKCFG T) [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {ω ω' : WKWord T G.NT} :
    ω' ∈ leftmostSuccessors rules ω ↔ G.ProducesLeftmostMerged ω ω' := by
  unfold leftmostSuccessors
  rw [WKCFG.producesLeftmostMerged_iff]
  cases hsp : splitFirstNT ω with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨v', hpl, -⟩
    rw [WKCFG.producesLeftmost_iff] at hpl
    obtain ⟨ts, r, q, -, hω, -⟩ := hpl
    have hsome := (splitFirstNT_eq_some_iff (ω := ω)).mpr hω
    rw [hsp] at hsome
    cases hsome
  | some val =>
    rcases val with ⟨ts, A, q⟩
    have hω := splitFirstNT_eq_some_iff.mp hsp
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨r, ⟨hr, rfl⟩, rfl⟩
      refine ⟨ts.map .terminal ++ r.output ++ q, ?_, rfl⟩
      rw [WKCFG.producesLeftmost_iff]
      exact ⟨ts, r, q, (hrules r).mp hr, hω, rfl⟩
    · rintro ⟨v', hpl, rfl⟩
      rw [WKCFG.producesLeftmost_iff] at hpl
      obtain ⟨ts', r, q', hr, hω', rfl⟩ := hpl
      have hsome' := (splitFirstNT_eq_some_iff (ω := ω)).mpr hω'
      rw [hsp] at hsome'
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome'
      obtain ⟨rfl, hA, rfl⟩ := hsome'
      exact ⟨r, ⟨(hrules r).mpr hr, hA.symm⟩, rfl⟩

/-- Pop a minimum-evaluation element from a non-empty open list (`main.tex:247-248`); ties are
broken in favor of the earlier element, so `eval = fun _ => 0` yields FIFO BFS order. -/
@[expose] def pickMinBy {α : Type*} (eval : α → ℤ) : α → List α → α × List α
  | best, [] => (best, [])
  | best, x :: xs =>
    if eval x < eval best then
      let p := pickMinBy eval x xs
      (p.1, best :: p.2)
    else
      let p := pickMinBy eval best xs
      (p.1, x :: p.2)

/-- `pickMinBy` returns a permutation of the input non-empty list. -/
theorem pickMinBy_perm {α : Type*} (eval : α → ℤ) (a : α) (xs : List α) :
    ((pickMinBy eval a xs).1 :: (pickMinBy eval a xs).2).Perm (a :: xs) := by
  induction xs generalizing a with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold pickMinBy
    split_ifs
    · have hp := ih x
      exact (List.Perm.swap a _ _).trans (hp.cons a)
    · have hp := ih a
      exact (List.Perm.swap x _ _).trans ((hp.cons x).trans (List.Perm.swap a x xs))

/-- The element popped by `pickMinBy` minimizes `eval` over the entire open list. -/
theorem pickMinBy_le {α : Type*} (eval : α → ℤ) (a : α) (xs : List α) :
    ∀ y ∈ a :: xs, eval (pickMinBy eval a xs).1 ≤ eval y := by
  induction xs generalizing a with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact le_rfl
  | cons x xs ih =>
    intro y hy
    unfold pickMinBy
    split_ifs with hlt
    · rcases List.mem_cons.mp hy with hy_eq | hy'
      · rw [hy_eq]
        exact le_trans (ih x x List.mem_cons_self) (le_of_lt hlt)
      · exact ih x y hy'
    · rcases List.mem_cons.mp hy with hy_eq | hy'
      · rw [hy_eq]
        exact ih a a List.mem_cons_self
      · rcases List.mem_cons.mp hy' with hy_eq | hy''
        · rw [hy_eq]
          exact le_trans (ih a a List.mem_cons_self) (not_lt.mp hlt)
        · exact ih a y (List.mem_cons_of_mem a hy'')

/-- With the empty heuristic `NONE` (`eval = 0`), `pickMinBy` pops the exact FIFO head. -/
theorem pickMinBy_const_zero {α : Type*} (a : α) (xs : List α) :
    pickMinBy (fun _ => (0 : ℤ)) a xs = (a, xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [pickMinBy, ih]

/-- Fuel-bounded visited-set priority-queue state-space search loop (`main.tex:117-159, 247-250`).
Parameters:
* `rules`: list of grammar rules,
* `accept`: Boolean acceptance predicate (`G.isAcceptingBool w`),
* `keep`: Boolean pruning predicate (conjunction of active pruning heuristics),
* `eval`: integer node precedence evaluation (lower value = higher priority),
* `fuel`: step bound,
* `openList`: open priority queue,
* `visited`: set (list) of already-generated nodes. -/
@[expose] def searchLoop {T : Type*} {N : Type*} [DecidableEq T] [DecidableEq N]
    (rules : List (ContextFreeRule (DSString T) N))
    (accept : WKWord T N → Bool)
    (keep : WKWord T N → Bool)
    (eval : WKWord T N → ℤ) :
    ℕ → List (WKWord T N) → List (WKWord T N) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | fuel + 1, x :: xs, visited =>
    let popped := pickMinBy eval x xs
    if accept popped.1 then
      true
    else
      let succs := leftmostSuccessors rules popped.1
      let fresh := (succs.filter (fun s => keep s && !visited.contains s)).dedup
      searchLoop rules accept keep eval fuel (popped.2 ++ fresh) (visited ++ fresh)

/-- Top-level visited-set priority-queue state-space search for WK-CFG membership
(`main.tex:117-159, 242-251`). -/
@[expose] def stateSpaceSearch {T : Type*} {N : Type*} [DecidableEq T] [DecidableEq N]
    (rules : List (ContextFreeRule (DSString T) N))
    (initial : N)
    (accept : WKWord T N → Bool)
    (keep : WKWord T N → Bool)
    (eval : WKWord T N → ℤ)
    (fuel : ℕ) : Bool :=
  let start : WKWord T N := [.nonterminal initial]
  if keep start then
    searchLoop rules accept keep eval fuel [start] [start]
  else
    false

private theorem searchLoop_sound_aux {T : Type*} {G : WKCFG T}
    [DecidableEq T] [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {accept keep : WKWord T G.NT → Bool} {eval : WKWord T G.NT → ℤ}
    {fuel : ℕ} {openList visited : List (WKWord T G.NT)}
    (hreach : ∀ ω ∈ openList, G.DerivesLeftmostMerged [.nonterminal G.initial] ω)
    (htrue : searchLoop rules accept keep eval fuel openList visited = true) :
    ∃ ω, G.DerivesLeftmostMerged [.nonterminal G.initial] ω ∧ accept ω = true := by
  induction fuel generalizing openList visited with
  | zero => simp [searchLoop] at htrue
  | succ fuel ih =>
    cases openList with
    | nil => simp [searchLoop] at htrue
    | cons x xs =>
      simp only [searchLoop] at htrue
      set popped := pickMinBy eval x xs
      have hperm := pickMinBy_perm eval x xs
      have hpop_mem : popped.1 ∈ x :: xs := hperm.subset List.mem_cons_self
      have hpop_reach : G.DerivesLeftmostMerged [.nonterminal G.initial] popped.1 :=
        hreach popped.1 hpop_mem
      split_ifs at htrue with hacc
      · exact ⟨popped.1, hpop_reach, hacc⟩
      · apply ih _ htrue
        intro ω hω
        rcases List.mem_append.mp hω with hrest | hfresh
        · exact hreach ω (hperm.subset (List.mem_cons_of_mem _ hrest))
        · rw [List.mem_dedup, List.mem_filter] at hfresh
          have hstep := (mem_leftmostSuccessors_iff G hrules).mp hfresh.1
          exact hpop_reach.tail hstep

/-- **Soundness of state-space search (`main.tex:117-159`)**: for ANY node precedence heuristic
`eval`, ANY pruning function `keep`, and ANY fuel budget, whenever `stateSpaceSearch` returns
`true` with `G.isAcceptingBool w`, we have `w ∈ G.language`. -/
theorem stateSpaceSearch_sound {T : Type*} (G : WKCFG T)
    [DecidableEq T] [DecidableEq G.NT] [DecidableRel G.rho]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {keep : WKWord T G.NT → Bool} {eval : WKWord T G.NT → ℤ} {fuel : ℕ} {w : List T}
    (htrue : stateSpaceSearch rules G.initial (G.isAcceptingBool w) keep eval fuel = true) :
    w ∈ G.language := by
  unfold stateSpaceSearch at htrue
  dsimp only at htrue
  split_ifs at htrue with hkeep
  · obtain ⟨ω, hreach, hacc⟩ :=
      searchLoop_sound_aux hrules (fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact .refl) htrue
    exact G.mem_language_iff_exists_leftmostMerged_accepting.mpr
      ⟨ω, hreach, G.isAcceptingBool_eq_true_iff.mp hacc⟩

private theorem length_le_card_of_nodup_subset {α : Type*} {l : List α} {S : Finset α}
    (hnodup : l.Nodup) (hsub : ∀ x ∈ l, x ∈ S) : l.length ≤ S.card := by
  classical
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  exact Finset.card_le_card fun x hx => hsub x (List.mem_toFinset.mp hx)

private theorem length_le_length_of_nodup_subset {α : Type*} {l₁ l₂ : List α}
    (hnodup : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  have h1 : l₁.toFinset.card = l₁.length := List.toFinset_card_of_nodup hnodup
  have h2 : l₂.toFinset.card ≤ l₂.length := List.toFinset_card_le l₂
  have hsub' : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  calc
    l₁.length = l₁.toFinset.card := h1.symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card hsub'
    _ ≤ l₂.length := h2

private theorem searchLoop_complete_aux {T : Type*} {G : WKCFG T}
    [DecidableEq T] [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {accept keep : WKWord T G.NT → Bool} {eval : WKWord T G.NT → ℤ}
    {S : Finset (WKWord T G.NT)}
    (hS : ∀ ω, WKCFG.IsNormalized ω → keep ω = true → ω ∈ S) :
    ∀ (fuel : ℕ) (openList visited : List (WKWord T G.NT)),
      openList.Nodup →
      visited.Nodup →
      (∀ x ∈ openList, x ∈ visited) →
      (∀ x ∈ visited, WKCFG.IsNormalized x ∧ keep x = true) →
      (∀ x ∈ visited, x ∉ openList → accept x = false) →
      (∀ x ∈ visited, x ∉ openList → ∀ y, G.ProducesLeftmostMerged x y → keep y = true →
        y ∈ visited) →
      S.card ≤ fuel + (visited.length - openList.length) →
      searchLoop rules accept keep eval fuel openList visited = false →
      ∃ vis' : List (WKWord T G.NT), (∀ x ∈ visited, x ∈ vis') ∧
        (∀ x ∈ vis', accept x = false) ∧
        (∀ x ∈ vis', ∀ y, G.ProducesLeftmostMerged x y → keep y = true → y ∈ vis') := by
  intro fuel
  induction fuel with
  | zero =>
    intro openList visited hndO hndV hOsubV hVnorm hVnoacc hVclosed hfuel hfalse
    cases openList with
    | nil =>
      refine ⟨visited, fun _ h => h, fun x hx => hVnoacc x hx (by simp),
        fun x hx y hstep hky => hVclosed x hx (by simp) y hstep hky⟩
    | cons x xs =>
      have hVle : visited.length ≤ S.card :=
        length_le_card_of_nodup_subset hndV fun y hy => hS y (hVnorm y hy).1 (hVnorm y hy).2
      have hOle : (x :: xs).length ≤ visited.length :=
        length_le_length_of_nodup_subset hndO hOsubV
      simp only [List.length_cons] at hOle hfuel
      omega
  | succ fuel ih =>
    intro openList visited hndO hndV hOsubV hVnorm hVnoacc hVclosed hfuel hfalse
    cases openList with
    | nil =>
      refine ⟨visited, fun _ h => h, fun x hx => hVnoacc x hx (by simp),
        fun x hx y hstep hky => hVclosed x hx (by simp) y hstep hky⟩
    | cons x xs =>
      simp only [searchLoop] at hfalse
      set popped := pickMinBy eval x xs
      have hperm : (popped.1 :: popped.2).Perm (x :: xs) := pickMinBy_perm eval x xs
      have hnd_pop : (popped.1 :: popped.2).Nodup := hperm.nodup_iff.mpr hndO
      obtain ⟨hpop_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd_pop
      have hpop_in_O : popped.1 ∈ x :: xs := hperm.subset List.mem_cons_self
      have hpop_in_V : popped.1 ∈ visited := hOsubV popped.1 hpop_in_O
      split_ifs at hfalse with hacc
      have hacc_false : accept popped.1 = false := Bool.eq_false_iff.mpr hacc
      set succs := leftmostSuccessors rules popped.1
      set fresh := (succs.filter (fun s => keep s && !visited.contains s)).dedup
      have hfresh_mem : ∀ s, s ∈ fresh ↔
          G.ProducesLeftmostMerged popped.1 s ∧ keep s = true ∧ s ∉ visited := by
        intro s
        simp only [fresh, succs, List.mem_dedup, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
          mem_leftmostSuccessors_iff G hrules]
      have hnd_fresh : fresh.Nodup := List.nodup_dedup _
      have hdisj_VF : ∀ s ∈ visited, s ∉ fresh := fun s hs hf =>
        ((hfresh_mem s).mp hf).2.2 hs
      have hdisj_RF : ∀ s ∈ popped.2, s ∉ fresh := fun s hs hf =>
        hdisj_VF s (hOsubV s (hperm.subset (List.mem_cons_of_mem _ hs))) hf
      have hndO' : (popped.2 ++ fresh).Nodup :=
        List.nodup_append.mpr ⟨hnd_rest, hnd_fresh, fun a ha b hb hab =>
          hdisj_RF a ha (hab ▸ hb)⟩
      have hndV' : (visited ++ fresh).Nodup :=
        List.nodup_append.mpr ⟨hndV, hnd_fresh, fun a ha b hb hab =>
          hdisj_VF a ha (hab ▸ hb)⟩
      have hOsubV' : ∀ z ∈ popped.2 ++ fresh, z ∈ visited ++ fresh := by
        intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact List.mem_append_left _ (hOsubV z (hperm.subset (List.mem_cons_of_mem _ h1)))
        · exact List.mem_append_right _ h2
      have hVnorm' : ∀ z ∈ visited ++ fresh, WKCFG.IsNormalized z ∧ keep z = true := by
        intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hVnorm z h1
        · obtain ⟨hstep, hk, -⟩ := (hfresh_mem z).mp h2
          rw [WKCFG.producesLeftmostMerged_iff] at hstep
          obtain ⟨v', -, rfl⟩ := hstep
          exact ⟨WKCFG.normalizeWK_isNormalized v', hk⟩
      have hVnoacc' : ∀ z ∈ visited ++ fresh, z ∉ popped.2 ++ fresh → accept z = false := by
        intro z hz hnot
        have hnotR : z ∉ popped.2 := fun h => hnot (List.mem_append_left _ h)
        have hnotF : z ∉ fresh := fun h => hnot (List.mem_append_right _ h)
        rcases List.mem_append.mp hz with h1 | h2
        · by_cases heq : z = popped.1
          · exact heq ▸ hacc_false
          · apply hVnoacc z h1
            intro hmemO
            rcases List.mem_cons.mp (hperm.symm.subset hmemO) with rfl | hmemR
            · exact heq rfl
            · exact hnotR hmemR
        · exact absurd h2 hnotF
      have hVclosed' : ∀ z ∈ visited ++ fresh, z ∉ popped.2 ++ fresh →
          ∀ y, G.ProducesLeftmostMerged z y → keep y = true → y ∈ visited ++ fresh := by
        intro z hz hnot y hstep hky
        have hnotR : z ∉ popped.2 := fun h => hnot (List.mem_append_left _ h)
        have hnotF : z ∉ fresh := fun h => hnot (List.mem_append_right _ h)
        rcases List.mem_append.mp hz with h1 | h2
        · by_cases heq : z = popped.1
          · subst heq
            by_cases hyV : y ∈ visited
            · exact List.mem_append_left _ hyV
            · exact List.mem_append_right _ ((hfresh_mem y).mpr ⟨hstep, hky, hyV⟩)
          · have hznotO : z ∉ x :: xs := by
              intro hmemO
              rcases List.mem_cons.mp (hperm.symm.subset hmemO) with rfl | hmemR
              · exact heq rfl
              · exact hnotR hmemR
            exact List.mem_append_left _ (hVclosed z h1 hznotO y hstep hky)
        · exact absurd h2 hnotF
      have hfuel' : S.card ≤
          fuel + ((visited ++ fresh).length - (popped.2 ++ fresh).length) := by
        have hlen_perm : (popped.1 :: popped.2).length = (x :: xs).length := hperm.length_eq
        have hOle : (x :: xs).length ≤ visited.length :=
          length_le_length_of_nodup_subset hndO hOsubV
        simp only [List.length_cons, List.length_append] at hlen_perm hOle hfuel ⊢
        omega
      obtain ⟨vis', hsub', hnoacc', hclosed'⟩ :=
        ih (popped.2 ++ fresh) (visited ++ fresh) hndO' hndV' hOsubV' hVnorm' hVnoacc'
          hVclosed' hfuel' hfalse
      exact ⟨vis', fun z hz => hsub' z (List.mem_append_left _ hz), hnoacc', hclosed'⟩

/-- **Completeness of visited-set priority-queue search on any finite pruned state space**:
if `keep` preserves all states along accepting derivations, and the set of normalized `keep`-passing
states is contained in a finite set `S`, then with fuel `≥ S.card` the search finds `w ∈ G.language`
regardless of which node precedence heuristic `eval` is chosen (`main.tex:184, 211-213`). -/
theorem stateSpaceSearch_complete_of_finite_pruned {T : Type*} (G : WKCFG T)
    [DecidableEq T] [DecidableEq G.NT] [DecidableRel G.rho]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {keep : WKWord T G.NT → Bool} {eval : WKWord T G.NT → ℤ} {w : List T}
    {S : Finset (WKWord T G.NT)}
    (hS : ∀ ω, WKCFG.IsNormalized ω → keep ω = true → ω ∈ S)
    (hkeep_sound : ∀ ω w₂, G.DerivesDS ω (w, w₂) → inWKDomain G.rho (w, w₂) → keep ω = true)
    {fuel : ℕ} (hfuel : S.card ≤ fuel)
    (hw : w ∈ G.language) :
    stateSpaceSearch rules G.initial (G.isAcceptingBool w) keep eval fuel = true := by
  obtain ⟨ω_acc, hreach, hacc⟩ := G.mem_language_iff_exists_leftmostMerged_accepting.mp hw
  have hacc_props := WKCFG.isAccepting_iff.mp hacc
  obtain ⟨ds, hds⟩ := (isTerminalWord_iff_exists_map ω_acc).mp hacc_props.1
  have hacc_derDS : G.DerivesDS ω_acc (w, (evalTerminal ω_acc).2) := by
    have hfl : flattenDS ds = (w, (evalTerminal ω_acc).2) := by
      rw [← evalTerminal_map_terminal (N := G.NT) ds, ← hds]
      exact Prod.ext hacc_props.2.2 rfl
    exact WKCFG.derivesDS_iff.mpr ⟨ds, hds ▸ .refl _, hfl⟩
  have hacc_dom : inWKDomain G.rho (w, (evalTerminal ω_acc).2) := by
    have : (w, (evalTerminal ω_acc).2) = evalTerminal ω_acc := Prod.ext hacc_props.2.2.symm rfl
    rw [this]
    exact hacc_props.2.1
  have hstart_derDS : G.DerivesDS [.nonterminal G.initial] (w, (evalTerminal ω_acc).2) :=
    WKCFG.derivesDS_of_derivesLeftmostMerged hreach hacc_derDS
  have hkeep_start : keep [.nonterminal G.initial] = true :=
    hkeep_sound _ _ hstart_derDS hacc_dom
  unfold stateSpaceSearch
  simp only [hkeep_start, ↓reduceIte]
  by_contra hne
  have hfalse : searchLoop rules (G.isAcceptingBool w) keep eval fuel
      [[.nonterminal G.initial]] [[.nonterminal G.initial]] = false :=
    Bool.eq_false_iff.mpr hne
  have hstart_norm : WKCFG.IsNormalized ([.nonterminal G.initial] : WKWord T G.NT) :=
    .nonterminal G.initial .nil
  obtain ⟨vis', hstart_in, hnoacc, hclosed⟩ :=
    searchLoop_complete_aux hrules hS fuel [[.nonterminal G.initial]] [[.nonterminal G.initial]]
      (List.nodup_singleton _) (List.nodup_singleton _) (fun _ h => h)
      (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact ⟨hstart_norm, hkeep_start⟩)
      (fun x hx hnot => absurd hx hnot)
      (fun x hx hnot => absurd hx hnot)
      (by simpa using hfuel)
      hfalse
  -- Walk along the derivation path `[S] ⇒*_lm ω_acc`: every intermediate state derives `(w, w₂)`
  -- and therefore passes `keep`, so every intermediate state belongs to `vis'`.
  have hpath_in : ∀ u, G.DerivesLeftmostMerged u ω_acc → u ∈ vis' → ω_acc ∈ vis' := by
    intro u hpath hu
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact hu
    | head hstep hrest ih =>
      apply ih
      have hv_der : G.DerivesDS _ (w, (evalTerminal ω_acc).2) :=
        WKCFG.derivesDS_of_derivesLeftmostMerged hrest hacc_derDS
      exact hclosed _ hu _ hstep (hkeep_sound _ _ hv_der hacc_dom)
  have hacc_in : ω_acc ∈ vis' := hpath_in _ hreach (hstart_in _ List.mem_cons_self)
  have hacc_false := hnoacc ω_acc hacc_in
  have hacc_true := G.isAcceptingBool_eq_true_iff.mpr hacc
  rw [hacc_true] at hacc_false
  cases hacc_false

/-- **Termination and exact decision procedure for `λ`-free WK-CFGs (`main.tex:184, 211-213`)**:
for any finite-alphabet, `λ`-free WK-CFG `G`, any sound pruning predicate `keep` implying `TL`
(for example TL alone, or the conjunction of all five heuristics SL+TL+WS+RL+RE), and ANY node
precedence heuristic `eval` (including all 12 heuristics from Section 4.3), there exists an
explicit finite step bound `B` such that `stateSpaceSearch` decides `w ∈ G.language` cleanly
for every `fuel ≥ B`. -/
theorem stateSpaceSearch_iff_mem_language_of_isLambdaFree {T : Type*} (G : WKCFG T)
    [Finite T] [Finite G.NT] [DecidableEq T] [DecidableEq G.NT] [DecidableRel G.rho]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    (hlf : G.IsLambdaFree)
    {keep : WKWord T G.NT → Bool} {w : List T}
    (hkeep_sound : ∀ ω w₂, G.DerivesDS ω (w, w₂) → inWKDomain G.rho (w, w₂) → keep ω = true)
    (hkeep_tl : ∀ ω, keep ω = true → passesTL G w ω) :
    ∃ B : ℕ, ∀ (eval : WKWord T G.NT → ℤ) (fuel : ℕ), B ≤ fuel →
      (stateSpaceSearch rules G.initial (G.isAcceptingBool w) keep eval fuel = true ↔
        w ∈ G.language) := by
  have hfin := finite_normalized_passesTL_of_isLambdaFree G hlf w
  refine ⟨hfin.toFinset.card, fun eval fuel hfuel => ?_⟩
  constructor
  · exact stateSpaceSearch_sound G hrules
  · intro hw
    exact stateSpaceSearch_complete_of_finite_pruned G hrules
      (S := hfin.toFinset)
      (fun ω hnorm hk => hfin.mem_toFinset.mpr ⟨hnorm, hkeep_tl ω hk⟩)
      hkeep_sound hfuel hw

/-! ### 4. Unpruned BFS shortest-derivation optimality and `O(b^d)` (`main.tex:123, 234-237`) -/

/-- Exact `d`-step leftmost merged derivation relation (`u ⇒_lm^d v`). -/
inductive WKCFG.DerivesLeftmostMergedIn {T : Type*} (G : WKCFG T) :
    ℕ → WKWord T G.NT → WKWord T G.NT → Prop
  | refl (u : WKWord T G.NT) : DerivesLeftmostMergedIn G 0 u u
  | tail {d : ℕ} {u v w : WKWord T G.NT} :
      DerivesLeftmostMergedIn G d u v → G.ProducesLeftmostMerged v w →
      DerivesLeftmostMergedIn G (d + 1) u w

/-- `∃ d, G.DerivesLeftmostMergedIn d u v ↔ G.DerivesLeftmostMerged u v`. -/
theorem derivesLeftmostMergedIn_iff {T : Type*} {G : WKCFG T} {u v : WKWord T G.NT} :
    (∃ d, G.DerivesLeftmostMergedIn d u v) ↔ G.DerivesLeftmostMerged u v := by
  constructor
  · rintro ⟨d, h⟩
    induction h with
    | refl _ => exact .refl
    | tail _ hp ih => exact ih.tail hp
  · intro h
    induction h with
    | refl => exact ⟨0, .refl _⟩
    | tail _ hp ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d + 1, .tail hd hp⟩

/-- The list of all nodes at depth `d` of the unpruned leftmost merged BFS tree (`main.tex:235`). -/
@[expose] def bfsTreeLayer {T : Type*} {N : Type*} [DecidableEq N]
    (rules : List (ContextFreeRule (DSString T) N)) (initial : N) :
    ℕ → List (WKWord T N)
  | 0 => [[.nonterminal initial]]
  | d + 1 => (bfsTreeLayer rules initial d).flatMap (leftmostSuccessors rules)

/-- Exact characterization of `bfsTreeLayer`: membership at depth `d` equals `d`-step leftmost
merged reachability from `[S]`. -/
theorem mem_bfsTreeLayer_iff {T : Type*} (G : WKCFG T) [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    (d : ℕ) (ω : WKWord T G.NT) :
    ω ∈ bfsTreeLayer rules G.initial d ↔
      G.DerivesLeftmostMergedIn d [.nonterminal G.initial] ω := by
  induction d generalizing ω with
  | zero =>
    simp only [bfsTreeLayer, List.mem_singleton]
    constructor
    · rintro rfl; exact .refl _
    · intro h; cases h; rfl
  | succ d ih =>
    simp only [bfsTreeLayer, List.mem_flatMap, ih, mem_leftmostSuccessors_iff G hrules]
    constructor
    · rintro ⟨v, hv, hstep⟩
      exact .tail hv hstep
    · intro h
      cases h with
      | tail hv hstep => exact ⟨_, hv, hstep⟩

/-- Depth-by-depth BFS search returning the first depth `d < fuel` containing an accepting node
(`main.tex:123`). -/
@[expose] def bfsFindDepthFrom {T : Type*} {N : Type*} [DecidableEq N]
    (rules : List (ContextFreeRule (DSString T) N))
    (accept : WKWord T N → Bool) :
    ℕ → ℕ → List (WKWord T N) → Option ℕ
  | 0, _, _ => none
  | fuel + 1, d, layer =>
    if layer.any accept then
      some d
    else
      bfsFindDepthFrom rules accept fuel (d + 1) (layer.flatMap (leftmostSuccessors rules))

/-- Top-level BFS depth finder starting at depth `0` from `[initial]`. -/
@[expose] def bfsFindDepth {T : Type*} {N : Type*} [DecidableEq N]
    (rules : List (ContextFreeRule (DSString T) N))
    (initial : N) (accept : WKWord T N → Bool) (fuel : ℕ) : Option ℕ :=
  bfsFindDepthFrom rules accept fuel 0 [[.nonterminal initial]]

private theorem bfsFindDepthFrom_eq_some_iff {T : Type*} {G : WKCFG T} [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {accept : WKWord T G.NT → Bool} :
    ∀ (fuel d₀ d : ℕ),
      bfsFindDepthFrom rules accept fuel d₀ (bfsTreeLayer rules G.initial d₀) = some d ↔
        d₀ ≤ d ∧ d < d₀ + fuel ∧
        (∃ ω, G.DerivesLeftmostMergedIn d [.nonterminal G.initial] ω ∧ accept ω = true) ∧
        (∀ d', d₀ ≤ d' → d' < d →
          ∀ ω, G.DerivesLeftmostMergedIn d' [.nonterminal G.initial] ω → accept ω = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d₀ d
    simp only [bfsFindDepthFrom, reduceCtorEq, false_iff]
    intro h
    omega
  | succ fuel ih =>
    intro d₀ d
    unfold bfsFindDepthFrom
    split_ifs with hany
    · rw [List.any_eq_true] at hany
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨le_rfl, by omega, ?_, fun d' h1 h2 => by omega⟩
        obtain ⟨ω, hmem, hacc⟩ := hany
        exact ⟨ω, (mem_bfsTreeLayer_iff G hrules d₀ ω).mp hmem, hacc⟩
      · rintro ⟨hle, -, -, hmin⟩
        by_contra hne
        have hlt : d₀ < d := lt_of_le_of_ne hle hne
        obtain ⟨ω, hmem, hacc⟩ := hany
        have hfalse := hmin d₀ le_rfl hlt ω ((mem_bfsTreeLayer_iff G hrules d₀ ω).mp hmem)
        rw [hacc] at hfalse
        cases hfalse
    · have hnone : ∀ ω, G.DerivesLeftmostMergedIn d₀ [.nonterminal G.initial] ω →
          accept ω = false := by
        intro ω hder
        by_contra hne
        have htrue : accept ω = true := Bool.eq_true_of_not_eq_false hne
        exact hany (List.any_eq_true.mpr ⟨ω, (mem_bfsTreeLayer_iff G hrules d₀ ω).mpr hder, htrue⟩)
      have hnext : (bfsTreeLayer rules G.initial d₀).flatMap (leftmostSuccessors rules) =
          bfsTreeLayer rules G.initial (d₀ + 1) := rfl
      rw [hnext, ih (d₀ + 1) d]
      constructor
      · rintro ⟨hle, hlt, hex, hmin⟩
        refine ⟨by omega, by omega, hex, fun d' h1 h2 ω hder => ?_⟩
        by_cases heq : d' = d₀
        · exact hnone ω (heq ▸ hder)
        · exact hmin d' (by omega) h2 ω hder
      · rintro ⟨hle, hlt, hex, hmin⟩
        have hne : d ≠ d₀ := by
          rintro rfl
          obtain ⟨ω, hder, hacc⟩ := hex
          have hf := hnone ω hder
          rw [hacc] at hf
          cases hf
        exact ⟨by omega, by omega, hex, fun d' h1 h2 => hmin d' (by omega) h2⟩

/-- **BFS shortest-derivation optimality (`main.tex:123`)**: `bfsFindDepth` returns `some d` iff
`d < fuel` is the exact minimum leftmost merged derivation depth of an accepting state for `w`. -/
theorem bfsFindDepth_eq_some_iff {T : Type*} (G : WKCFG T)
    [DecidableEq T] [DecidableEq G.NT] [DecidableRel G.rho]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    {w : List T} {fuel d : ℕ} :
    bfsFindDepth rules G.initial (G.isAcceptingBool w) fuel = some d ↔
      d < fuel ∧
      (∃ ω, G.DerivesLeftmostMergedIn d [.nonterminal G.initial] ω ∧ G.IsAccepting w ω) ∧
      (∀ d' < d, ∀ ω, G.DerivesLeftmostMergedIn d' [.nonterminal G.initial] ω →
        ¬ G.IsAccepting w ω) := by
  have h := bfsFindDepthFrom_eq_some_iff hrules (accept := G.isAcceptingBool w) fuel 0 d
  change bfsFindDepth rules G.initial (G.isAcceptingBool w) fuel = some d ↔ _ at h
  rw [h]
  simp only [Nat.zero_le, zero_add, true_and, true_implies, Bool.eq_false_iff, ne_eq,
    G.isAcceptingBool_eq_true_iff]

/-- The branching factor `b` of a WK-CFG (`main.tex:235`): the maximum number of rules sharing
the same non-terminal on the left-hand side. -/
@[expose] def branchingFactor {T : Type*} (G : WKCFG T) [DecidableEq G.NT] : ℕ :=
  G.rules.sup (fun r₀ => (G.rules.filter (fun r => r.input = r₀.input)).card)

/-- For every non-terminal `A`, the number of rules with left-hand side `A` is at most
`branchingFactor G`. -/
theorem card_rules_input_le_branchingFactor {T : Type*} (G : WKCFG T) [DecidableEq G.NT]
    (A : G.NT) :
    (G.rules.filter (fun r => r.input = A)).card ≤ branchingFactor G := by
  by_cases hempty : (G.rules.filter (fun r => r.input = A)).Nonempty
  · obtain ⟨r₀, hr₀⟩ := hempty
    obtain ⟨hr₀_mem, hr₀_eq⟩ := Finset.mem_filter.mp hr₀
    rw [← hr₀_eq]
    exact Finset.le_sup (f := fun r₀ => (G.rules.filter (fun r => r.input = r₀.input)).card) hr₀_mem
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Per-node branching bound (`main.tex:235`)**: because only the leftmost non-terminal is
rewritten, every node has at most `branchingFactor G` leftmost merged successors. -/
theorem leftmostSuccessors_length_le_branchingFactor {T : Type*} (G : WKCFG T)
    [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hnodup : rules.Nodup) (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    (ω : WKWord T G.NT) :
    (leftmostSuccessors rules ω).length ≤ branchingFactor G := by
  unfold leftmostSuccessors
  cases hsp : splitFirstNT ω with
  | none => simp
  | some val =>
    rcases val with ⟨ts, A, q⟩
    rw [List.length_map]
    have hnd_filt : (rules.filter (fun r => decide (r.input = A))).Nodup := hnodup.filter _
    have hsub : ∀ r ∈ rules.filter (fun r => decide (r.input = A)),
        r ∈ G.rules.filter (fun r => r.input = A) := by
      intro r hr
      simp only [List.mem_filter, decide_eq_true_eq] at hr
      exact Finset.mem_filter.mpr ⟨(hrules r).mp hr.1, hr.2⟩
    exact le_trans (length_le_card_of_nodup_subset hnd_filt hsub)
      (card_rules_input_le_branchingFactor G A)

private theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
    omega

/-- **Section 4.4 `O(b^d)` BFS layer bound (`main.tex:235`)**: at depth `d` of the unpruned
state-space search tree, the number of generated nodes is at most `(branchingFactor G) ^ d`. -/
theorem bfsTreeLayer_length_le_pow {T : Type*} (G : WKCFG T) [DecidableEq G.NT]
    {rules : List (ContextFreeRule (DSString T) G.NT)}
    (hnodup : rules.Nodup) (hrules : ∀ r, r ∈ rules ↔ r ∈ G.rules)
    (d : ℕ) :
    (bfsTreeLayer rules G.initial d).length ≤ (branchingFactor G) ^ d := by
  induction d with
  | zero => simp [bfsTreeLayer]
  | succ d ih =>
    simp only [bfsTreeLayer, Nat.pow_succ]
    calc
      ((bfsTreeLayer rules G.initial d).flatMap (leftmostSuccessors rules)).length
          ≤ (bfsTreeLayer rules G.initial d).length * branchingFactor G :=
        length_flatMap_le _ _ _ fun ω _ =>
          leftmostSuccessors_length_le_branchingFactor G hnodup hrules ω
      _ ≤ (branchingFactor G) ^ d * branchingFactor G :=
        Nat.mul_le_mul_right _ ih

/-! ### 5. Concrete non-vacuity witness for `stateSpaceSearch` -/

/-- Sample `λ`-free WK-CFG for `{ aⁿ bⁿ | n ≥ 1 }` (`Grammar 6`, `main.tex:547-554`):
`S → (a, λ) A (λ, b)`, `A → (a, a) A (b, b) | (λ, a) (b, λ)` with `ρ = id`. -/
abbrev sampleAnBnGrammar : WKCFG Char where
  cfg :=
    { NT := Bool
      initial := true
      rules :=
        { ⟨true, [.terminal (['a'], []), .nonterminal false, .terminal ([], ['b'])]⟩,
          ⟨false, [.terminal (['a'], ['a']), .nonterminal false, .terminal (['b'], ['b'])]⟩,
          ⟨false, [.terminal ([], ['a']), .terminal (['b'], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Explicit rule list for `sampleAnBnGrammar`. -/
@[expose] def sampleAnBnRules : List (ContextFreeRule (DSString Char) Bool) :=
  [ ⟨true, [.terminal (['a'], []), .nonterminal false, .terminal ([], ['b'])]⟩,
    ⟨false, [.terminal (['a'], ['a']), .nonterminal false, .terminal (['b'], ['b'])]⟩,
    ⟨false, [.terminal ([], ['a']), .terminal (['b'], [])]⟩ ]

/-- **Non-vacuity witness**: `sampleAnBnGrammar` is `λ`-free, has branching factor `2`, and
`stateSpaceSearch` with SL+WS+RL pruning and the `WNTA+TM1` heuristic accepts `"aabb"` and
rejects `"abbb"` in finite fuel. -/
theorem stateSpaceSearch_nonvacuity_witness :
    sampleAnBnGrammar.IsLambdaFree ∧
    branchingFactor sampleAnBnGrammar = 2 ∧
    stateSpaceSearch sampleAnBnRules true (sampleAnBnGrammar.isAcceptingBool ['a', 'a', 'b', 'b'])
      (fun ω => passesSLBool ['a', 'a', 'b', 'b'] ω && passesWSBool ['a', 'a', 'b', 'b'] ω &&
        passesRLBool sampleAnBnGrammar ω)
      (evalNodeHeuristic (fun b => if b then 2 else 1) .wntaTm1 ['a', 'a', 'b', 'b']) 20 = true ∧
    stateSpaceSearch sampleAnBnRules true (sampleAnBnGrammar.isAcceptingBool ['a', 'b', 'b', 'b'])
      (fun ω => passesSLBool ['a', 'b', 'b', 'b'] ω && passesWSBool ['a', 'b', 'b', 'b'] ω &&
        passesRLBool sampleAnBnGrammar ω)
      (evalNodeHeuristic (fun b => if b then 2 else 1) .wntaTm1 ['a', 'b', 'b', 'b']) 20 =
        false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [WKCFG.isLambdaFree_iff]
    intro r hr hlam
    rw [WKCFG.isLambdaRule_iff] at hlam
    simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp at hlam
  · decide
  · decide
  · decide

end Papers.arxiv_2209_03655
