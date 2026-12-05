module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Some Tribonacci
   Conjectures", arXiv:2210.03996v1, https://arxiv.org/abs/2210.03996v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.TribonacciWord
public import Mathlib.Computability.DFA

import Mathlib.Tactic.FinCases

/-!
# Tribonacci Combinatorial Game Sequences, Definitions, and Structural Identities

This module defines the combinatorial game sequences `(gameX n)_{n ≥ 0}` and
`(gameY n)_{n ≥ 0}` (OEIS A140100 and A140101), Tribonacci-automatic and Tribonacci-synchronized
sequences, the goodness predicate and induction checks, and proves the structural theorems
identifying `gameX` and `gameY` with the Tribonacci word prefix counts and occurrence positions
(Section 1, Section 2, Section 3, and Theorems 6–10 of Section 5 of Jeffrey Shallit,
*Some Tribonacci Conjectures*, `arXiv:2210.03996v1`, 2022-10-08).

## Main declarations

* `Papers.arxiv_2210_03996.tribTable1`: Table 1 values of `Nat.trib n` for `1 ≤ n ≤ 15`.
* `Papers.arxiv_2210_03996.paperBracketErroneous`,
  `Papers.arxiv_2210_03996.paperBracketRepaired`: the off-by-one Section 1 bracket sum `[x]_T`
  counterexamples (`[110110]_T = 79 ≠ 43` and `[1]_T = 2 ≠ 1`) and repaired inverse formula.
* `Papers.arxiv_2210_03996.IsTribAutomatic`, `Papers.arxiv_2210_03996.tribPadPair`,
  `Papers.arxiv_2210_03996.IsTribSynchronized`,
  `Papers.arxiv_2210_03996.isTribAutomatic_tribWord`:
  Tribonacci-automatic and Tribonacci-synchronized sequence predicates and automaticity of `TR`.
* `Papers.arxiv_2210_03996.gamePair`, `Papers.arxiv_2210_03996.gameX`,
  `Papers.arxiv_2210_03996.gameY`, `Papers.arxiv_2210_03996.IsGood`,
  `Papers.arxiv_2210_03996.game_check1`, `Papers.arxiv_2210_03996.game_check2`,
  `Papers.arxiv_2210_03996.game_check3`, `Papers.arxiv_2210_03996.table2_values`:
  the combinatorial game sequences, goodness predicate, minimality properties, uniqueness, and
  Table 2 verification (`n = 0..15`).
* `Papers.arxiv_2210_03996.theorem6_partition`, `Papers.arxiv_2210_03996.theorem7_partition`,
  `Papers.arxiv_2210_03996.theorem8_formula`, `Papers.arxiv_2210_03996.theorem9_formula`,
  `Papers.arxiv_2210_03996.theorem10_parta`, `Papers.arxiv_2210_03996.theorem10_partb`:
  Section 5 complementary partitions and closed formulas in terms of `List.tribZeroCount`,
  `List.tribZeroPos`, `List.tribOnePos`, and `List.tribTwoPos`.
* `Papers.arxiv_2210_03996.diffPred`, `Papers.arxiv_2210_03996.sumPred`,
  `Papers.arxiv_2210_03996.betaSeq`, `Papers.arxiv_2210_03996.gammaSeq`,
  `Papers.arxiv_2210_03996.rustProp`: characteristic sequences and difference/sum relations.

## Source correspondence

Corresponds to `trib1-arxiv.tex` (`arXiv:2210.03996v1`,
2022-10-08):
* Section 1 Table 1 — `tribTable1`.
* Section 1 `[x]_T` — `paperBracketErroneous`, `paperBracketErroneous_witness_43`,
  `paperBracketErroneous_witness_one`, `paperBracketRepaired`, `paperBracketRepaired_tribRep`.
* Section 2 & Figure 1 — `IsTribAutomatic`, `tribPadPair`, `IsTribSynchronized`,
  `isTribAutomatic_tribWord`.
* Section 3 `\label{def}` & `\label{tab2}` — `gamePair`, `gameX`, `gameY`, `eq_gamePair_of_spec`,
  `table2_values`, `IsGood`, `isGood_iff_walnut`, `game_check1`, `game_check2`, `game_check3`.
* Section 5 Theorems 6–10 & `\beta`, `\gamma` — `theorem6_partition`, `theorem7_partition`,
  `theorem8_formula`, `theorem9_formula`, `theorem10_parta`, `theorem10_partb`, `betaSeq`,
  `gammaSeq`.

## Formalization Notes

* Section 1 (lines 99–101) writes `[x]_T = ∑_{1 ≤ i ≤ t} x_i T_{t+3-i}` instead of
  `∑_{1 ≤ i ≤ t} x_i T_{t+2-i}`, yielding `[110110]_T = 79 ≠ 43` and `[1]_T = 2 ≠ 1`
  (`paperBracketErroneous`, repaired in `paperBracketRepaired`).
-/

@[expose] public section

namespace Papers.arxiv_2210_03996

/-! ### 1. Section 1: Table 1 and the `[x]_T` index discrepancy -/

/-- Table 1 values `(T_1, ..., T_{15})` of the Tribonacci sequence. -/
theorem tribTable1 :
    (List.range 15).map (fun i ↦ Nat.trib (i + 1)) =
      [1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504, 927, 1705, 3136] := by
  decide

/-- The Section 1 formula `[x]_T = ∑_{1 ≤ i ≤ t} x_i T_{t + 3 - i}` written literally in
`trib1-arxiv.tex` (with 0-indexed `Fin x.length`, weight `Nat.trib (x.length + 2 - i)`). -/
def paperBracketErroneous (x : List Bool) : ℕ :=
  ∑ i : Fin x.length, if x[i] then Nat.trib (x.length + 2 - i) else 0

/-- Definitional expansion of `paperBracketErroneous`. -/
theorem paperBracketErroneous_def (x : List Bool) :
    paperBracketErroneous x =
      ∑ i : Fin x.length, if x[i] then Nat.trib (x.length + 2 - i) else 0 := rfl

/-- Counterexample showing `paperBracketErroneous [1,1,0,1,1,0] = 79 ≠ 43`, contradicting
`(43)_T = 110110` in Section 1. -/
theorem paperBracketErroneous_witness_43 :
    paperBracketErroneous [true, true, false, true, true, false] = 79 ∧ (79 : ℕ) ≠ 43 := by
  decide

/-- Counterexample showing `paperBracketErroneous [1] = 2 ≠ 1`. -/
theorem paperBracketErroneous_witness_one :
    paperBracketErroneous [true] = 2 ∧ (2 : ℕ) ≠ 1 := by
  decide

/-- Repaired Tribonacci decoding `[x]_T = ∑_{1 ≤ i ≤ t} x_i T_{t + 2 - i}`, matching
`List.tribVal`. -/
def paperBracketRepaired (x : List Bool) : ℕ :=
  List.tribVal x

/-- Definitional expansion of `paperBracketRepaired`. -/
theorem paperBracketRepaired_def (x : List Bool) :
    paperBracketRepaired x = List.tribVal x := rfl

/-- Exact summation identity for `paperBracketRepaired`. -/
theorem paperBracketRepaired_eq_sum (x : List Bool) :
    paperBracketRepaired x =
      ∑ i : Fin x.length, if x[i] then Nat.trib (x.length + 1 - i) else 0 :=
  List.tribVal_eq_sum x

/-- On the benchmark `(43)_T = 110110`, `paperBracketRepaired` evaluates to `43`. -/
theorem paperBracketRepaired_witness_43 :
    paperBracketRepaired [true, true, false, true, true, false] = 43 := by
  decide

/-- The repaired decoding `[·]_T` is left-inverse to canonical Tribonacci representation `(·)_T`. -/
@[simp]
theorem paperBracketRepaired_tribRep (n : ℕ) : paperBracketRepaired n.tribRep = n :=
  Nat.tribVal_tribRep n

/-! ### 2. Section 2: Tribonacci-automatic and Tribonacci-synchronized sequences -/

/-- An infinite word / sequence `a : ℕ → Δ` is **Tribonacci-automatic** if there exists a finite
deterministic automaton with output (`TauCeti.DFAO`) over `Bool` that outputs `a n` on the canonical
MSB-first Tribonacci representation `n.tribRep`. -/
def IsTribAutomatic {Δ : Type*} (a : ℕ → Δ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
    ∀ n : ℕ, a n = M.output (M.eval n.tribRep)

/-- Definitional characterization of `IsTribAutomatic`. -/
theorem isTribAutomatic_iff {Δ : Type*} {a : ℕ → Δ} :
    IsTribAutomatic a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
        ∀ n : ℕ, a n = M.output (M.eval n.tribRep) :=
  Iff.rfl

/-- Any finite-state `TauCeti.DFAO` computing `a n` on `n.tribRep` witnesses `IsTribAutomatic a`. -/
theorem isTribAutomatic_of_dfao {Δ σ : Type*} [Finite σ] (M : TauCeti.DFAO Bool σ Δ)
    {a : ℕ → Δ} (hM : ∀ n : ℕ, a n = M.output (M.eval n.tribRep)) : IsTribAutomatic a := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let M' : TauCeti.DFAO Bool (Fin k) Δ :=
    { step := fun q b ↦ e (M.step (e.symm q) b)
      start := e M.start
      output := fun q ↦ M.output (e.symm q) }
  have heval : ∀ w : List Bool, M'.eval w = e (M.eval w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      rw [TauCeti.DFAO.eval_nil, TauCeti.DFAO.eval_nil]
    | append_singleton u b ih =>
      rw [TauCeti.DFAO.eval_append_singleton, TauCeti.DFAO.eval_append_singleton, ih]
      change e (M.step (e.symm (e (M.eval u))) b) = e (M.step (M.eval u) b)
      rw [Equiv.symm_apply_apply]
  refine ⟨Fin k, inferInstance, M', fun n ↦ ?_⟩
  rw [hM n, heval]
  change M.output (M.eval n.tribRep) = M.output (e.symm (e (M.eval n.tribRep)))
  rw [Equiv.symm_apply_apply]

/-- Parallel MSB-first binary word `(w, z)` obtained from `n.tribRep` and `x.tribRep` by padding
the shorter representation on the left with leading `false` bits. -/
def tribPadPair (n x : ℕ) : List (Bool × Bool) :=
  let w := n.tribRep
  let z := x.tribRep
  let k := max w.length z.length
  (List.replicate (k - w.length) false ++ w).zip
    (List.replicate (k - z.length) false ++ z)

/-- Definitional expansion of `tribPadPair`. -/
theorem tribPadPair_def (n x : ℕ) :
    tribPadPair n x =
      (List.replicate (max n.tribRep.length x.tribRep.length - n.tribRep.length) false ++
          n.tribRep).zip
        (List.replicate (max n.tribRep.length x.tribRep.length - x.tribRep.length) false ++
          x.tribRep) :=
  rfl

private lemma tribPadPair_fst_len (n x : ℕ) :
    (List.replicate (max n.tribRep.length x.tribRep.length - n.tribRep.length) false ++
      n.tribRep).length = max n.tribRep.length x.tribRep.length := by
  simp only [List.length_append, List.length_replicate]
  omega

private lemma tribPadPair_snd_len (n x : ℕ) :
    (List.replicate (max n.tribRep.length x.tribRep.length - x.tribRep.length) false ++
      x.tribRep).length = max n.tribRep.length x.tribRep.length := by
  simp only [List.length_append, List.length_replicate]
  omega

/-- First projection of `tribPadPair n x` is leading-zero-padded `n.tribRep`. -/
@[simp]
theorem map_fst_tribPadPair (n x : ℕ) :
    (tribPadPair n x).map Prod.fst =
      List.replicate (max n.tribRep.length x.tribRep.length - n.tribRep.length) false ++
        n.tribRep := by
  unfold tribPadPair
  rw [List.map_fst_zip (by simp only [List.length_append, List.length_replicate]; omega)]

/-- Second projection of `tribPadPair n x` is leading-zero-padded `x.tribRep`. -/
@[simp]
theorem map_snd_tribPadPair (n x : ℕ) :
    (tribPadPair n x).map Prod.snd =
      List.replicate (max n.tribRep.length x.tribRep.length - x.tribRep.length) false ++
        x.tribRep := by
  unfold tribPadPair
  rw [List.map_snd_zip (by simp only [List.length_append, List.length_replicate]; omega)]

/-- Both coordinates of `tribPadPair n x` satisfy `List.No111` and evaluate to `n` and `x`. -/
theorem tribPadPair_spec (n x : ℕ) :
    ((tribPadPair n x).map Prod.fst).No111 ∧
      ((tribPadPair n x).map Prod.snd).No111 ∧
      ((tribPadPair n x).map Prod.fst).tribVal = n ∧
      ((tribPadPair n x).map Prod.snd).tribVal = x := by
  simp [Nat.no111_tribRep]

/-- A sequence `y : ℕ → ℕ` is **Tribonacci-synchronized** if there exists a finite DFA over
`Bool × Bool` accepting `tribPadPair n x` if and only if `x = y n`. -/
def IsTribSynchronized (y : ℕ → ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Bool × Bool) σ),
    ∀ n x : ℕ, tribPadPair n x ∈ M.accepts ↔ x = y n

/-- Definitional characterization of `IsTribSynchronized`. -/
theorem isTribSynchronized_iff {y : ℕ → ℕ} :
    IsTribSynchronized y ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Bool × Bool) σ),
        ∀ n x : ℕ, tribPadPair n x ∈ M.accepts ↔ x = y n :=
  Iff.rfl

/-- Any finite-state `DFA` accepting `tribPadPair n x ↔ x = y n` witnesses
`IsTribSynchronized y`. -/
theorem isTribSynchronized_of_dfa {σ : Type*} [Finite σ] (M : DFA (Bool × Bool) σ)
    {y : ℕ → ℕ} (hM : ∀ n x : ℕ, tribPadPair n x ∈ M.accepts ↔ x = y n) :
    IsTribSynchronized y := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let M' : DFA (Bool × Bool) (Fin k) :=
    { step := fun q ab ↦ e (M.step (e.symm q) ab)
      start := e M.start
      accept := {q | e.symm q ∈ M.accept} }
  have heval : ∀ p : List (Bool × Bool), M'.eval p = e (M.eval p) := by
    intro p
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton u ab ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih]
      change e (M.step (e.symm (e (M.eval u))) ab) = e (M.step (M.eval u) ab)
      rw [Equiv.symm_apply_apply]
  refine ⟨Fin k, inferInstance, M', fun n x ↦ ?_⟩
  rw [DFA.mem_accepts, heval]
  change e.symm (e (M.eval (tribPadPair n x))) ∈ M.accept ↔ x = y n
  rw [Equiv.symm_apply_apply, ← DFA.mem_accepts]
  exact hM n x

/-- Figure 1: the infinite Tribonacci word `List.tribWord` is Tribonacci-automatic, witnessed by
the 4-state automaton `List.tribWordDFAO`. -/
theorem isTribAutomatic_tribWord : IsTribAutomatic List.tribWord :=
  isTribAutomatic_of_dfao List.tribWordDFAO fun n ↦ (List.tribWordDFAO_output_eval_tribRep n).symm

/-! ### 3. Section 3: The combinatorial game sequences `(X(n))`, `(Y(n))` and `IsGood` -/

/-- Goodness predicate on triples `(n, x, y)` relative to sequences `X, Y : ℕ → ℕ` (Section 3.2
and Definition 1): `0 < x < y` and none of `x`, `y`, `y - x` appear among the prior values
`{X(k), Y(k), Y(k) - X(k), Y(k) + X(k) | 1 ≤ k < n}`. -/
def IsGood (X Y : ℕ → ℕ) (n x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧
    (∀ k, 1 ≤ k → k < n → x ≠ X k) ∧
    (∀ k, 1 ≤ k → k < n → y ≠ X k) ∧
    (∀ k, 1 ≤ k → k < n → x ≠ Y k) ∧
    (∀ k, 1 ≤ k → k < n → y ≠ Y k) ∧
    (∀ k, 1 ≤ k → k < n → y - x ≠ Y k - X k) ∧
    (∀ k, 1 ≤ k → k < n → y - x ≠ Y k + X k)

/-- Logical characterization of `IsGood`. -/
theorem isGood_iff {X Y : ℕ → ℕ} {n x y : ℕ} :
    IsGood X Y n x y ↔
      0 < x ∧ x < y ∧
      (∀ k, 1 ≤ k → k < n → x ≠ X k) ∧
      (∀ k, 1 ≤ k → k < n → y ≠ X k) ∧
      (∀ k, 1 ≤ k → k < n → x ≠ Y k) ∧
      (∀ k, 1 ≤ k → k < n → y ≠ Y k) ∧
      (∀ k, 1 ≤ k → k < n → y - x ≠ Y k - X k) ∧
      (∀ k, 1 ≤ k → k < n → y - x ≠ Y k + X k) :=
  Iff.rfl

/-- For `1 ≤ n` and sequences with `X 0 = 0` and `Y 0 = 0`, `IsGood X Y n x y` is equivalent to
the `Walnut` predicate `good` ranging over `0 ≤ k < n`. -/
theorem isGood_iff_walnut {X Y : ℕ → ℕ} (hX0 : X 0 = 0) (hY0 : Y 0 = 0)
    {n x y : ℕ} (hn : 1 ≤ n) :
    IsGood X Y n x y ↔
      x < y ∧
      (∀ k, k < n → x ≠ X k) ∧
      (∀ k, k < n → y ≠ X k) ∧
      (∀ k, k < n → x ≠ Y k) ∧
      (∀ k, k < n → y ≠ Y k) ∧
      (∀ k, k < n → y - x ≠ Y k - X k) ∧
      (∀ k, k < n → y - x ≠ Y k + X k) := by
  constructor
  · rintro ⟨hx, hxy, h2, h3, h4, h5, h6, h7⟩
    refine ⟨hxy, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [hX0, hY0, Nat.sub_zero, Nat.add_zero]
        omega
      · first
        | exact h2 k hkpos hk
        | exact h3 k hkpos hk
        | exact h4 k hkpos hk
        | exact h5 k hkpos hk
        | exact h6 k hkpos hk
        | exact h7 k hkpos hk
  · rintro ⟨hxy, h2, h3, h4, h5, h6, h7⟩
    have hx0 : x ≠ X 0 := h2 0 hn
    rw [hX0] at hx0
    exact ⟨Nat.pos_of_ne_zero hx0, hxy,
      fun k _ hk ↦ h2 k hk, fun k _ hk ↦ h3 k hk, fun k _ hk ↦ h4 k hk,
      fun k _ hk ↦ h5 k hk, fun k _ hk ↦ h6 k hk, fun k _ hk ↦ h7 k hk⟩

/-- Tail-scan predicate checking whether `x` is valid as the next `X`-coordinate relative to
prior pairs in `p.tail`. -/
def gameFreeX (p : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  0 < x && p.tail.all fun q ↦ decide (x ≠ q.1) && decide (x ≠ q.2)

/-- Tail-scan predicate checking whether `y` is valid as the next `Y`-coordinate above `x`
relative to prior pairs in `p.tail`. -/
def gameFreeY (p : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  x < y && p.tail.all fun q ↦
    decide (y ≠ q.1) && decide (y ≠ q.2) &&
    decide (y - x ≠ q.2 - q.1) && decide (y - x ≠ q.2 + q.1)

/-- Bounded linear search returning the least `j` with `k ≤ j ≤ k + fuel` satisfying `P j = true`,
or `k + fuel + 1` if no such `j` exists. -/
def gameFindFrom (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, k => if P k then k else k + 1
  | fuel + 1, k => if P k then k else gameFindFrom P fuel (k + 1)

/-- Upper-bound coordinate sum `∑ q ∈ p.tail, (q.1 + q.2)` used to bound the next greedy pair. -/
def gamePairSum (p : List (ℕ × ℕ)) : ℕ :=
  (p.tail.map fun q ↦ q.1 + q.2).sum

/-- Next greedy pair `(X(n), Y(n))` appended to prefix `p = [(0,0), ..., (X(n-1), Y(n-1))]`. -/
def nextGamePair (p : List (ℕ × ℕ)) : ℕ × ℕ :=
  let S := gamePairSum p
  let x := gameFindFrom (fun x ↦ gameFreeX p x) S 1
  let y := gameFindFrom (fun y ↦ gameFreeY p x y) S (x + 1)
  (x, y)

/-- Finite prefix `[(X(0), Y(0)), ..., (X(n), Y(n))]` of the combinatorial game sequences. -/
def gamePrefix : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | 1 => [(0, 0), (1, 2)]
  | n + 2 =>
    let p := gamePrefix (n + 1)
    p ++ [nextGamePair p]

private lemma gameFindFrom_spec {P : ℕ → Bool} {fuel k : ℕ} (h : P (k + fuel) = true) :
    P (gameFindFrom P fuel k) = true ∧ ∀ j, k ≤ j → P j = true → gameFindFrom P fuel k ≤ j := by
  induction fuel generalizing k with
  | zero =>
    have hk : P k = true := by simpa using h
    simp only [gameFindFrom, hk, ↓reduceIte, true_and]
    intro j hj _; exact hj
  | succ fuel ih =>
    by_cases hk : P k = true
    · simp only [gameFindFrom, hk, ↓reduceIte, true_and]
      intro j hj _; exact hj
    · have hk' : P k = false := Bool.eq_false_iff.mpr hk
      have h' : P ((k + 1) + fuel) = true := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using h
      obtain ⟨hres, hmin⟩ := ih h'
      simp only [gameFindFrom, hk', Bool.false_eq_true, ↓reduceIte]
      refine ⟨hres, fun j hj hPj ↦ ?_⟩
      have hjk : k + 1 ≤ j := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact absurd hPj hk
        · exact hlt
      exact hmin j hjk hPj

private lemma gamePrefix_length (n : ℕ) : (gamePrefix n).length = n + 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp only [gamePrefix, List.length_append, List.length_singleton]
    rw [gamePrefix_length (k + 1)]

private lemma gamePrefix_getElem_of_le {m n : ℕ} (hmn : m ≤ n) (i : ℕ) (hi : i < m + 1) :
    (gamePrefix m)[i]'(by rw [gamePrefix_length]; exact hi) =
      (gamePrefix n)[i]'(by rw [gamePrefix_length]; omega) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · cases n with
      | zero =>
        obtain rfl : m = 0 := by omega
        have hi0 : i = 0 := by omega
        subst hi0
        rfl
      | succ k =>
        have hmk : m ≤ k + 1 := by omega
        have hi' : i < (gamePrefix (k + 1)).length := by rw [gamePrefix_length]; omega
        calc
          (gamePrefix m)[i]'(by rw [gamePrefix_length]; exact hi)
              = (gamePrefix (k + 1))[i]'hi' := ih hmk hi
          _ = (gamePrefix (k + 1) ++ [nextGamePair (gamePrefix (k + 1))])[i]'(by
                rw [List.length_append, List.length_singleton]; omega) := by
                rw [List.getElem_append_left hi']

/-- The `n`-th pair `(X(n), Y(n))` of the combinatorial game sequences (Definition 1). -/
def gamePair (n : ℕ) : ℕ × ℕ :=
  (gamePrefix n)[n]'(by rw [gamePrefix_length]; exact Nat.lt_succ_self n)

/-- The sequence `X(n)` (OEIS A140100, Definition 1). -/
def gameX (n : ℕ) : ℕ := (gamePair n).1

/-- The sequence `Y(n)` (OEIS A140101, Definition 1). -/
def gameY (n : ℕ) : ℕ := (gamePair n).2

/-- Base value `gameX 0 = 0`. -/
@[simp, grind =] theorem gameX_zero : gameX 0 = 0 := by decide
/-- Base value `gameY 0 = 0`. -/
@[simp, grind =] theorem gameY_zero : gameY 0 = 0 := by decide
/-- Base value `gameX 1 = 1`. -/
@[simp, grind =] theorem gameX_one : gameX 1 = 1 := by decide
/-- Base value `gameY 1 = 2`. -/
@[simp, grind =] theorem gameY_one : gameY 1 = 2 := by decide

private lemma mem_tail_gamePrefix_iff {k : ℕ} {q : ℕ × ℕ} :
    q ∈ (gamePrefix (k + 1)).tail ↔ ∃ i, 1 ≤ i ∧ i < k + 2 ∧ gamePair i = q := by
  have hlen : (gamePrefix (k + 1)).length = k + 2 := gamePrefix_length (k + 1)
  have hmem_tail : ∀ {xs : List (ℕ × ℕ)} {a : ℕ × ℕ}, xs ≠ [] →
      (a ∈ xs.tail ↔ ∃ i, 1 ≤ i ∧ ∃ hi : i < xs.length, xs[i]'hi = a) := by
    intro xs a hne
    cases xs with
    | nil => contradiction
    | cons hd tl =>
      simp only [List.tail_cons, List.length_cons, List.mem_iff_getElem]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j + 1, by omega, by omega, rfl⟩
      · rintro ⟨i, hi1, hi2, rfl⟩
        cases i with
        | zero => omega
        | succ j => exact ⟨j, by omega, rfl⟩
  rw [hmem_tail (by intro hnil; simp [hnil] at hlen)]
  constructor
  · rintro ⟨i, hi1, hi2, rfl⟩
    refine ⟨i, hi1, hlen ▸ hi2, ?_⟩
    unfold gamePair
    exact gamePrefix_getElem_of_le (by rw [hlen] at hi2; omega) i (Nat.lt_succ_self i)
  · rintro ⟨i, hi1, hi2, rfl⟩
    refine ⟨i, hi1, by omega, ?_⟩
    unfold gamePair
    exact (gamePrefix_getElem_of_le (by omega) i (Nat.lt_succ_self i)).symm

private lemma le_gamePairSum_of_mem_tail {p : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ p.tail) :
    q.1 + q.2 ≤ gamePairSum p :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)

private lemma gameFreeX_witness (p : List (ℕ × ℕ)) :
    gameFreeX p (1 + gamePairSum p) = true := by
  simp only [gameFreeX, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by omega, fun q hq ↦ ?_⟩
  have hle := le_gamePairSum_of_mem_tail hq
  exact ⟨by omega, by omega⟩

private lemma gameFreeY_witness (p : List (ℕ × ℕ)) (x : ℕ) :
    gameFreeY p x ((x + 1) + gamePairSum p) = true := by
  simp only [gameFreeY, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by omega, fun q hq ↦ ?_⟩
  have hle := le_gamePairSum_of_mem_tail hq
  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

private lemma gamePair_add_two (k : ℕ) :
    gamePair (k + 2) = nextGamePair (gamePrefix (k + 1)) := by
  unfold gamePair
  have hlen : (gamePrefix (k + 1)).length = k + 2 := gamePrefix_length (k + 1)
  have heq : gamePrefix (k + 2) = gamePrefix (k + 1) ++ [nextGamePair (gamePrefix (k + 1))] := rfl
  simp only [heq]
  have hget : (gamePrefix (k + 1) ++ [nextGamePair (gamePrefix (k + 1))])[k + 2]'(by
      rw [List.length_append, List.length_singleton, hlen]; omega) =
      [nextGamePair (gamePrefix (k + 1))][k + 2 - (gamePrefix (k + 1)).length]'(by
        rw [hlen, List.length_singleton]; omega) :=
    List.getElem_append_right (by omega)
  rw [hget]
  simp [hlen]

private lemma gameFreeX_gamePrefix_iff {k x : ℕ} :
    gameFreeX (gamePrefix (k + 1)) x = true ↔
      0 < x ∧
        (∀ i, 1 ≤ i → i < k + 2 → x ≠ gameX i) ∧
        (∀ i, 1 ≤ i → i < k + 2 → x ≠ gameY i) := by
  simp only [gameFreeX, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    mem_tail_gamePrefix_iff]
  constructor
  · rintro ⟨hx, hall⟩
    exact ⟨hx, fun i hi1 hi2 ↦ (hall (gamePair i) ⟨i, hi1, hi2, rfl⟩).1,
      fun i hi1 hi2 ↦ (hall (gamePair i) ⟨i, hi1, hi2, rfl⟩).2⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, fun q ⟨i, hi1, hi2, hqi⟩ ↦ ?_⟩
    subst hqi
    exact ⟨h1 i hi1 hi2, h2 i hi1 hi2⟩

private lemma gameFreeY_gamePrefix_iff {k x y : ℕ} :
    gameFreeY (gamePrefix (k + 1)) x y = true ↔
      x < y ∧
        (∀ i, 1 ≤ i → i < k + 2 → y ≠ gameX i) ∧
        (∀ i, 1 ≤ i → i < k + 2 → y ≠ gameY i) ∧
        (∀ i, 1 ≤ i → i < k + 2 → y - x ≠ gameY i - gameX i) ∧
        (∀ i, 1 ≤ i → i < k + 2 → y - x ≠ gameY i + gameX i) := by
  simp only [gameFreeY, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    mem_tail_gamePrefix_iff]
  constructor
  · rintro ⟨hxy, hall⟩
    exact ⟨hxy,
      fun i hi1 hi2 ↦ (hall (gamePair i) ⟨i, hi1, hi2, rfl⟩).1.1.1,
      fun i hi1 hi2 ↦ (hall (gamePair i) ⟨i, hi1, hi2, rfl⟩).1.1.2,
      fun i hi1 hi2 ↦ (hall (gamePair i) ⟨i, hi1, hi2, rfl⟩).1.2,
      fun i hi1 hi2 ↦ (hall (gamePair i) ⟨i, hi1, hi2, rfl⟩).2⟩
  · rintro ⟨hxy, h1, h2, h3, h4⟩
    refine ⟨hxy, fun q ⟨i, hi1, hi2, hqi⟩ ↦ ?_⟩
    subst hqi
    exact ⟨⟨⟨h1 i hi1 hi2, h2 i hi1 hi2⟩, h3 i hi1 hi2⟩, h4 i hi1 hi2⟩

/-- Condition 1 of Section 3.2: for every `1 ≤ n`, `(n, gameX n, gameY n)` is good. -/
theorem game_check1 {n : ℕ} (hn : 1 ≤ n) :
    IsGood gameX gameY n (gameX n) (gameY n) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  cases m with
  | zero =>
    refine ⟨by simp [gameX_one], by simp [gameX_one, gameY_one], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro k hk1 hk2 <;> omega
  | succ k =>
    have hx_spec := gameFindFrom_spec (gameFreeX_witness (gamePrefix (k + 1)))
    have hx_free : gameFreeX (gamePrefix (k + 1)) (gameX (k + 2)) = true := by
      simpa [gameX, gamePair_add_two, nextGamePair] using hx_spec.1
    have hx_eq : gameX (k + 2) =
        gameFindFrom (fun x ↦ gameFreeX (gamePrefix (k + 1)) x)
          (gamePairSum (gamePrefix (k + 1))) 1 := by
      simp [gameX, gamePair_add_two, nextGamePair]
    have hy_spec := gameFindFrom_spec (gameFreeY_witness (gamePrefix (k + 1)) (gameX (k + 2)))
    have hy_free : gameFreeY (gamePrefix (k + 1)) (gameX (k + 2)) (gameY (k + 2)) = true := by
      simpa [gameY, gamePair_add_two, nextGamePair, ← hx_eq] using hy_spec.1
    obtain ⟨hx_pos, hx1, hx2⟩ := gameFreeX_gamePrefix_iff.mp hx_free
    obtain ⟨hxy, hy1, hy2, hyd, hys⟩ := gameFreeY_gamePrefix_iff.mp hy_free
    exact ⟨hx_pos, hxy, hx1, hy1, hx2, hy2, hyd, hys⟩

/-- Condition 2 of Section 3.2: for every `1 ≤ n`, if `(n, x, y)` is good then `gameX n ≤ x`. -/
theorem game_check2 {n x y : ℕ} (hn : 1 ≤ n) (hg : IsGood gameX gameY n x y) :
    gameX n ≤ x := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  cases m with
  | zero =>
    have h1 : gameX (0 + 1) = 1 := gameX_one
    have hxpos := hg.1
    omega
  | succ k =>
    have hx_free : gameFreeX (gamePrefix (k + 1)) x = true :=
      gameFreeX_gamePrefix_iff.mpr ⟨hg.1, hg.2.2.1, hg.2.2.2.2.1⟩
    have hmin := (gameFindFrom_spec (gameFreeX_witness (gamePrefix (k + 1)))).2 x hg.1 hx_free
    simpa [gameX, gamePair_add_two, nextGamePair] using hmin

/-- Condition 3 of Section 3.2: for every `1 ≤ n`, if `(n, gameX n, y)` is good then
`gameY n ≤ y`. -/
theorem game_check3 {n y : ℕ} (hn : 1 ≤ n) (hg : IsGood gameX gameY n (gameX n) y) :
    gameY n ≤ y := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  cases m with
  | zero =>
    have h1x : gameX (0 + 1) = 1 := gameX_one
    have h1y : gameY (0 + 1) = 2 := gameY_one
    have hxy := hg.2.1
    omega
  | succ k =>
    have hx_eq : gameX (k + 2) =
        gameFindFrom (fun x ↦ gameFreeX (gamePrefix (k + 1)) x)
          (gamePairSum (gamePrefix (k + 1))) 1 := by
      simp [gameX, gamePair_add_two, nextGamePair]
    have hy_free : gameFreeY (gamePrefix (k + 1)) (gameX (k + 2)) y = true :=
      gameFreeY_gamePrefix_iff.mpr
        ⟨hg.2.1, hg.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩
    have hmin :=
      (gameFindFrom_spec (gameFreeY_witness (gamePrefix (k + 1)) (gameX (k + 2)))).2
        y hg.2.1 hy_free
    simpa [gameY, gamePair_add_two, nextGamePair, ← hx_eq] using hmin

private lemma isGood_congr {X₁ Y₁ X₂ Y₂ : ℕ → ℕ} {n x y : ℕ}
    (hX : ∀ k, 1 ≤ k → k < n → X₁ k = X₂ k)
    (hY : ∀ k, 1 ≤ k → k < n → Y₁ k = Y₂ k) :
    IsGood X₁ Y₁ n x y ↔ IsGood X₂ Y₂ n x y := by
  simp only [IsGood]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr (forall₂_congr fun k _ ↦ forall_congr' fun hk ↦ by rw [hX k ‹_› hk]) ?_
  refine and_congr (forall₂_congr fun k _ ↦ forall_congr' fun hk ↦ by rw [hX k ‹_› hk]) ?_
  refine and_congr (forall₂_congr fun k _ ↦ forall_congr' fun hk ↦ by rw [hY k ‹_› hk]) ?_
  refine and_congr (forall₂_congr fun k _ ↦ forall_congr' fun hk ↦ by rw [hY k ‹_› hk]) ?_
  refine and_congr
    (forall₂_congr fun k _ ↦ forall_congr' fun hk ↦ by rw [hX k ‹_› hk, hY k ‹_› hk]) ?_
  exact forall₂_congr fun k _ ↦ forall_congr' fun hk ↦ by rw [hX k ‹_› hk, hY k ‹_› hk]

/-- Any pair of sequences `(X, Y)` satisfying Definition 1 (initial values at `0, 1`, goodness,
and minimality for `X n` and `Y n`) coincides pointwise with `(gameX, gameY)`. -/
theorem eq_gamePair_of_spec {X Y : ℕ → ℕ}
    (h0 : X 0 = 0 ∧ Y 0 = 0) (h1 : X 1 = 1 ∧ Y 1 = 2)
    (hc1 : ∀ n, 1 ≤ n → IsGood X Y n (X n) (Y n))
    (hc2 : ∀ n x y, 1 ≤ n → IsGood X Y n x y → X n ≤ x)
    (hc3 : ∀ n y, 1 ≤ n → IsGood X Y n (X n) y → Y n ≤ y) :
    ∀ n : ℕ, X n = gameX n ∧ Y n = gameY n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨h0.1.trans gameX_zero.symm, h0.2.trans gameY_zero.symm⟩
    | 1 => exact ⟨h1.1.trans gameX_one.symm, h1.2.trans gameY_one.symm⟩
    | k + 2 =>
      have hn : 1 ≤ k + 2 := by omega
      have hcg : ∀ x y, IsGood X Y (k + 2) x y ↔ IsGood gameX gameY (k + 2) x y :=
        fun x y ↦ isGood_congr (fun i _ hi ↦ (ih i hi).1) (fun i _ hi ↦ (ih i hi).2)
      have hXle : X (k + 2) ≤ gameX (k + 2) :=
        hc2 (k + 2) (gameX (k + 2)) (gameY (k + 2)) hn
          ((hcg (gameX (k + 2)) (gameY (k + 2))).mpr (game_check1 hn))
      have hgleX : gameX (k + 2) ≤ X (k + 2) :=
        game_check2 hn ((hcg (X (k + 2)) (Y (k + 2))).mp (hc1 (k + 2) hn))
      have hXeq : X (k + 2) = gameX (k + 2) := le_antisymm hXle hgleX
      have hYle : Y (k + 2) ≤ gameY (k + 2) :=
        hc3 (k + 2) (gameY (k + 2)) hn
          ((hcg (X (k + 2)) (gameY (k + 2))).mpr (hXeq ▸ game_check1 hn))
      have hgleY : gameY (k + 2) ≤ Y (k + 2) :=
        game_check3 hn ((hcg (gameX (k + 2)) (Y (k + 2))).mp (hXeq ▸ hc1 (k + 2) hn))
      exact ⟨hXeq, le_antisymm hYle hgleY⟩

/-- Table 2 verification: the first 16 values (`0 ≤ n ≤ 15`) of `gameX` and `gameY`. -/
theorem table2_values :
    (List.range 16).map gameX = [0, 1, 3, 4, 6, 7, 9, 10, 12, 14, 15, 17, 18, 20, 21, 23] ∧
      (List.range 16).map gameY = [0, 2, 5, 8, 11, 13, 16, 19, 22, 25, 28, 31, 33, 36, 39, 42] := by
  decide

/-! ### 4. Section 5: Structural formulas and complementary partitions -/

private def candX (n : ℕ) : ℕ :=
  if n = 0 then 0 else List.tribZeroCount (n - 1) + n

private noncomputable def candY (n : ℕ) : ℕ :=
  if n = 0 then 0 else List.tribZeroPos n + n

private lemma candX_eq {n : ℕ} (hn : 1 ≤ n) : candX n = List.tribZeroCount (n - 1) + n := by
  simp [candX, Nat.ne_of_gt hn]

private lemma candY_eq {n : ℕ} (hn : 1 ≤ n) : candY n = List.tribZeroPos n + n := by
  simp [candY, Nat.ne_of_gt hn]

private lemma candX_lt_candY {n : ℕ} (hn : 1 ≤ n) : candX n < candY n := by
  rw [candX_eq hn, candY_eq hn, List.tribZeroPos_eq_tribShift, ite_eq_right_iff.mpr (by omega)]
  have hD : List.tribZeroCount (n - 1) ≤ n - 1 := List.tribZeroCount_le (n - 1)
  have hS : n - 1 ≤ Nat.tribShift (n - 1) := Nat.le_tribShift (n - 1)
  omega

private lemma candY_sub_candX {n : ℕ} (hn : 1 ≤ n) :
    candY n - candX n = n + List.tribOneCount (n - 1) := by
  rw [candX_eq hn, candY_eq hn, List.tribZeroPos_eq_tribShift, ite_eq_right_iff.mpr (by omega),
    List.tribShift_eq_add_tribZeroCount_tribOneCount]
  omega

private lemma candY_add_candX {n : ℕ} (hn : 1 ≤ n) :
    candY n + candX n = n + List.tribOnePos n := by
  rw [candX_eq hn, candY_eq hn, List.tribZeroPos_eq_tribShift, List.tribOnePos_eq_tribShift,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [List.tribShift_eq_add_tribZeroCount_tribOneCount (Nat.tribShift (n - 1)),
    List.tribZeroCount_tribShift, List.tribOneCount_tribShift,
    List.tribShift_eq_add_tribZeroCount_tribOneCount]
  omega

private lemma candX_strictMonoOn : StrictMonoOn candX (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  rw [candX_eq ha1, candX_eq hb1]
  simpa [Nat.add_comm] using
    Nat.strictMonoOn_add_sub_one List.tribZeroCount_mono ha hb hab

private lemma candY_strictMonoOn : StrictMonoOn candY (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  rw [candY_eq ha1, candY_eq hb1]
  have hst : StrictMonoOn (fun n ↦ n + List.tribZeroPos n) (Set.Ici 1) := by
    rw [← Nat.lambekMoserDual_tribZeroCount]
    exact Nat.strictMonoOn_add_lambekMoserDual
      fun k ↦ ⟨Nat.tribShift k, (List.tribZeroCount_tribShift k).ge⟩
  simpa [Nat.add_comm] using hst ha hb hab

private lemma cand_diff_strictMonoOn : StrictMonoOn (fun n ↦ candY n - candX n) (Set.Ici 1) := by
  intro a ha b hb hab
  dsimp only
  rw [candY_sub_candX ha, candY_sub_candX hb]
  exact Nat.strictMonoOn_add_sub_one List.tribOneCount_mono ha hb hab

private lemma cand_sum_strictMonoOn : StrictMonoOn (fun n ↦ candY n + candX n) (Set.Ici 1) := by
  intro a ha b hb hab
  dsimp only
  rw [candY_add_candX ha, candY_add_candX hb]
  have hst : StrictMonoOn (fun n ↦ n + List.tribOnePos n) (Set.Ici 1) := by
    rw [← Nat.lambekMoserDual_tribOneCount]
    exact Nat.strictMonoOn_add_lambekMoserDual fun k ↦
      ⟨Nat.tribShift (Nat.tribShift k), by
        rw [List.tribOneCount_tribShift, List.tribZeroCount_tribShift]⟩
  exact hst ha hb hab

private lemma cand_partition_val :
    Disjoint (candX '' Set.Ici 1) (candY '' Set.Ici 1) ∧
      (candX '' Set.Ici 1) ∪ (candY '' Set.Ici 1) = Set.Ici 1 := by
  have hXimg : candX '' Set.Ici 1 = (fun n ↦ n + List.tribZeroCount (n - 1)) '' Set.Ici 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [candX_eq hk]; omega
  have hYimg : candY '' Set.Ici 1 = (fun n ↦ n + List.tribZeroPos n) '' Set.Ici 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [candY_eq hk]; omega
  rw [hXimg, hYimg]
  exact Nat.lambekMoser_partition_tribZero

private lemma cand_partition_diffSum :
    Disjoint ((fun n ↦ candY n - candX n) '' Set.Ici 1)
        ((fun n ↦ candY n + candX n) '' Set.Ici 1) ∧
      ((fun n ↦ candY n - candX n) '' Set.Ici 1) ∪
        ((fun n ↦ candY n + candX n) '' Set.Ici 1) = Set.Ici 1 := by
  have hDimg : (fun n ↦ candY n - candX n) '' Set.Ici 1 =
      (fun n ↦ n + List.tribOneCount (n - 1)) '' Set.Ici 1 := by
    ext d
    simp only [Set.mem_image, Set.mem_Ici]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [candY_sub_candX hk]
  have hSimg : (fun n ↦ candY n + candX n) '' Set.Ici 1 =
      (fun n ↦ n + List.tribOnePos n) '' Set.Ici 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ici]
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [candY_add_candX hk]
  rw [hDimg, hSimg]
  exact Nat.lambekMoser_partition_tribOne

private lemma cand_check1 {n : ℕ} (hn : 1 ≤ n) :
    IsGood candX candY n (candX n) (candY n) := by
  have hxpos : 0 < candX n := by rw [candX_eq hn]; omega
  have hxy : candX n < candY n := candX_lt_candY hn
  obtain ⟨hdisj, _⟩ := cand_partition_val
  obtain ⟨hdisjDS, _⟩ := cand_partition_diffSum
  refine ⟨hxpos, hxy, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk1 hk2
  · exact ne_of_gt (candX_strictMonoOn hk1 hn hk2)
  · intro heq; exact Set.disjoint_left.mp hdisj ⟨k, hk1, heq.symm⟩ ⟨n, hn, rfl⟩
  · intro heq; exact Set.disjoint_left.mp hdisj ⟨n, hn, rfl⟩ ⟨k, hk1, heq.symm⟩
  · exact ne_of_gt (candY_strictMonoOn hk1 hn hk2)
  · exact ne_of_gt (cand_diff_strictMonoOn hk1 hn hk2)
  · intro heq; exact Set.disjoint_left.mp hdisjDS ⟨n, hn, rfl⟩ ⟨k, hk1, heq.symm⟩

private lemma cand_check2 {n x y : ℕ} (hn : 1 ≤ n) (hg : IsGood candX candY n x y) :
    candX n ≤ x := by
  by_contra! hlt
  have hmem : x ∈ Set.Ici 1 := hg.1
  rw [← cand_partition_val.2] at hmem
  rcases hmem with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have hkn : k < n := by
      by_contra! hnk
      have hle : candX n ≤ candX k := candX_strictMonoOn.monotoneOn hn hk hnk
      omega
    exact hg.2.2.1 k hk hkn rfl
  · have hkn : k < n := by
      by_contra! hnk
      have hle : candY n ≤ candY k := candY_strictMonoOn.monotoneOn hn hk hnk
      have hxy := candX_lt_candY hn
      omega
    exact hg.2.2.2.2.1 k hk hkn rfl

private lemma cand_check3 {n y : ℕ} (hn : 1 ≤ n) (hg : IsGood candX candY n (candX n) y) :
    candY n ≤ y := by
  by_contra! hlt
  have hxy := hg.2.1
  have hmem : y - candX n ∈ Set.Ici 1 := by simp only [Set.mem_Ici]; omega
  rw [← cand_partition_diffSum.2] at hmem
  rcases hmem with ⟨k, hk, hdk⟩ | ⟨k, hk, hdk⟩
  · have hkn : k < n := by
      by_contra! hnk
      have hle : candY n - candX n ≤ candY k - candX k :=
        cand_diff_strictMonoOn.monotoneOn hn hk hnk
      have hxy_n : candX n < candY n := candX_lt_candY hn
      have hxy_k : candX k < candY k := candX_lt_candY hk
      have hlt' : y - candX n < candY n - candX n := by omega
      have hdk' : y - candX n = candY k - candX k := hdk.symm
      omega
    exact hg.2.2.2.2.2.2.1 k hk hkn hdk.symm
  · have hkn : k < n := by
      by_contra! hnk
      have hle : candY n + candX n ≤ candY k + candX k :=
        cand_sum_strictMonoOn.monotoneOn hn hk hnk
      have hxpos : 0 < candX n := by rw [candX_eq hn]; omega
      have hxy_n : candX n < candY n := candX_lt_candY hn
      have hlt' : y - candX n < candY n - candX n := by omega
      have hdk' : y - candX n = candY k + candX k := hdk.symm
      omega
    exact hg.2.2.2.2.2.2.2 k hk hkn hdk.symm

private lemma gamePair_eq_cand : ∀ n : ℕ, candX n = gameX n ∧ candY n = gameY n :=
  eq_gamePair_of_spec ⟨rfl, rfl⟩
    ⟨by simp [candX], by rw [candY_eq (by decide), List.tribZeroPos_one]⟩
    (fun _ hn ↦ cand_check1 hn) (fun _ _ _ hn hg ↦ cand_check2 hn hg)
    (fun _ _ hn hg ↦ cand_check3 hn hg)

/-- Exact closed-form evaluation of `gameX n` in terms of `List.tribZeroCount` (Theorem 9). -/
theorem gameX_eq_tribZeroCount {n : ℕ} (hn : 1 ≤ n) :
    gameX n = List.tribZeroCount (n - 1) + n := by
  rw [← (gamePair_eq_cand n).1, candX_eq hn]

/-- Exact closed-form evaluation of `gameY n` in terms of `List.tribZeroPos` (Theorem 8). -/
theorem gameY_eq_tribZeroPos {n : ℕ} (hn : 1 ≤ n) :
    gameY n = List.tribZeroPos n + n := by
  rw [← (gamePair_eq_cand n).2, candY_eq hn]

/-- **Theorem 8**: for all `n ≥ 1`, `Y(n) = a(n) + n`, where `a = List.tribZeroPos`. -/
theorem theorem8_formula {n : ℕ} (hn : 1 ≤ n) : gameY n = List.tribZeroPos n + n :=
  gameY_eq_tribZeroPos hn

/-- **Theorem 9**: for all `n ≥ 1`, `X(n) = D_{n-1} + n`, where `D = List.tribZeroCount`. -/
theorem theorem9_formula {n : ℕ} (hn : 1 ≤ n) : gameX n = List.tribZeroCount (n - 1) + n :=
  gameX_eq_tribZeroCount hn

/-- Positivity and strict ordering `0 < gameX n < gameY n` for `1 ≤ n`. -/
theorem gameX_pos_and_lt_gameY {n : ℕ} (hn : 1 ≤ n) :
    0 < gameX n ∧ gameX n < gameY n := by
  rw [← (gamePair_eq_cand n).1, ← (gamePair_eq_cand n).2]
  exact ⟨by rw [candX_eq hn]; omega, candX_lt_candY hn⟩

/-- **Theorem 6**: `{X(n) | n ≥ 1}` and `{Y(n) | n ≥ 1}` form a disjoint partition of
`{1, 2, ...}`. -/
theorem theorem6_partition :
    Disjoint (gameX '' Set.Ici 1) (gameY '' Set.Ici 1) ∧
      (gameX '' Set.Ici 1) ∪ (gameY '' Set.Ici 1) = Set.Ici 1 := by
  have hX : gameX '' Set.Ici 1 = candX '' Set.Ici 1 := by
    ext x; exact exists_congr fun k ↦ and_congr_right fun _ ↦ by rw [(gamePair_eq_cand k).1]
  have hY : gameY '' Set.Ici 1 = candY '' Set.Ici 1 := by
    ext y; exact exists_congr fun k ↦ and_congr_right fun _ ↦ by rw [(gamePair_eq_cand k).2]
  rw [hX, hY]
  exact cand_partition_val

/-- **Theorem 7**: `{Y(n) - X(n) | n ≥ 1}` and `{Y(n) + X(n) | n ≥ 1}` form a disjoint partition
of `{1, 2, ...}`. -/
theorem theorem7_partition :
    Disjoint ((fun n ↦ gameY n - gameX n) '' Set.Ici 1)
        ((fun n ↦ gameY n + gameX n) '' Set.Ici 1) ∧
      ((fun n ↦ gameY n - gameX n) '' Set.Ici 1) ∪
        ((fun n ↦ gameY n + gameX n) '' Set.Ici 1) = Set.Ici 1 := by
  have hD : (fun n ↦ gameY n - gameX n) '' Set.Ici 1 =
      (fun n ↦ candY n - candX n) '' Set.Ici 1 := by
    ext d; exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
      dsimp only; rw [(gamePair_eq_cand k).1, (gamePair_eq_cand k).2]
  have hS : (fun n ↦ gameY n + gameX n) '' Set.Ici 1 =
      (fun n ↦ candY n + candX n) '' Set.Ici 1 := by
    ext s; exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
      dsimp only; rw [(gamePair_eq_cand k).1, (gamePair_eq_cand k).2]
  rw [hD, hS]
  exact cand_partition_diffSum

/-- **Theorem 10(a)**: `X(n) = b(n) - a(n)` for all `n ≥ 0`, with `a(n) ≤ b(n)` un-truncated. -/
theorem theorem10_parta (n : ℕ) :
    gameX n = List.tribOnePos n - List.tribZeroPos n ∧
      List.tribZeroPos n ≤ List.tribOnePos n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : n ≠ 0 := Nat.ne_of_gt hn
    rw [gameX_eq_tribZeroCount hn, List.tribZeroPos_eq_tribShift, List.tribOnePos_eq_tribShift,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      List.tribShift_eq_add_tribZeroCount_tribOneCount (Nat.tribShift (n - 1)),
      List.tribZeroCount_tribShift, List.tribOneCount_tribShift,
      List.tribShift_eq_add_tribZeroCount_tribOneCount]
    omega

/-- **Theorem 10(b)**: `Y(n) = c(n) - b(n)` for all `n ≥ 0`, with `b(n) ≤ c(n)` un-truncated. -/
theorem theorem10_partb (n : ℕ) :
    gameY n = List.tribTwoPos n - List.tribOnePos n ∧
      List.tribOnePos n ≤ List.tribTwoPos n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : n ≠ 0 := Nat.ne_of_gt hn
    rw [gameY_eq_tribZeroPos hn, List.tribZeroPos_eq_tribShift, List.tribOnePos_eq_tribShift,
      List.tribTwoPos_eq_tribShift, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      List.tribShift_eq_add_tribZeroCount_tribOneCount (Nat.tribShift (Nat.tribShift (n - 1))),
      List.tribZeroCount_tribShift, List.tribOneCount_tribShift, List.tribZeroCount_tribShift,
      List.tribShift_eq_add_tribZeroCount_tribOneCount (Nat.tribShift (n - 1)),
      List.tribZeroCount_tribShift, List.tribOneCount_tribShift]
    omega

/-- Exact value of `gameY n - gameX n` for `1 ≤ n` in terms of `List.tribOneCount`. -/
theorem gameY_sub_gameX_eq {n : ℕ} (hn : 1 ≤ n) :
    gameY n - gameX n = n + List.tribOneCount (n - 1) := by
  rw [← (gamePair_eq_cand n).1, ← (gamePair_eq_cand n).2]
  exact candY_sub_candX hn

/-- Exact value of `gameY n + gameX n` for `1 ≤ n` in terms of `List.tribOnePos`. -/
theorem gameY_add_gameX_eq {n : ℕ} (hn : 1 ≤ n) :
    gameY n + gameX n = n + List.tribOnePos n := by
  rw [← (gamePair_eq_cand n).1, ← (gamePair_eq_cand n).2]
  exact candY_add_candX hn

/-- Strict monotonicity of `gameX` on `ℕ`. -/
theorem gameX_strictMono : StrictMono gameX := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [gameX_zero]; exact (gameX_pos_and_lt_gameY hab).1
  · rw [← (gamePair_eq_cand a).1, ← (gamePair_eq_cand b).1]
    exact candX_strictMonoOn ha (ha.trans hab) hab

/-- Strict monotonicity of `gameY` on `ℕ`. -/
theorem gameY_strictMono : StrictMono gameY := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [gameY_zero]
    exact lt_trans (gameX_pos_and_lt_gameY hab).1 (gameX_pos_and_lt_gameY hab).2
  · rw [← (gamePair_eq_cand a).2, ← (gamePair_eq_cand b).2]
    exact candY_strictMonoOn ha (ha.trans hab) hab

/-- `gameX n ≥ n` for all `n : ℕ`. -/
theorem le_gameX (n : ℕ) : n ≤ gameX n :=
  gameX_strictMono.id_le n

/-- `gameY n ≥ n` for all `n : ℕ`. -/
theorem le_gameY (n : ℕ) : n ≤ gameY n :=
  gameY_strictMono.id_le n

/-! ### 5. Section 5 definitions: difference/sum predicates, characteristic sequences, Rust claim -/

/-- Walnut difference relation `diff(n, t)` asserting `t = Y(n) - X(n)`. -/
def diffPred (n t : ℕ) : Prop :=
  t = gameY n - gameX n

/-- Walnut sum relation `sum(n, t)` asserting `t = X(n) + Y(n)`. -/
def sumPred (n t : ℕ) : Prop :=
  t = gameX n + gameY n

/-- Characteristic sequence `β(n)` of `{X(i) | i ≥ 0}` taking values in `Fin 2`. -/
def betaSeq (n : ℕ) : Fin 2 :=
  if (List.range (n + 1)).any (fun i ↦ decide (gameX i = n)) then 1 else 0

/-- Characteristic sequence `γ(n)` of `{Y(i) | i ≥ 0}` taking values in `Fin 2`. -/
def gammaSeq (n : ℕ) : Fin 2 :=
  if (List.range (n + 1)).any (fun i ↦ decide (gameY i = n)) then 1 else 0

/-- Characterization `betaSeq n = 1 ↔ n ∈ Set.range gameX`. -/
@[simp]
theorem betaSeq_eq_one_iff (n : ℕ) : betaSeq n = 1 ↔ n ∈ Set.range gameX := by
  simp only [betaSeq]
  split_ifs with h
  · simp only [true_iff, Set.mem_range]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    rcases h with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · simp only [Fin.zero_ne_one, false_iff, Set.mem_range, not_exists]
    intro i hi
    apply h
    rw [List.any_eq_true]
    refine ⟨i, List.mem_range.mpr ?_, decide_eq_true hi⟩
    have := le_gameX i
    omega

/-- Characterization `betaSeq n = 0 ↔ n ∉ Set.range gameX`. -/
@[simp]
theorem betaSeq_eq_zero_iff (n : ℕ) : betaSeq n = 0 ↔ n ∉ Set.range gameX := by
  rw [← betaSeq_eq_one_iff]
  rcases h : betaSeq n with ⟨v, hv⟩
  interval_cases v <;> simp

/-- Characterization `gammaSeq n = 1 ↔ n ∈ Set.range gameY`. -/
@[simp]
theorem gammaSeq_eq_one_iff (n : ℕ) : gammaSeq n = 1 ↔ n ∈ Set.range gameY := by
  simp only [gammaSeq]
  split_ifs with h
  · simp only [true_iff, Set.mem_range]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    rcases h with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · simp only [Fin.zero_ne_one, false_iff, Set.mem_range, not_exists]
    intro i hi
    apply h
    rw [List.any_eq_true]
    refine ⟨i, List.mem_range.mpr ?_, decide_eq_true hi⟩
    have := le_gameY i
    omega

/-- Characterization `gammaSeq n = 0 ↔ n ∉ Set.range gameY`. -/
@[simp]
theorem gammaSeq_eq_zero_iff (n : ℕ) : gammaSeq n = 0 ↔ n ∉ Set.range gameY := by
  rw [← gammaSeq_eq_one_iff]
  rcases h : gammaSeq n with ⟨v, hv⟩
  interval_cases v <;> simp

/-- On `n = 0`, `betaSeq 0 = 1`. -/
@[simp] theorem betaSeq_zero : betaSeq 0 = 1 :=
  (betaSeq_eq_one_iff 0).mpr ⟨0, gameX_zero⟩

/-- On `n = 0`, `gammaSeq 0 = 1`. -/
@[simp] theorem gammaSeq_zero : gammaSeq 0 = 1 :=
  (gammaSeq_eq_one_iff 0).mpr ⟨0, gameY_zero⟩

/-- Complementary relation between `betaSeq` and `gammaSeq` on positive integers `1 ≤ n`. -/
theorem gammaSeq_eq_one_sub_betaSeq {n : ℕ} (hn : 1 ≤ n) :
    gammaSeq n = 1 - betaSeq n := by
  have hmem : n ∈ Set.Ici 1 := hn
  rw [← theorem6_partition.2] at hmem
  rcases hmem with ⟨i, hi, hix⟩ | ⟨j, hj, hjy⟩
  · have hb : betaSeq n = 1 := (betaSeq_eq_one_iff n).mpr ⟨i, hix⟩
    have hg : gammaSeq n = 0 := (gammaSeq_eq_zero_iff n).mpr fun ⟨j, hjy⟩ ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp at hjy; omega
      · exact Set.disjoint_left.mp theorem6_partition.1 ⟨i, hi, hix⟩ ⟨j, hjpos, hjy⟩
    rw [hb, hg]; decide
  · have hg : gammaSeq n = 1 := (gammaSeq_eq_one_iff n).mpr ⟨j, hjy⟩
    have hb : betaSeq n = 0 := (betaSeq_eq_zero_iff n).mpr fun ⟨i, hix⟩ ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp at hix; omega
      · exact Set.disjoint_left.mp theorem6_partition.1 ⟨i, hipos, hix⟩ ⟨j, hj, hjy⟩
    rw [hb, hg]; decide

/-- Pointwise relation `X(Y(n)) + Y(X(n)) = 2 X(n) + 2 Y(n) - 1` from Rust's conjecture. -/
def rustProp (n : ℕ) : Prop :=
  gameX (gameY n) + gameY (gameX n) = 2 * gameX n + 2 * gameY n - 1

/-- Definitional expansion of `rustProp`. -/
theorem rustProp_def (n : ℕ) :
    rustProp n = (gameX (gameY n) + gameY (gameX n) = 2 * gameX n + 2 * gameY n - 1) := rfl

end Papers.arxiv_2210_03996
