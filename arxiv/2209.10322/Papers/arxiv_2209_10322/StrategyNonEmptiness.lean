module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.SNEMembership
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Lemma `Lem:qbf` and Theorem `thm:sne`: `SNE` is `PSPACE`-complete

Formalizes the polynomial-time reduction from Quantified Boolean Formulas in prenex CNF (`QBF`)
to Strategy Non-Emptiness (`SNE`) from Section 5 of `arXiv:2209.10322` (Lemma `Lem:qbf`,
`main.tex:980-1085`), and combines it with `SNE_mem_PSPACE` to prove Theorem `thm:sne`:

## Main definitions

* `Papers.arxiv_2209_10322.QBFInstance`, `Papers.arxiv_2209_10322.encQBFInstance`,
  `Papers.arxiv_2209_10322.QBFProblem`: prenex CNF quantified Boolean formulas
  (`main.tex:980-984`).
* `Papers.arxiv_2209_10322.qbfToSNE`: polynomial-time reduction of `QBFProblem` to `SNE`.

## Main results

* `Papers.arxiv_2209_10322.polyTimeReducible_QBF_SNE`: Lemma `Lem:qbf` (`QBF ≤_p SNE`).
* `Papers.arxiv_2209_10322.polyTimeReducible_TQBFCNF_QBF`: `TQBFCNF ≤_p QBF`.
* `Papers.arxiv_2209_10322.SNE_pspaceHard`, `Papers.arxiv_2209_10322.SNE_pspaceComplete`:
  Theorem `thm:sne` (`SNE` is `PSPACE`-complete).
-/

public section

namespace Papers.arxiv_2209_10322

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

/-! ### `QBFProblem` and Lemma `Lem:qbf` (`QBF ≤_p SNE`) -/

section QBFReduction

/-- An instance of `QBF` (Section 5, `main.tex:980-984`): a list of quantifiers `(isEx, var)`
(`true` for `∃`, `false` for `∀`) followed by a CNF matrix `ψ`. -/
@[ext]
structure QBFInstance : Type where
  /-- Quantifier prefix `Q₁ x₁, …, Qₙ xₙ` (`true` = `∃`, `false` = `∀`). -/
  quantifiers : List (Bool × ℕ)
  /-- Quantifier-free matrix `ψ` in conjunctive normal form. -/
  matrix : CNF ℕ
  deriving DecidableEq

/-- Standard binary encoding of `QBFInstance`. -/
def encQBFInstance : QBFInstance ↪ List Bool :=
  (⟨fun x => (x.quantifiers, x.matrix), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]⟩ : QBFInstance ↪ List (Bool × ℕ) × CNF ℕ).trans
    (encPair (encList (encPair encBool encNat)) encCNF)

/-- Explicit formula for `encQBFInstance`. -/
theorem encQBFInstance_apply (x : QBFInstance) :
    encQBFInstance x =
      encPair (encList (encPair encBool encNat)) encCNF (x.quantifiers, x.matrix) := by rfl

/-- The `QBF ℕ` formula represented by a `QBFInstance`. -/
@[expose]
def qbfFromPrefix (qs : List (Bool × ℕ)) (φ : QBF ℕ) : QBF ℕ :=
  qs.foldr (fun q ψ => if q.1 then .ex q.2 ψ else .all q.2 ψ) φ

/-- The **Quantified Boolean Formula problem `QBF`** (`main.tex:980-984`): closed true prenex CNF
formulas. -/
@[expose]
def QBFProblem : Set QBFInstance :=
  {x | qbfFromPrefix x.quantifiers (QBF.ofCNF x.matrix) ∈ TQBF}

private theorem mem_freeVars_qbfFromPrefix (qs : List (Bool × ℕ)) (φ : QBF ℕ) (v : ℕ) :
    v ∈ (qbfFromPrefix qs φ).freeVars ↔ v ∈ φ.freeVars ∧ v ∉ qs.map Prod.snd := by
  induction qs with
  | nil => simp [qbfFromPrefix]
  | cons q qs ih =>
    simp only [qbfFromPrefix, List.foldr_cons, List.map_cons, List.mem_cons, not_or] at ih ⊢
    cases q.1
    · simp only [Bool.false_eq_true, ↓reduceIte, QBF.freeVars_all, Finset.mem_erase, ih]
      tauto
    · simp only [↓reduceIte, QBF.freeVars_ex, Finset.mem_erase, ih]
      tauto

private theorem closed_qbfFromPrefix_ofCNF_iff (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfFromPrefix qs (QBF.ofCNF ψ)).Closed ↔ ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ qs.map Prod.snd := by
  simp only [QBF.Closed, Finset.eq_empty_iff_forall_notMem, mem_freeVars_qbfFromPrefix,
    QBF.mem_freeVars_ofCNF, CNF.vars, List.mem_map, List.mem_flatten, not_and, not_not]
  exact ⟨fun h c hc l hl => h l.1 ⟨l, ⟨c, hc, hl⟩, rfl⟩,
    fun h _ ⟨l, ⟨c, hc, hl⟩, he⟩ => he ▸ h c hc l hl⟩

/-- Fixed trivially-true `SNE` instance (1 state satisfying `start`, leaf `start`). -/
@[expose]
def trivialTrueSNE : SNEInstance :=
  ⟨⟨[[0]], 0, 0, [[[0]]]⟩, .leaf (.var 0)⟩

/-- Fixed trivially-false `SNE` instance (1 state, leaf `⊥`). -/
@[expose]
def trivialFalseSNE : SNEInstance :=
  ⟨⟨[[]], 0, 0, [[[0]]]⟩, .leaf .bot⟩

private theorem trivialTrueSNE_mem_SNE : trivialTrueSNE ∈ SNE := by
  rw [mem_SNE, strategySemantics_nonempty_iff_winningGame]
  refine ⟨⟨0, by simp [trivialTrueSNE]⟩, ?_⟩
  have hwin0 : WinningGame trivialTrueSNE.arena.toGameArena trivialTrueSNE.tree 0
      [⟨0, by simp [trivialTrueSNE]⟩] := by
    change [⟨0, _⟩] ∈ pathSemantics trivialTrueSNE.arena.toGameArena.toTransitionSystem
      (.leaf (.var 0))
    rw [mem_pathSemantics_leaf]
    exact ⟨IsStepChain.singleton _, by
      simp [TransitionSystem.satisfies_iff, BoolFormula.satisfies_var,
        GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val, trivialTrueSNE]⟩
  exact hwin0.mono (Nat.zero_le _)

private theorem trivialFalseSNE_notMem_SNE : trivialFalseSNE ∉ SNE := by
  intro hne
  obtain ⟨T, ⟨_, hfin, hleaves⟩⟩ := hne
  obtain ⟨w, hw, -⟩ := STree.exists_leaf_of_mem_words hfin T.root_mem_words
  have hsem : w ∈ pathSemantics trivialFalseSNE.arena.toGameArena.toTransitionSystem (.leaf .bot) :=
    hleaves hw
  rw [mem_pathSemantics_leaf] at hsem
  exact hsem.2

/-- Turn-based `2 × 2` transition matrix for a position owned by Attacker (`isEx = true`) or
Defender (`isEx = false`), moving to `tPos` on action `1` and `fPos` on action `0`. -/
@[expose]
def qbfTurnRow (isEx : Bool) (tPos fPos : ℕ) : List (List ℕ) :=
  if isEx then [[fPos, fPos], [tPos, tPos]] else [[fPos, tPos], [fPos, tPos]]

/-- Propositional valuation table for the QBF-to-SNE arena (`main.tex:1069-1071`), activating
clause propositions at the last quantifier index binding each variable. -/
@[expose]
def qbfArenaVal (qs : List (Bool × ℕ)) (ψ : CNF ℕ) : List (List ℕ) :=
  let vs := qs.map Prod.snd
  [0] :: (List.range qs.length).flatMap fun i =>
    let v := (qs.getD i (true, 0)).2
    let isLast := !(vs.drop (i + 1)).contains v
    let posClauses :=
      if isLast then
        ((List.range ψ.length).filter fun j => (ψ.getD j []).contains (v, true)).map (· + 1)
      else []
    let negClauses :=
      if isLast then
        ((List.range ψ.length).filter fun j => (ψ.getD j []).contains (v, false)).map (· + 1)
      else []
    [posClauses, negClauses]

/-- Transition table for the QBF-to-SNE arena (`main.tex:1065-1068`). -/
@[expose]
def qbfArenaTrans (qs : List (Bool × ℕ)) : List (List (List ℕ)) :=
  qbfTurnRow (qs.getD 0 (true, 0)).1 1 2 ::
    (List.range qs.length).flatMap fun i =>
      if decide (i + 1 < qs.length) then
        let row := qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
        [row, row]
      else
        [[[2 * i + 1, 2 * i + 1], [2 * i + 1, 2 * i + 1]],
         [[2 * i + 2, 2 * i + 2], [2 * i + 2, 2 * i + 2]]]

/-- Concrete game arena built from a `QBFInstance` in Lemma `Lem:qbf`. -/
@[expose]
def qbfArena (qs : List (Bool × ℕ)) (ψ : CNF ℕ) : ConcreteGameArena :=
  ⟨qbfArenaVal qs ψ, 1, 1, qbfArenaTrans qs⟩

/-- Check whether every literal in `ψ` is bound by `qs`. -/
@[expose]
def isClosedQBF (x : QBFInstance) : Bool :=
  let vs := x.quantifiers.map Prod.snd
  x.matrix.all fun c => c.all fun l => vs.contains l.1

/-- **Polynomial-time reduction from `QBF` to `SNE`** (Lemma `Lem:qbf`, `main.tex:1061-1083`). -/
@[expose]
def qbfToSNE (x : QBFInstance) : SNEInstance :=
  if !isClosedQBF x then
    trivialFalseSNE
  else if x.matrix.isEmpty then
    trivialTrueSNE
  else if x.quantifiers.isEmpty then
    trivialFalseSNE
  else
    ⟨qbfArena x.quantifiers x.matrix, sandAndTree x.matrix.length⟩

/-! ### Correctness of `qbfToSNE` -/

private theorem length_flatMap_pair {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun a => [f a, g a]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]; omega

private theorem getElem_flatMap_pair_even {α β : Type*} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun a => [f a, g a])[2 * i]'(by rw [length_flatMap_pair]; omega) = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hidx : 2 * (i + 1) = (2 * i) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private theorem getElem_flatMap_pair_odd {α β : Type*} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun a => [f a, g a])[2 * i + 1]'(by rw [length_flatMap_pair]; omega) = g l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private theorem length_qbfArenaVal (qs : List (Bool × ℕ)) (ψ : CNF ℕ) :
    (qbfArenaVal qs ψ).length = 2 * qs.length + 1 := by
  simp only [qbfArenaVal, List.length_cons, length_flatMap_pair, List.length_range]

private theorem length_qbfArenaTrans (qs : List (Bool × ℕ)) :
    (qbfArenaTrans qs).length = 2 * qs.length + 1 := by
  have hbody : (List.range qs.length).flatMap (fun i =>
      if decide (i + 1 < qs.length) then
        let row := qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
        [row, row]
      else
        [[[2 * i + 1, 2 * i + 1], [2 * i + 1, 2 * i + 1]],
         [[2 * i + 2, 2 * i + 2], [2 * i + 2, 2 * i + 2]]]) =
      (List.range qs.length).flatMap fun i =>
        [if decide (i + 1 < qs.length) then
            qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
          else [[2 * i + 1, 2 * i + 1], [2 * i + 1, 2 * i + 1]],
         if decide (i + 1 < qs.length) then
            qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
          else [[2 * i + 2, 2 * i + 2], [2 * i + 2, 2 * i + 2]]] := by
    refine List.flatMap_congr fun i _ => ?_
    split_ifs <;> rfl
  simp only [qbfArenaTrans, List.length_cons, hbody, length_flatMap_pair, List.length_range]

private theorem qbfArenaVal_getElem_pos (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (i : ℕ) (hi : i < qs.length) :
    (qbfArenaVal qs ψ)[2 * i + 1]'(by rw [length_qbfArenaVal]; omega) =
      if !((qs.map Prod.snd).drop (i + 1)).contains qs[i].2 then
        ((List.range ψ.length).filter fun j => (ψ.getD j []).contains (qs[i].2, true)).map (· + 1)
      else [] := by
  simp only [qbfArenaVal, List.getElem_cons_succ]
  have h := getElem_flatMap_pair_even (List.range qs.length)
    (fun i =>
      if !((qs.map Prod.snd).drop (i + 1)).contains (qs.getD i (true, 0)).2 then
        ((List.range ψ.length).filter fun j =>
          (ψ.getD j []).contains ((qs.getD i (true, 0)).2, true)).map (· + 1)
      else [])
    (fun i =>
      if !((qs.map Prod.snd).drop (i + 1)).contains (qs.getD i (true, 0)).2 then
        ((List.range ψ.length).filter fun j =>
          (ψ.getD j []).contains ((qs.getD i (true, 0)).2, false)).map (· + 1)
      else [])
    i (by simp [hi])
  simpa only [List.getElem_range, List.getD_eq_getElem _ _ hi] using h

private theorem qbfArenaVal_getElem_neg (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (i : ℕ) (hi : i < qs.length) :
    (qbfArenaVal qs ψ)[2 * i + 2]'(by rw [length_qbfArenaVal]; omega) =
      if !((qs.map Prod.snd).drop (i + 1)).contains qs[i].2 then
        ((List.range ψ.length).filter fun j => (ψ.getD j []).contains (qs[i].2, false)).map (· + 1)
      else [] := by
  simp only [qbfArenaVal, List.getElem_cons_succ]
  have h := getElem_flatMap_pair_odd (List.range qs.length)
    (fun i =>
      if !((qs.map Prod.snd).drop (i + 1)).contains (qs.getD i (true, 0)).2 then
        ((List.range ψ.length).filter fun j =>
          (ψ.getD j []).contains ((qs.getD i (true, 0)).2, true)).map (· + 1)
      else [])
    (fun i =>
      if !((qs.map Prod.snd).drop (i + 1)).contains (qs.getD i (true, 0)).2 then
        ((List.range ψ.length).filter fun j =>
          (ψ.getD j []).contains ((qs.getD i (true, 0)).2, false)).map (· + 1)
      else [])
    i (by simp [hi])
  simpa only [List.getElem_range, List.getD_eq_getElem _ _ hi] using h

private theorem qbfArena_start_iff (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (s : Fin (qbfArena qs ψ).val.length) :
    0 ∈ (qbfArena qs ψ).toGameArena.toTransitionSystem.val s ↔
      s = ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩ := by
  rcases s with ⟨sv, hsv⟩
  simp only [GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val, qbfArena,
    Fin.ext_iff]
  cases sv with
  | zero => simp [qbfArenaVal]
  | succ k =>
    have hlt : k + 1 < 2 * qs.length + 1 := by
      simp only [qbfArena, length_qbfArenaVal] at hsv; omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    by_cases hev : k % 2 = 0
    · set i := k / 2
      have hk : k + 1 = 2 * i + 1 := by omega
      have hi : i < qs.length := by omega
      rw [show (qbfArenaVal qs ψ)[k + 1]'(by rw [length_qbfArenaVal]; omega) =
        (qbfArenaVal qs ψ)[2 * i + 1]'(by rw [length_qbfArenaVal]; omega) by congr 1]
      rw [qbfArenaVal_getElem_pos qs ψ i hi]
      split_ifs <;> simp
    · set i := k / 2
      have hk : k + 1 = 2 * i + 2 := by omega
      have hi : i < qs.length := by omega
      rw [show (qbfArenaVal qs ψ)[k + 1]'(by rw [length_qbfArenaVal]; omega) =
        (qbfArenaVal qs ψ)[2 * i + 2]'(by rw [length_qbfArenaVal]; omega) by congr 1]
      rw [qbfArenaVal_getElem_neg qs ψ i hi]
      split_ifs <;> simp

private theorem qbfTurnRow_lookup (isEx : Bool) (tPos fPos : ℕ) (a₁ a₂ : Fin 2) :
    ((qbfTurnRow isEx tPos fPos).getD a₁.val []).getD a₂.val 0 =
      if (if isEx then a₁.val == 1 else a₂.val == 1) then tPos else fPos := by
  fin_cases a₁ <;> fin_cases a₂ <;> cases isEx <;> rfl

private theorem qbfArenaTrans_getElem_step (qs : List (Bool × ℕ)) (i : ℕ) (hi : i < qs.length) :
    (qbfArenaTrans qs)[2 * i + 1]'(by rw [length_qbfArenaTrans]; omega) =
      (if decide (i + 1 < qs.length) then
        qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
      else [[2 * i + 1, 2 * i + 1], [2 * i + 1, 2 * i + 1]]) ∧
    (qbfArenaTrans qs)[2 * i + 2]'(by rw [length_qbfArenaTrans]; omega) =
      (if decide (i + 1 < qs.length) then
        qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
      else [[2 * i + 2, 2 * i + 2], [2 * i + 2, 2 * i + 2]]) := by
  let f : ℕ → List (List ℕ) := fun j =>
    if decide (j + 1 < qs.length) then
      qbfTurnRow (qs.getD (j + 1) (true, 0)).1 (2 * (j + 1) + 1) (2 * (j + 1) + 2)
    else [[2 * j + 1, 2 * j + 1], [2 * j + 1, 2 * j + 1]]
  let g : ℕ → List (List ℕ) := fun j =>
    if decide (j + 1 < qs.length) then
      qbfTurnRow (qs.getD (j + 1) (true, 0)).1 (2 * (j + 1) + 1) (2 * (j + 1) + 2)
    else [[2 * j + 2, 2 * j + 2], [2 * j + 2, 2 * j + 2]]
  have hbody : (List.range qs.length).flatMap (fun i =>
      if decide (i + 1 < qs.length) then
        let row := qbfTurnRow (qs.getD (i + 1) (true, 0)).1 (2 * (i + 1) + 1) (2 * (i + 1) + 2)
        [row, row]
      else
        [[[2 * i + 1, 2 * i + 1], [2 * i + 1, 2 * i + 1]],
         [[2 * i + 2, 2 * i + 2], [2 * i + 2, 2 * i + 2]]]) =
      (List.range qs.length).flatMap fun j => [f j, g j] := by
    refine List.flatMap_congr fun j _ => ?_
    simp only [f, g]
    split_ifs <;> rfl
  constructor
  · simp only [qbfArenaTrans, List.getElem_cons_succ, hbody]
    have h := getElem_flatMap_pair_even (List.range qs.length) f g i (by simp [hi])
    simp only [List.getElem_range] at h
    exact h
  · simp only [qbfArenaTrans, List.getElem_cons_succ, hbody]
    have h := getElem_flatMap_pair_odd (List.range qs.length) f g i (by simp [hi])
    simp only [List.getElem_range] at h
    exact h

private theorem qbfArena_stepPos_zero (qs : List (Bool × ℕ)) (ψ : CNF ℕ) (hqs : 0 < qs.length)
    (a₁ a₂ : Fin 2) :
    (qbfArena qs ψ).stepPos 0 a₁.val a₂.val =
      if (if qs[0].1 then a₁.val == 1 else a₂.val == 1) then 1 else 2 := by
  simp only [ConcreteGameArena.stepPos_eq, ConcreteGameArena.rawTrans_eq, qbfArena, qbfArenaTrans,
    List.getD_cons_zero, qbfTurnRow_lookup, List.getD_eq_getElem _ _ hqs, length_qbfArenaVal]
  fin_cases a₁ <;> fin_cases a₂ <;> cases qs[0].1 <;>
    simp only [↓reduceIte, Bool.false_eq_true, beq_self_eq_true, decide_eq_true_eq] <;>
    (split_ifs <;> omega)

private theorem qbfArena_stepPos_layer (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (i : ℕ) (hi : i + 1 < qs.length) (b : Bool) (a₁ a₂ : Fin 2) :
    (qbfArena qs ψ).stepPos (if b then 2 * i + 1 else 2 * i + 2) a₁.val a₂.val =
      if (if qs[i + 1].1 then a₁.val == 1 else a₂.val == 1) then
        2 * (i + 1) + 1
      else
        2 * (i + 1) + 2 := by
  have htr := qbfArenaTrans_getElem_step qs i (by omega)
  have hlt1 : 2 * i + 1 < (qbfArenaTrans qs).length := by rw [length_qbfArenaTrans]; omega
  have hlt2 : 2 * i + 2 < (qbfArenaTrans qs).length := by rw [length_qbfArenaTrans]; omega
  simp only [ConcreteGameArena.stepPos_eq, ConcreteGameArena.rawTrans_eq, qbfArena,
    length_qbfArenaVal]
  have h1 : 2 * (i + 1) + 1 < 2 * qs.length + 1 := by omega
  have h2 : 2 * (i + 1) + 2 < 2 * qs.length + 1 := by omega
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt2, htr.2,
      decide_eq_true hi, List.getD_eq_getElem _ _ hi, qbfTurnRow_lookup]
    cases (if qs[i + 1].1 then a₁.val == 1 else a₂.val == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, h2, decide_true]
    · simp only [↓reduceIte, h1, decide_true]
  · simp only [↓reduceIte, List.getD_eq_getElem _ _ hlt1, htr.1,
      decide_eq_true hi, List.getD_eq_getElem _ _ hi, qbfTurnRow_lookup]
    cases (if qs[i + 1].1 then a₁.val == 1 else a₂.val == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, h2, decide_true]
    · simp only [↓reduceIte, h1, decide_true]

private theorem qbfArena_stepPos_last (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (i : ℕ) (hi : i + 1 = qs.length) (b : Bool) (a₁ a₂ : Fin 2) :
    (qbfArena qs ψ).stepPos (if b then 2 * i + 1 else 2 * i + 2) a₁.val a₂.val =
      if b then 2 * i + 1 else 2 * i + 2 := by
  have htr := qbfArenaTrans_getElem_step qs i (by omega)
  have hlt1 : 2 * i + 1 < (qbfArenaTrans qs).length := by rw [length_qbfArenaTrans]; omega
  have hlt2 : 2 * i + 2 < (qbfArenaTrans qs).length := by rw [length_qbfArenaTrans]; omega
  have hnot : ¬(i + 1 < qs.length) := by omega
  simp only [ConcreteGameArena.stepPos_eq, ConcreteGameArena.rawTrans_eq, qbfArena,
    length_qbfArenaVal]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt2, htr.2,
      decide_eq_false hnot]
    fin_cases a₁ <;> fin_cases a₂ <;> simp <;> omega
  · simp only [↓reduceIte, List.getD_eq_getElem _ _ hlt1, htr.1,
      decide_eq_false hnot]
    fin_cases a₁ <;> fin_cases a₂ <;> simp <;> omega

private theorem qbfArena_no_in_zero (qs : List (Bool × ℕ)) (ψ : CNF ℕ) (hqs : 0 < qs.length)
    (s : Fin (qbfArena qs ψ).val.length) :
    ¬(qbfArena qs ψ).toGameArena.toTransitionSystem.trans s
      ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩ := by
  rintro ⟨a₁, a₂, heq⟩
  have hval : (qbfArena qs ψ).stepPos s.val a₁.val a₂.val = 0 := by
    simpa [ConcreteGameArena.toGameArena_trans_val] using congrArg Fin.val heq
  cases hs : s.val with
  | zero =>
    rw [hs, qbfArena_stepPos_zero qs ψ hqs a₁ a₂] at hval
    by_cases hc : (if qs[0].1 then a₁.val == 1 else a₂.val == 1) = true <;>
      simp [hc] at hval
  | succ k =>
    have hlt : k + 1 < 2 * qs.length + 1 := by
      have := s.isLt; simp only [qbfArena, length_qbfArenaVal] at this; omega
    set i := k / 2
    have hi : i < qs.length := by omega
    have hcases : k + 1 = if decide (k % 2 = 0) then 2 * i + 1 else 2 * i + 2 := by
      split_ifs with hmod
      · have := of_decide_eq_true hmod; omega
      · have : k % 2 ≠ 0 := by simpa using hmod
        omega
    rw [hs, hcases] at hval
    by_cases hlast : i + 1 < qs.length
    · rw [qbfArena_stepPos_layer qs ψ i hlast _ a₁ a₂] at hval
      by_cases hc : (if qs[i + 1].1 then a₁.val == 1 else a₂.val == 1) = true <;>
        simp [hc] at hval
    · rw [qbfArena_stepPos_last qs ψ i (by omega) _ a₁ a₂] at hval
      by_cases hc : k % 2 = 0 <;> simp [hc] at hval

/-- Sequence of positions `[0, u₀, …, u_{t-1}]` determined by Boolean choices `bs` of length
`t ≤ qs.length`. -/
private def qbfHist (qs : List (Bool × ℕ)) (ψ : CNF ℕ) (bs : List Bool)
    (hlen : bs.length ≤ qs.length) : List (Fin (qbfArena qs ψ).val.length) :=
  ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩ ::
    (List.range bs.length).attach.map fun ⟨i, hi⟩ =>
      ⟨if bs.getD i false then 2 * i + 1 else 2 * i + 2, by
        have hi' : i < bs.length := List.mem_range.mp hi
        simp only [qbfArena, length_qbfArenaVal]
        split_ifs <;> omega⟩

private theorem qbfHist_append (qs : List (Bool × ℕ)) (ψ : CNF ℕ) (bs : List Bool) (b : Bool)
    (hlen : (bs ++ [b]).length ≤ qs.length) :
    qbfHist qs ψ (bs ++ [b]) hlen =
      qbfHist qs ψ bs (by simp at hlen; omega) ++
        [⟨if b then 2 * bs.length + 1 else 2 * bs.length + 2, by
          simp only [qbfArena, length_qbfArenaVal]; simp at hlen; split_ifs <;> omega⟩] := by
  apply List.ext_getElem
  · simp [qbfHist]
  · intro idx h1 h2
    apply Fin.ext
    cases idx with
    | zero => simp [qbfHist]
    | succ r =>
      by_cases hr : r < bs.length
      · have hlt_lhs : r + 1 < (qbfHist qs ψ bs (by simp at hlen; omega)).length := by
          simp [qbfHist]; omega
        rw [List.getElem_append_left hlt_lhs]
        simp only [qbfHist, List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
          List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hr,
          List.getD_eq_getElem _ _ hr]
      · have hreq : r = bs.length := by
          simp only [qbfHist, List.length_cons, List.length_nil, List.length_map,
            List.length_attach, List.length_range, List.length_append] at h1
          omega
        subst hreq
        have hlen_l : (qbfHist qs ψ bs (by simp at hlen; omega)).length = bs.length + 1 := by
          simp [qbfHist]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero]
        simp only [qbfHist, List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
          List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
        simp

private theorem qbfHist_isPath (qs : List (Bool × ℕ)) (ψ : CNF ℕ) (hqs : 0 < qs.length)
    (bs : List Bool) (hlen : bs.length ≤ qs.length) :
    (qbfArena qs ψ).toGameArena.toTransitionSystem.IsPath (qbfHist qs ψ bs hlen) := by
  induction bs using List.reverseRecOn with
  | nil => exact IsStepChain.singleton _
  | append_singleton bs b ih =>
    have hlen_bs : bs.length ≤ qs.length := by simp at hlen; omega
    rw [qbfHist_append]
    have hih := ih hlen_bs
    refine hih.append_singleton ?_
    cases bs using List.reverseRecOn with
    | nil =>
      have hlast : (qbfHist qs ψ [] hlen_bs).getLast hih.ne_nil =
          ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩ := rfl
      rw [hlast]
      let act : Fin 2 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨act, act, Fin.ext ?_⟩
      change (qbfArena qs ψ).stepPos 0 act.val act.val = _
      rw [qbfArena_stepPos_zero qs ψ hqs]
      cases qs[0].1 <;> cases b <;> rfl
    | append_singleton bs' b' =>
      have hlt_layer : bs'.length + 1 < qs.length := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hne' : qbfHist qs ψ (bs' ++ [b']) hlen_bs ≠ [] := hih.ne_nil
      have hlast : (qbfHist qs ψ (bs' ++ [b']) hlen_bs).getLast hne' =
          ⟨if b' then 2 * bs'.length + 1 else 2 * bs'.length + 2, by
            simp only [qbfArena, length_qbfArenaVal]; split_ifs <;> omega⟩ := by
        simp [qbfHist_append]
      rw [hlast]
      let act : Fin 2 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨act, act, Fin.ext ?_⟩
      change (qbfArena qs ψ).stepPos
        (if b' then 2 * bs'.length + 1 else 2 * bs'.length + 2) act.val act.val = _
      simp only [List.length_append, List.length_singleton]
      rw [qbfArena_stepPos_layer qs ψ bs'.length hlt_layer b' act act]
      cases (qs[bs'.length + 1]'hlt_layer).1 <;> cases b <;> rfl

/-- Helper: when a variable `v` has its last occurrence in `vs` at index `i`, updating `σ` along
`vs` with `bs` assigns `v` the value `bs[i]`. -/
private theorem updates_eq_getElem_of_last (σ : ℕ → Bool) (vs : List ℕ) (bs : List Bool)
    (hlen : bs.length = vs.length) (i : ℕ) (hi : i < vs.length)
    (hlast : vs[i] ∉ vs.drop (i + 1)) :
    QBF.updates σ vs bs vs[i] = bs[i]'(by omega) := by
  induction vs generalizing σ bs i with
  | nil => simp at hi
  | cons v vs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hlast ⊢
        rw [QBF.updates, QBF.updates_of_notMem hlast, Function.update_self]
      | succ i =>
        simp only [List.getElem_cons_succ, List.drop_succ_cons] at hlast ⊢
        exact ih (Function.update σ v b) bs (by simpa using hlen) i (by simpa using hi) hlast

/-- Every variable occurring in `vs` has a unique last index in `vs`. -/
private theorem exists_last_index {α : Type*} (vs : List α) {v : α} (hv : v ∈ vs) :
    ∃ i, ∃ hi : i < vs.length, vs[i] = v ∧ v ∉ vs.drop (i + 1) := by
  classical
  induction vs with
  | nil => simp at hv
  | cons a as ih =>
    by_cases hmem : v ∈ as
    · obtain ⟨i, hi, hget, hnot⟩ := ih hmem
      exact ⟨i + 1, by simpa using hi, by simpa using hget, by simpa using hnot⟩
    · rcases List.mem_cons.mp hv with rfl | hmem'
      · exact ⟨0, by simp, rfl, by simpa using hmem⟩
      · exact (hmem hmem').elim

private theorem qbf_eval_fromPrefix_iff (qs : List (Bool × ℕ)) (ψ : CNF ℕ)
    (hclosed : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ qs.map Prod.snd)
    (hqs : 0 < qs.length) (hψ : 0 < ψ.length) :
    (qbfFromPrefix qs (QBF.ofCNF ψ)).eval (fun _ => false) = true ↔
      WinningGame (qbfArena qs ψ).toGameArena (sandAndTree ψ.length)
        (Fintype.card (Fin (qbfArena qs ψ).val.length) * (sandAndTree ψ.length).numLeaves - 1)
        [⟨0, by simp [qbfArena, length_qbfArenaVal]⟩] := by
  set G := qbfArena qs ψ
  set τ := sandAndTree ψ.length
  set vs := qs.map Prod.snd
  -- Clause `j` is satisfied along `bs` (of length `t ≤ qs.length`).
  let clauseSatAt (bs : List Bool) (j : ℕ) : Prop :=
    ∃ i, ∃ hi : i < bs.length, ∃ hiq : i < qs.length,
      qs[i].2 ∉ vs.drop (i + 1) ∧ (qs[i].2, bs[i]) ∈ ψ.getD j []
  have hval_mem_clause : ∀ (bs : List Bool) (hlen : bs.length ≤ qs.length)
      (j : ℕ) (hj : j < ψ.length),
      (∃ s ∈ qbfHist qs ψ bs hlen, (j + 1) ∈ G.toGameArena.toTransitionSystem.val s) ↔
        clauseSatAt bs j := by
    intro bs hlen j hj
    constructor
    · rintro ⟨s, hs, hmem⟩
      simp only [qbfHist, List.mem_cons, List.mem_map, List.mem_attach, true_and,
        Subtype.exists, List.mem_range] at hs
      rcases hs with rfl | ⟨i, hi, rfl⟩
      · simp [G, qbfArena, qbfArenaVal, GameArena.toTransitionSystem_val,
          ConcreteGameArena.mem_toGameArena_val] at hmem
      · have hiq : i < qs.length := by omega
        simp only [GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val,
          G, qbfArena] at hmem
        cases hb : bs.getD i false
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmem
          rw [qbfArenaVal_getElem_neg qs ψ i hiq] at hmem
          split_ifs at hmem with hlast
          · simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
              decide_eq_true_eq] at hmem
            obtain ⟨j', ⟨_, hlit⟩, hjeq⟩ := hmem
            have : j' = j := by omega
            subst this
            simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hlast
            rw [List.getD_eq_getElem _ _ hi] at hb
            exact ⟨i, hi, hiq, hlast, hb ▸ hlit⟩
          · simp at hmem
        · simp only [hb, ↓reduceIte] at hmem
          rw [qbfArenaVal_getElem_pos qs ψ i hiq] at hmem
          split_ifs at hmem with hlast
          · simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
              decide_eq_true_eq] at hmem
            obtain ⟨j', ⟨_, hlit⟩, hjeq⟩ := hmem
            have : j' = j := by omega
            subst this
            simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hlast
            rw [List.getD_eq_getElem _ _ hi] at hb
            exact ⟨i, hi, hiq, hlast, hb ▸ hlit⟩
          · simp at hmem
    · rintro ⟨i, hi, hiq, hlast, hlit⟩
      refine ⟨⟨if bs.getD i false then 2 * i + 1 else 2 * i + 2, by
        simp only [qbfArena, length_qbfArenaVal]; split_ifs <;> omega⟩, ?_, ?_⟩
      · simp only [qbfHist, List.mem_cons, List.mem_map, List.mem_attach, true_and,
          Subtype.exists, List.mem_range]
        exact Or.inr ⟨i, hi, rfl⟩
      · simp only [GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val,
          G, qbfArena]
        have hgd : bs.getD i false = bs[i] := List.getD_eq_getElem _ _ hi
        have hlastB : (!((qs.map Prod.snd).drop (i + 1)).contains qs[i].2) = true := by
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          exact hlast
        cases hb : bs[i]
        · rw [hgd, hb]
          simp only [Bool.false_eq_true, ↓reduceIte, qbfArenaVal_getElem_neg qs ψ i hiq, hlastB]
          simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
            decide_eq_true_eq]
          exact ⟨j, ⟨hj, hb ▸ hlit⟩, rfl⟩
        · rw [hgd, hb]
          simp only [↓reduceIte, qbfArenaVal_getElem_pos qs ψ i hiq, hlastB]
          simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
            decide_eq_true_eq]
          exact ⟨j, ⟨hj, hb ▸ hlit⟩, rfl⟩
  -- Clause satisfaction at a complete assignment matches `CNF.eval`.
  have hfull_sat : ∀ (bs : List Bool) (hlen : bs.length = qs.length),
      (∀ j < ψ.length, clauseSatAt bs j) ↔
        CNF.eval (QBF.updates (fun _ => false) vs bs) ψ = true := by
    intro bs hlen
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro hall c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨i, hi, hiq, hlast, hlit⟩ := hall j hj
      rw [List.getD_eq_getElem _ _ hj] at hlit
      rw [Clause.eval_eq_true_iff]
      refine ⟨(qs[i].2, bs[i]), hlit, ?_⟩
      have hupd := updates_eq_getElem_of_last (fun _ => false) vs bs (by simp [vs, hlen]) i
        (by simp [vs, hiq]) (by simpa [vs] using hlast)
      simpa [vs] using hupd
    · intro hall j hj
      have hc := hall ψ[j] (List.getElem_mem hj)
      rw [Clause.eval_eq_true_iff] at hc
      obtain ⟨⟨v, b⟩, hmem_lit, hval_eq⟩ := hc
      have hv_mem : v ∈ vs := hclosed ψ[j] (List.getElem_mem hj) (v, b) hmem_lit
      obtain ⟨i, hi_vs, hget_vs, hlast⟩ := exists_last_index vs hv_mem
      have hiq : i < qs.length := by simpa [vs] using hi_vs
      have hqv : qs[i].2 = v := by simpa [vs] using hget_vs
      have hupd := updates_eq_getElem_of_last (fun _ => false) vs bs (by simp [vs, hlen]) i
        hi_vs (by rw [hget_vs]; exact hlast)
      have hbs_eq : bs[i]'(by omega) = b := by
        rw [hget_vs] at hupd; rw [← hupd, hval_eq]
      refine ⟨i, by omega, hiq, hqv ▸ hlast, ?_⟩
      rw [List.getD_eq_getElem _ _ hj, hqv, hbs_eq]
      exact hmem_lit
  -- Self-loops at the last layer cannot make an unsatisfied history winning.
  have hlast_lose : ∀ (bs : List Bool) (hlen : bs.length = qs.length)
      (hunsat : ∃ j < ψ.length, ¬clauseSatAt bs j) (K : ℕ) (r : ℕ),
      ¬WinningGame G.toGameArena τ K
        (qbfHist qs ψ bs (le_of_eq hlen) ++
          List.replicate r ((qbfHist qs ψ bs (le_of_eq hlen)).getLast (by simp [qbfHist]))) := by
    intro bs hlen hunsat K
    induction K with
    | zero =>
      intro r hw
      rw [winningGame_zero, mem_arenaPathSemantics, mem_pathSemantics_sandAndTree_iff _ _ hψ
        ⟨0, by simp [G, qbfArena, length_qbfArenaVal]⟩ (qbfArena_start_iff qs ψ)
        (qbfArena_no_in_zero qs ψ hqs)] at hw
      obtain ⟨_, _, _, hall⟩ := hw
      obtain ⟨j, hj, hnot⟩ := hunsat
      obtain ⟨s, hs, hsat⟩ := hall j hj
      have hs' : s ∈ qbfHist qs ψ bs (le_of_eq hlen) := by
        rw [List.mem_append] at hs
        rcases hs with h1 | h2
        · exact h1
        · rw [List.mem_replicate] at h2
          rw [h2.2]
          exact List.getLast_mem _
      exact hnot ((hval_mem_clause bs (le_of_eq hlen) j hj).mp ⟨s, hs', hsat⟩)
    | succ K ih =>
      intro r hw
      rcases hw with hsem | ⟨a₁, ha₁⟩
      · rw [mem_arenaPathSemantics, mem_pathSemantics_sandAndTree_iff _ _ hψ
          ⟨0, by simp [G, qbfArena, length_qbfArenaVal]⟩ (qbfArena_start_iff qs ψ)
          (qbfArena_no_in_zero qs ψ hqs)] at hsem
        obtain ⟨_, _, _, hall⟩ := hsem
        obtain ⟨j, hj, hnot⟩ := hunsat
        obtain ⟨s, hs, hsat⟩ := hall j hj
        have hs' : s ∈ qbfHist qs ψ bs (le_of_eq hlen) := by
          rw [List.mem_append] at hs
          rcases hs with h1 | h2
          · exact h1
          · rw [List.mem_replicate] at h2
            rw [h2.2]
            exact List.getLast_mem _
        exact hnot ((hval_mem_clause bs (le_of_eq hlen) j hj).mp ⟨s, hs', hsat⟩)
      · obtain ⟨hne, hnext⟩ := ha₁ ⟨0, by omega⟩
        set h0 := qbfHist qs ψ bs (le_of_eq hlen)
        set lastS := h0.getLast (by simp [h0, qbfHist])
        have hgl_eq : (h0 ++ List.replicate r lastS).getLast hne = lastS := by
          cases r with
          | zero => simp [lastS]
          | succ r' =>
            rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_replicate]
        have hself : G.toGameArena.trans lastS a₁ ⟨0, by omega⟩ = lastS := by
          obtain ⟨bs', b', hbs_eq⟩ : ∃ bs' b', bs = bs' ++ [b'] := by
            cases bs using List.reverseRecOn with
            | nil => simp at hlen; omega
            | append_singleton bs' b' => exact ⟨bs', b', rfl⟩
          have hlastS_val : lastS.val =
              if b' then 2 * bs'.length + 1 else 2 * bs'.length + 2 := by
            have h1 : h0 =
                qbfHist qs ψ (bs' ++ [b']) (by rw [← hbs_eq]; exact le_of_eq hlen) := by
              subst hbs_eq; rfl
            simp only [lastS, h1, qbfHist_append, List.getLast_append_singleton]
          apply Fin.ext
          simp only [ConcreteGameArena.toGameArena_trans_val, hlastS_val]
          have hlen' : bs'.length + 1 = qs.length := by
            rw [hbs_eq, List.length_append, List.length_singleton] at hlen; exact hlen
          exact qbfArena_stepPos_last qs ψ bs'.length hlen' b' a₁ ⟨0, by omega⟩
        have hrep : (h0 ++ List.replicate r lastS) ++
            [G.toGameArena.trans ((h0 ++ List.replicate r lastS).getLast hne) a₁ ⟨0, by omega⟩] =
            h0 ++ List.replicate (r + 1) lastS := by
          rw [hgl_eq, hself, List.append_assoc, List.replicate_succ']
        rw [hrep] at hnext
        exact ih (r + 1) hnext
  -- Prefix-satisfaction persistence: once all clauses are satisfied, the suffix holds.
  have hall_sat_eval : ∀ (rem : List (Bool × ℕ)) (bs : List Bool)
      (hlen : bs.length + rem.length = qs.length) (hdrop : qs.drop bs.length = rem),
      (∀ j < ψ.length, clauseSatAt bs j) →
      (qbfFromPrefix rem (QBF.ofCNF ψ)).eval (QBF.updates (fun _ => false) (vs.take bs.length) bs) =
        true := by
    intro rem
    induction rem with
    | nil =>
      intro bs hlen _ hall
      simp only [qbfFromPrefix, List.foldr_nil, QBF.eval_ofCNF]
      have hlen' : bs.length = qs.length := by
        simp only [List.length_nil, Nat.add_zero] at hlen; exact hlen
      have htk : vs.take bs.length = vs := List.take_of_length_le (by simp [vs, hlen'])
      rw [htk]
      exact (hfull_sat bs hlen').mp hall
    | cons q rem ih =>
      intro bs hlen hdrop hall
      have hstep_upd : ∀ b : Bool,
          Function.update (QBF.updates (fun _ => false) (vs.take bs.length) bs) q.2 b =
            QBF.updates (fun _ => false) (vs.take (bs ++ [b]).length) (bs ++ [b]) := by
        intro b
        have hlt : bs.length < vs.length := by simp [vs]; simp at hlen; omega
        have hget_vs : vs[bs.length]'hlt = q.2 := by
          have hd := List.drop_eq_getElem_cons (l := qs) (i := bs.length) (by simp at hlen; omega)
          rw [hd] at hdrop
          have hq : qs[bs.length]'(by simp at hlen; omega) = q := (List.cons.inj hdrop).1
          simp [vs, hq]
        have htk : vs.take (bs ++ [b]).length = vs.take bs.length ++ [q.2] := by
          simp only [List.length_append, List.length_singleton,
            List.take_succ_eq_append_getElem hlt, hget_vs]
        rw [htk]
        have hup_app : ∀ (σ : ℕ → Bool) (l : List ℕ) (r : List Bool), r.length = l.length →
            QBF.updates σ (l ++ [q.2]) (r ++ [b]) = Function.update (QBF.updates σ l r) q.2 b := by
          intro σ l
          induction l generalizing σ with
          | nil => intro r hr; cases r with | nil => rfl | cons _ _ => simp at hr
          | cons x xs ihu =>
            intro r hr
            cases r with
            | nil => simp at hr
            | cons y ys => exact ihu (Function.update σ x y) ys (by simpa using hr)
        exact (hup_app (fun _ => false) (vs.take bs.length) bs
          (by simp [List.length_take]; omega)).symm
      have hall_ext : ∀ b : Bool, ∀ j < ψ.length, clauseSatAt (bs ++ [b]) j := by
        intro b j hj
        obtain ⟨i, hi, hiq, hlast, hlit⟩ := hall j hj
        refine ⟨i, by simp; omega, hiq, hlast, ?_⟩
        simpa [List.getElem_append_left hi] using hlit
      have hdrop_ext : ∀ b : Bool, qs.drop (bs ++ [b]).length = rem := by
        intro b
        simp only [List.length_append, List.length_singleton]
        have hd := List.drop_eq_getElem_cons (l := qs) (i := bs.length) (by simp at hlen; omega)
        rw [hd] at hdrop
        exact (List.cons.inj hdrop).2
      simp only [qbfFromPrefix, List.foldr_cons]
      cases q.1
      · simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_all_eq_true_iff]
        intro b
        rw [hstep_upd b]
        exact ih (bs ++ [b]) (by simp at hlen ⊢; omega) (hdrop_ext b) (hall_ext b)
      · simp only [↓reduceIte, QBF.eval_ex_eq_true_iff]
        refine ⟨false, ?_⟩
        rw [hstep_upd false]
        exact ih (bs ++ [false]) (by simp at hlen ⊢; omega) (hdrop_ext false) (hall_ext false)
  -- Main backwards induction over remaining quantifiers `rem = qs.drop bs.length`.
  have hmain : ∀ (rem : List (Bool × ℕ)) (bs : List Bool)
      (hlen : bs.length + rem.length = qs.length) (hdrop : qs.drop bs.length = rem),
      (∃ j < ψ.length, ¬clauseSatAt bs j) →
      ∀ K, rem.length ≤ K →
        ((qbfFromPrefix rem (QBF.ofCNF ψ)).eval
            (QBF.updates (fun _ => false) (vs.take bs.length) bs) = true ↔
          WinningGame G.toGameArena τ K (qbfHist qs ψ bs (by omega))) := by
    intro rem
    induction rem with
    | nil =>
      intro bs hlen _ hunsat K _
      have hlen' : bs.length = qs.length := by
        simp only [List.length_nil, Nat.add_zero] at hlen; exact hlen
      have htk : vs.take bs.length = vs := List.take_of_length_le (by simp [vs, hlen'])
      have hlhs : (qbfFromPrefix [] (QBF.ofCNF ψ)).eval
          (QBF.updates (fun _ => false) (vs.take bs.length) bs) = false := by
        simp only [qbfFromPrefix, List.foldr_nil, QBF.eval_ofCNF, htk]
        cases hev : CNF.eval (QBF.updates (fun _ => false) vs bs) ψ
        · rfl
        · obtain ⟨j, hj, hnot⟩ := hunsat
          exact (hnot ((hfull_sat bs hlen').mpr hev j hj)).elim
      have hrhs : ¬WinningGame G.toGameArena τ K (qbfHist qs ψ bs (le_of_eq hlen')) := by
        simpa using hlast_lose bs hlen' hunsat K 0
      simp [hlhs, hrhs]
    | cons q rem ih =>
      intro bs hlen hdrop hunsat K hK
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hK; omega : K ≠ 0)
      have hnot_now : qbfHist qs ψ bs (by simp at hlen; omega) ∉
          arenaPathSemantics G.toGameArena τ := by
        intro hsem
        rw [mem_arenaPathSemantics, mem_pathSemantics_sandAndTree_iff _ _ hψ
          ⟨0, by simp [G, qbfArena, length_qbfArenaVal]⟩ (qbfArena_start_iff qs ψ)
          (qbfArena_no_in_zero qs ψ hqs)] at hsem
        obtain ⟨_, _, _, hall⟩ := hsem
        obtain ⟨j, hj, hnot⟩ := hunsat
        exact hnot ((hval_mem_clause bs (by simp at hlen; omega) j hj).mp (hall j hj))
      have hlt_q : bs.length < qs.length := by simp at hlen; omega
      have hq_eq : qs[bs.length]'hlt_q = q := by
        have hd := List.drop_eq_getElem_cons (l := qs) (i := bs.length) hlt_q
        rw [hd] at hdrop
        exact (List.cons.inj hdrop).1
      have hdrop_ext : qs.drop (bs.length + 1) = rem := by
        have hd := List.drop_eq_getElem_cons (l := qs) (i := bs.length) hlt_q
        rw [hd] at hdrop
        exact (List.cons.inj hdrop).2
      -- Step transition from `qbfHist qs ψ bs _` to `qbfHist qs ψ (bs ++ [b]) _`.
      have hstep_hist : ∀ (a₁ : Fin (G.numAct₁ + 1)) (a₂ : Fin (G.numAct₂ + 1))
          (hne : qbfHist qs ψ bs (by simp at hlen; omega) ≠ []),
          let b := if q.1 then a₁.val == 1 else a₂.val == 1
          qbfHist qs ψ bs (by simp at hlen; omega) ++
            [G.toGameArena.trans ((qbfHist qs ψ bs (by simp at hlen; omega)).getLast hne) a₁ a₂] =
            qbfHist qs ψ (bs ++ [b]) (by simp at hlen ⊢; omega) := by
        intro a₁ a₂ hne
        dsimp only
        rw [qbfHist_append]
        congr 1
        apply congrArg (fun x => [x])
        apply Fin.ext
        cases bs using List.reverseRecOn with
        | nil =>
          simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hq_eq ⊢
          change G.stepPos 0 a₁.val a₂.val = _
          rw [qbfArena_stepPos_zero qs ψ hqs a₁ a₂, hq_eq]
        | append_singleton bs' b' =>
          have hlast_eq : (qbfHist qs ψ (bs' ++ [b']) (by simp at hlen; omega)).getLast hne =
              ⟨if b' then 2 * bs'.length + 1 else 2 * bs'.length + 2, by
                simp only [qbfArena, length_qbfArenaVal]; simp at hlen; split_ifs <;> omega⟩ := by
            simp [qbfHist_append]
          rw [hlast_eq]
          simp only [ConcreteGameArena.toGameArena_trans_val, List.length_append,
            List.length_singleton]
          rw [qbfArena_stepPos_layer qs ψ bs'.length (by simp at hlen; omega) b' a₁ a₂]
          simp only [List.length_append, List.length_singleton] at hq_eq
          rw [hq_eq]
      -- Step update equality.
      have hstep_upd : ∀ b : Bool,
          Function.update (QBF.updates (fun _ => false) (vs.take bs.length) bs) q.2 b =
            QBF.updates (fun _ => false) (vs.take (bs ++ [b]).length) (bs ++ [b]) := by
        intro b
        have hlt_v : bs.length < vs.length := by simp [vs, hlt_q]
        have hget_v : vs[bs.length]'hlt_v = q.2 := by simp [vs, hq_eq]
        have htk : vs.take (bs ++ [b]).length = vs.take bs.length ++ [q.2] := by
          simp only [List.length_append, List.length_singleton,
            List.take_succ_eq_append_getElem hlt_v, hget_v]
        rw [htk]
        have hup_app : ∀ (σ : ℕ → Bool) (l : List ℕ) (r : List Bool), r.length = l.length →
            QBF.updates σ (l ++ [q.2]) (r ++ [b]) = Function.update (QBF.updates σ l r) q.2 b := by
          intro σ l
          induction l generalizing σ with
          | nil => intro r hr; cases r with | nil => rfl | cons _ _ => simp at hr
          | cons x xs ihu =>
            intro r hr
            cases r with
            | nil => simp at hr
            | cons y ys => exact ihu (Function.update σ x y) ys (by simpa using hr)
        exact (hup_app (fun _ => false) (vs.take bs.length) bs
          (by simp [List.length_take]; omega)).symm
      -- Equivalence for each chosen bit `b : Bool`.
      have hbit : ∀ b : Bool,
          (qbfFromPrefix rem (QBF.ofCNF ψ)).eval
              (Function.update (QBF.updates (fun _ => false) (vs.take bs.length) bs) q.2 b) = true ↔
            WinningGame G.toGameArena τ K'
              (qbfHist qs ψ (bs ++ [b]) (by simp at hlen ⊢; omega)) := by
        intro b
        rw [hstep_upd b]
        by_cases hall_now : ∀ j < ψ.length, clauseSatAt (bs ++ [b]) j
        · have hlhs : (qbfFromPrefix rem (QBF.ofCNF ψ)).eval
              (QBF.updates (fun _ => false) (vs.take (bs ++ [b]).length) (bs ++ [b])) = true :=
            hall_sat_eval rem (bs ++ [b]) (by simp at hlen ⊢; omega) (by simpa using hdrop_ext)
              hall_now
          have hrhs : WinningGame G.toGameArena τ K'
              (qbfHist qs ψ (bs ++ [b]) (by simp at hlen ⊢; omega)) := by
            have hsem : qbfHist qs ψ (bs ++ [b]) (by simp at hlen ⊢; omega) ∈
                arenaPathSemantics G.toGameArena τ := by
              rw [mem_arenaPathSemantics, mem_pathSemantics_sandAndTree_iff _ _ hψ
                ⟨0, by simp [G, qbfArena, length_qbfArenaVal]⟩ (qbfArena_start_iff qs ψ)
                (qbfArena_no_in_zero qs ψ hqs)]
              refine ⟨qbfHist_isPath qs ψ hqs _ _, rfl, ?_, fun j hj =>
                (hval_mem_clause (bs ++ [b]) (by simp at hlen ⊢; omega) j hj).mpr (hall_now j hj)⟩
              -- The previously unsatisfied clause `j₀` must be satisfied at the new last state!
              obtain ⟨j₀, hj₀, hnot₀⟩ := hunsat
              obtain ⟨i, hi, hiq, hlast, hlit⟩ := hall_now j₀ hj₀
              have hieq : i = bs.length := by
                by_contra hne_i
                have hilt : i < bs.length := by simp at hi; omega
                apply hnot₀
                refine ⟨i, hilt, hiq, hlast, ?_⟩
                simpa [List.getElem_append_left hilt] using hlit
              subst hieq
              refine ⟨j₀, hj₀, ?_⟩
              have hgl : (qbfHist qs ψ (bs ++ [b]) (by simp at hlen ⊢; omega)).getLast
                  (by simp [qbfHist]) =
                  ⟨if b then 2 * bs.length + 1 else 2 * bs.length + 2, by
                    simp only [qbfArena, length_qbfArenaVal]
                    simp at hlen
                    split_ifs <;> omega⟩ := by
                simp [qbfHist_append]
              rw [hgl]
              simp only [GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val,
                G, qbfArena]
              have hlastB : (!((qs.map Prod.snd).drop (bs.length + 1)).contains qs[bs.length].2) =
                  true := by
                simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
                exact hlast
              have hlit' : (qs[bs.length].2, b) ∈ ψ.getD j₀ [] := by
                simpa [List.getElem_append_right (le_refl _)] using hlit
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte,
                  qbfArenaVal_getElem_neg qs ψ bs.length hiq, hlastB]
                simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
                  decide_eq_true_eq]
                exact ⟨j₀, ⟨hj₀, hlit'⟩, rfl⟩
              · simp only [↓reduceIte, qbfArenaVal_getElem_pos qs ψ bs.length hiq, hlastB]
                simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
                  decide_eq_true_eq]
                exact ⟨j₀, ⟨hj₀, hlit'⟩, rfl⟩
            exact (show WinningGame G.toGameArena τ 0 _ from hsem).mono (Nat.zero_le _)
          exact ⟨fun _ => hrhs, fun _ => hlhs⟩
        · push Not at hall_now
          exact ih (bs ++ [b]) (by simp at hlen ⊢; omega) (by simpa using hdrop_ext)
            hall_now K' (by simp at hK; omega)
      -- Combine quantifier `q.1` with the turn-based arena step.
      rw [winningGame_succ, or_iff_right hnot_now]
      simp only [qbfFromPrefix, List.foldr_cons]
      have hact0 : (0 : ℕ) < G.numAct₁ + 1 := by simp [G, qbfArena]
      have hact1 : (1 : ℕ) < G.numAct₁ + 1 := by simp [G, qbfArena]
      have hact20 : (0 : ℕ) < G.numAct₂ + 1 := by simp [G, qbfArena]
      have hact21 : (1 : ℕ) < G.numAct₂ + 1 := by simp [G, qbfArena]
      cases hq1 : q.1
      · simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_all_eq_true_iff]
        constructor
        · intro hall
          refine ⟨⟨0, hact0⟩, fun a₂ => ⟨by simp [qbfHist], ?_⟩⟩
          rw [hstep_hist ⟨0, hact0⟩ a₂ (by simp [qbfHist])]
          simp only [hq1, Bool.false_eq_true, ↓reduceIte]
          exact (hbit (a₂.val == 1)).mp (hall _)
        · rintro ⟨a₁, ha₁⟩ b
          let a₂ : Fin (G.numAct₂ + 1) := if b then ⟨1, hact21⟩ else ⟨0, hact20⟩
          obtain ⟨hne, hwin⟩ := ha₁ a₂
          rw [hstep_hist a₁ a₂ hne] at hwin
          simp only [hq1, Bool.false_eq_true, ↓reduceIte] at hwin
          have hbeq : (a₂.val == 1) = b := by cases b <;> rfl
          rw [hbeq] at hwin
          exact (hbit b).mpr hwin
      · simp only [↓reduceIte, QBF.eval_ex_eq_true_iff]
        constructor
        · rintro ⟨b, hb⟩
          let a₁ : Fin (G.numAct₁ + 1) := if b then ⟨1, hact1⟩ else ⟨0, hact0⟩
          refine ⟨a₁, fun a₂ => ⟨by simp [qbfHist], ?_⟩⟩
          rw [hstep_hist a₁ a₂ (by simp [qbfHist])]
          simp only [hq1, ↓reduceIte]
          have hbeq : (a₁.val == 1) = b := by cases b <;> rfl
          rw [hbeq]
          exact (hbit b).mp hb
        · rintro ⟨a₁, ha₁⟩
          obtain ⟨hne, hwin⟩ := ha₁ ⟨0, hact20⟩
          rw [hstep_hist a₁ ⟨0, hact20⟩ hne] at hwin
          simp only [hq1, ↓reduceIte] at hwin
          exact ⟨a₁.val == 1, (hbit (a₁.val == 1)).mpr hwin⟩
  -- Apply `hmain` at `bs = []`.
  have hleaves : 1 ≤ τ.numLeaves := AttackTree.one_le_numLeaves τ
  have hcard : Fintype.card (Fin G.val.length) = 2 * qs.length + 1 := by
    simp [G, qbfArena, length_qbfArenaVal]
  have hbudget : qs.length ≤ Fintype.card (Fin G.val.length) * τ.numLeaves - 1 := by
    rw [hcard]
    have : (2 * qs.length + 1) * 1 ≤ (2 * qs.length + 1) * τ.numLeaves :=
      Nat.mul_le_mul_left _ hleaves
    omega
  have hunsat0 : ∃ j < ψ.length, ¬clauseSatAt [] j :=
    ⟨0, hψ, by rintro ⟨i, hi, -⟩; simp at hi⟩
  simpa only [List.length_nil, List.take_zero, QBF.updates, qbfHist, List.range_zero,
    List.attach_nil, List.map_nil] using
    hmain qs [] (by simp) rfl hunsat0 _ hbudget

/-- Exact semantic correctness of `qbfToSNE`: `x ∈ QBFProblem ↔ qbfToSNE x ∈ SNE`. -/
theorem qbfToSNE_mem_SNE_iff (x : QBFInstance) :
    x ∈ QBFProblem ↔ qbfToSNE x ∈ SNE := by
  have hclosed_iff : isClosedQBF x = true ↔
      (qbfFromPrefix x.quantifiers (QBF.ofCNF x.matrix)).Closed := by
    rw [closed_qbfFromPrefix_ofCNF_iff]
    simp [isClosedQBF, List.all_eq_true, List.contains_eq_mem]
  unfold qbfToSNE
  by_cases hcl : isClosedQBF x = true
  · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcl' := hclosed_iff.mp hcl
    rw [QBFProblem, Set.mem_ofPred_eq, mem_TQBF_iff_of_closed hcl' (fun _ => false)]
    cases hm : x.matrix with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, trivialTrueSNE_mem_SNE, iff_true]
      -- `qbfFromPrefix qs (QBF.ofCNF [])` always evaluates to `true`.
      have htop : ∀ (qs : List (Bool × ℕ)) (σ : ℕ → Bool),
          (qbfFromPrefix qs (QBF.ofCNF [])).eval σ = true := by
        intro qs
        induction qs with
        | nil => intro σ; simp [qbfFromPrefix, QBF.eval_ofCNF]
        | cons q qs ih =>
          intro σ
          change (if q.1 then QBF.ex q.2 (qbfFromPrefix qs (QBF.ofCNF []))
            else QBF.all q.2 (qbfFromPrefix qs (QBF.ofCNF []))).eval σ = true
          cases q.1 <;> simp [ih]
      exact htop x.quantifiers _
    | cons c cs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases hq : x.quantifiers with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, trivialFalseSNE_notMem_SNE, iff_false]
        have hc_nil : c = [] := by
          cases hc : c with
          | nil => rfl
          | cons l ls =>
            have hmem := (closed_qbfFromPrefix_ofCNF_iff [] (c :: cs)).mp
              (by rw [← hq, ← hm]; exact hcl')
              c (List.mem_cons_self ..) l (by rw [hc]; exact List.mem_cons_self ..)
            simp at hmem
        simp [qbfFromPrefix, QBF.eval_ofCNF, hc_nil]
      | cons q₀ qs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hqs_pos : 0 < (q₀ :: qs).length := by simp
        have hψ_pos : 0 < (c :: cs).length := by simp
        rw [mem_SNE, strategySemantics_nonempty_iff_winningGame]
        rw [qbf_eval_fromPrefix_iff (q₀ :: qs) (c :: cs)
          ((closed_qbfFromPrefix_ofCNF_iff _ _).mp (by rw [← hq, ← hm]; exact hcl')) hqs_pos hψ_pos]
        constructor
        · intro h; exact ⟨⟨0, by simp [qbfArena, length_qbfArenaVal]⟩, h⟩
        · rintro ⟨v, hv⟩
          have hv0 : v = ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩ := by
            by_contra hne0
            -- From any non-zero position, no path ever reaches `0`, so `WinningGame` is impossible.
            have hnever : ∀ (K : ℕ) (h : List (Fin (qbfArena (q₀ :: qs) (c :: cs)).val.length)),
                (∀ s ∈ h, s ≠ ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩) →
                ¬WinningGame (qbfArena (q₀ :: qs) (c :: cs)).toGameArena
                  (sandAndTree (c :: cs).length) K h := by
              intro K
              induction K with
              | zero =>
                intro h hno hw
                rw [winningGame_zero, mem_arenaPathSemantics, mem_pathSemantics_sandAndTree_iff _ _
                  hψ_pos ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩
                  (qbfArena_start_iff (q₀ :: qs) (c :: cs))
                  (qbfArena_no_in_zero (q₀ :: qs) (c :: cs) hqs_pos)] at hw
                obtain ⟨_, hhead, -, -⟩ := hw
                cases h with
                | nil => simp at hhead
                | cons a as =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead
                  exact hno a (List.mem_cons_self ..) hhead
              | succ K ih =>
                intro h hno hw
                rcases hw with hsem | ⟨a₁, ha₁⟩
                · rw [mem_arenaPathSemantics, mem_pathSemantics_sandAndTree_iff _ _ hψ_pos
                    ⟨0, by simp [qbfArena, length_qbfArenaVal]⟩
                    (qbfArena_start_iff (q₀ :: qs) (c :: cs))
                    (qbfArena_no_in_zero (q₀ :: qs) (c :: cs) hqs_pos)] at hsem
                  obtain ⟨_, hhead, -, -⟩ := hsem
                  cases h with
                  | nil => simp at hhead
                  | cons a as =>
                    simp only [List.head?_cons, Option.some.injEq] at hhead
                    exact hno a (List.mem_cons_self ..) hhead
                · obtain ⟨hne, hnext⟩ := ha₁ ⟨0, by omega⟩
                  refine ih _ (fun s hs => ?_) hnext
                  rw [List.mem_append, List.mem_singleton] at hs
                  rcases hs with hs | rfl
                  · exact hno s hs
                  · intro heq
                    exact qbfArena_no_in_zero (q₀ :: qs) (c :: cs) hqs_pos _
                      ⟨a₁, ⟨0, by omega⟩, heq⟩
            exact hnever _ [v] (fun s hs => by
              simp only [List.mem_singleton] at hs; exact hs ▸ hne0) hv
          rwa [hv0] at hv
  · simp only [Bool.not_eq_true', Bool.eq_false_iff.mpr hcl, ↓reduceIte,
      trivialFalseSNE_notMem_SNE, iff_false]
    intro hmem
    exact hcl (hclosed_iff.mpr hmem.1)

/-! ### Polynomial-time computability of `qbfToSNE` and `PSPACE`-completeness (`thm:sne`) -/

section PolyTimeQBF

open ComputableInPolyTime

private theorem computableInPolyTime_qbf_rep :
    ComputableInPolyTime (fun x : QBFInstance => (x.quantifiers, x.matrix)) encQBFInstance
      (encPair (encList (encPair encBool encNat)) encCNF) :=
  of_eq fun _ => rfl

/-- Projecting `QBFInstance.quantifiers` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qbf_quantifiers :
    ComputableInPolyTime QBFInstance.quantifiers encQBFInstance
      (encList (encPair encBool encNat)) :=
  (fst _ _).comp computableInPolyTime_qbf_rep

/-- Projecting `QBFInstance.matrix` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qbf_matrix :
    ComputableInPolyTime QBFInstance.matrix encQBFInstance encCNF :=
  (snd _ _).comp computableInPolyTime_qbf_rep

/-- `isClosedQBF` is computable in polynomial time. -/
theorem computableInPolyTime_isClosedQBF :
    ComputableInPolyTime isClosedQBF encQBFInstance encBool := by
  have hvs : ComputableInPolyTime (fun x : QBFInstance => x.quantifiers.map Prod.snd)
      encQBFInstance (encList encNat) :=
    (map (snd encBool encNat)).comp computableInPolyTime_qbf_quantifiers
  have hmat : ComputableInPolyTime (fun x : QBFInstance => x.matrix)
      encQBFInstance (encList (encList (encPair encNat encBool))) :=
    computableInPolyTime_qbf_matrix
  unfold isClosedQBF
  refine allWithInput hmat ?_
  refine allWithInput (snd _ _) ?_
  have hvs' : ComputableInPolyTime
      (fun q : (QBFInstance × Clause ℕ) × Literal ℕ => q.1.1.quantifiers.map Prod.snd)
      (encPair (encPair encQBFInstance (encList (encPair encNat encBool)))
        (encPair encNat encBool)) (encList encNat) :=
    hvs.comp ((fst _ _).comp (fst _ _))
  have hv : ComputableInPolyTime
      (fun q : (QBFInstance × Clause ℕ) × Literal ℕ => q.2.1)
      (encPair (encPair encQBFInstance (encList (encPair encNat encBool)))
        (encPair encNat encBool)) encNat :=
    (fst _ _).comp (snd _ _)
  have hmem : ComputableInPolyTime
      (fun q : (QBFInstance × Clause ℕ) × Literal ℕ =>
        (q.1.1.quantifiers.map Prod.snd).any fun u => decide (u = q.2.1))
      (encPair (encPair encQBFInstance (encList (encPair encNat encBool)))
        (encPair encNat encBool)) encBool :=
    anyWithInput hvs' (decide_eq' (snd _ _) (hv.comp (fst _ _)))
  convert hmem using 1
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true]
  exact ⟨fun hm => ⟨_, hm, rfl⟩, fun ⟨_, hm, he⟩ => he ▸ hm⟩

/-- `qbfArenaVal` is computable in polynomial time. -/
private theorem computableInPolyTime_qbfArenaVal :
    ComputableInPolyTime (fun x : QBFInstance => qbfArenaVal x.quantifiers x.matrix)
      encQBFInstance (encList (encList encNat)) := by
  have hqs := computableInPolyTime_qbf_quantifiers
  have hmat : ComputableInPolyTime (fun x : QBFInstance => x.matrix)
      encQBFInstance (encList (encList (encPair encNat encBool))) :=
    computableInPolyTime_qbf_matrix
  have hvs : ComputableInPolyTime (fun x : QBFInstance => x.quantifiers.map Prod.snd)
      encQBFInstance (encList encNat) := (map (snd encBool encNat)).comp hqs
  have hbody : ComputableInPolyTime
      (fun p : QBFInstance × ℕ =>
        let v := (p.1.quantifiers.getD p.2 (true, 0)).2
        let isLast := !((p.1.quantifiers.map Prod.snd).drop (p.2 + 1)).contains v
        [if isLast then
            ((List.range p.1.matrix.length).filter fun j =>
              (p.1.matrix.getD j []).contains (v, true)).map (· + 1)
          else [],
         if isLast then
            ((List.range p.1.matrix.length).filter fun j =>
              (p.1.matrix.getD j []).contains (v, false)).map (· + 1)
          else []])
      (encPair encQBFInstance encUnary) (encList (encList encNat)) := by
    set encP := encPair encQBFInstance encUnary
    have hx : ComputableInPolyTime (fun p : QBFInstance × ℕ => p.1) encP encQBFInstance := fst _ _
    have hi : ComputableInPolyTime (fun p : QBFInstance × ℕ => p.2) encP encUnary := snd _ _
    have hv : ComputableInPolyTime
        (fun p : QBFInstance × ℕ => (p.1.quantifiers.getD p.2 (true, 0)).2)
        encP encNat :=
      (snd _ _).comp (listGetDWithInput (hqs.comp hx) hi (true, 0))
    have hdrop : ComputableInPolyTime
        (fun p : QBFInstance × ℕ => (p.1.quantifiers.map Prod.snd).drop (p.2 + 1))
        encP (encList encNat) :=
      listDropWithInput (hvs.comp hx) (unary_add' hi (const 1))
    have hlast : ComputableInPolyTime
        (fun p : QBFInstance × ℕ =>
          !((p.1.quantifiers.map Prod.snd).drop (p.2 + 1)).contains
            (p.1.quantifiers.getD p.2 (true, 0)).2)
        encP encBool := by
      have hany : ComputableInPolyTime
          (fun p : QBFInstance × ℕ =>
            !((p.1.quantifiers.map Prod.snd).drop (p.2 + 1)).any fun u =>
              decide (u = (p.1.quantifiers.getD p.2 (true, 0)).2))
          encP encBool :=
        bool_not.comp (anyWithInput hdrop (decide_eq' (snd _ _) (hv.comp (fst _ _))))
      convert hany using 1
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_eq_mem,
        decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun h ⟨_, hm, he⟩ => h (he ▸ hm), fun h hm => h ⟨_, hm, rfl⟩⟩
    have hclauses (pol : Bool) : ComputableInPolyTime
        (fun p : QBFInstance × ℕ =>
          ((List.range p.1.matrix.length).filter fun j =>
            (p.1.matrix.getD j []).contains ((p.1.quantifiers.getD p.2 (true, 0)).2, pol)).map
            (· + 1))
        encP (encList encNat) := by
      have hlen : ComputableInPolyTime (fun p : QBFInstance × ℕ => p.1.matrix.length)
          encP encUnary := (length_list _).comp (hmat.comp hx)
      have hfilt : ComputableInPolyTime
          (fun p : QBFInstance × ℕ =>
            (List.range p.1.matrix.length).filter fun j =>
              (p.1.matrix.getD j []).contains ((p.1.quantifiers.getD p.2 (true, 0)).2, pol))
          encP (encList encUnary) := by
        refine filterWithInput (range.comp hlen) ?_
        have hcl : ComputableInPolyTime
            (fun q : (QBFInstance × ℕ) × ℕ => q.1.1.matrix.getD q.2 [])
            (encPair encP encUnary) (encList (encPair encNat encBool)) :=
          listGetDWithInput (hmat.comp (hx.comp (fst _ _))) (snd _ _) []
        have hlit : ComputableInPolyTime
            (fun q : (QBFInstance × ℕ) × ℕ =>
              ((q.1.1.quantifiers.getD q.1.2 (true, 0)).2, pol))
            (encPair encP encUnary) (encPair encNat encBool) :=
          (hv.comp (fst _ _)).prod (const pol)
        have hany : ComputableInPolyTime
            (fun q : (QBFInstance × ℕ) × ℕ =>
              (q.1.1.matrix.getD q.2 []).any fun l =>
                decide (l = ((q.1.1.quantifiers.getD q.1.2 (true, 0)).2, pol)))
            (encPair encP encUnary) encBool :=
          anyWithInput hcl (decide_eq' (snd _ _) (hlit.comp (fst _ _)))
        convert hany using 1
        funext q
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true]
        exact ⟨fun hm => ⟨_, hm, rfl⟩, fun ⟨_, hm, he⟩ => he ▸ hm⟩
      exact (map (unary_to_binary.comp (unary_add' id' (const 1)))).comp hfilt
    exact cons' (ite' hlast (hclauses true) (const []))
      (cons' (ite' hlast (hclauses false) (const [])) (const []))
  unfold qbfArenaVal
  exact cons' (const [0])
    (flatMapWithInput (range.comp ((length_list _).comp hqs)) hbody)

/-- `qbfArenaTrans` is computable in polynomial time. -/
private theorem computableInPolyTime_qbfArenaTrans :
    ComputableInPolyTime (fun x : QBFInstance => qbfArenaTrans x.quantifiers)
      encQBFInstance (encList (encList (encList encNat))) := by
  have hqs := computableInPolyTime_qbf_quantifiers
  have hrowMk {γ : Type} {encIn : γ ↪ List Bool}
      {isEx : γ → Bool} {tPos fPos : γ → ℕ}
      (he : ComputableInPolyTime isEx encIn encBool)
      (ht : ComputableInPolyTime tPos encIn encNat)
      (hf : ComputableInPolyTime fPos encIn encNat) :
      ComputableInPolyTime (fun x => qbfTurnRow (isEx x) (tPos x) (fPos x))
        encIn (encList (encList encNat)) := by
    unfold qbfTurnRow
    have hff := cons' hf (cons' hf (const []))
    have htt := cons' ht (cons' ht (const []))
    have hft := cons' hf (cons' ht (const []))
    exact ite' he (cons' hff (cons' htt (const []))) (cons' hft (cons' hft (const [])))
  have hhead : ComputableInPolyTime
      (fun x : QBFInstance => qbfTurnRow (x.quantifiers.getD 0 (true, 0)).1 1 2)
      encQBFInstance (encList (encList encNat)) :=
    hrowMk ((fst _ _).comp (listGetDWithInput hqs (const 0) (true, 0))) (const 1) (const 2)
  have hbody : ComputableInPolyTime
      (fun p : QBFInstance × ℕ =>
        if decide (p.2 + 1 < p.1.quantifiers.length) then
          let row := qbfTurnRow (p.1.quantifiers.getD (p.2 + 1) (true, 0)).1
            (2 * (p.2 + 1) + 1) (2 * (p.2 + 1) + 2)
          [row, row]
        else
          [[[2 * p.2 + 1, 2 * p.2 + 1], [2 * p.2 + 1, 2 * p.2 + 1]],
           [[2 * p.2 + 2, 2 * p.2 + 2], [2 * p.2 + 2, 2 * p.2 + 2]]])
      (encPair encQBFInstance encUnary) (encList (encList (encList encNat))) := by
    set encP := encPair encQBFInstance encUnary
    have hx : ComputableInPolyTime (fun p : QBFInstance × ℕ => p.1) encP encQBFInstance := fst _ _
    have hi : ComputableInPolyTime (fun p : QBFInstance × ℕ => p.2) encP encUnary := snd _ _
    have hlen : ComputableInPolyTime (fun p : QBFInstance × ℕ => p.1.quantifiers.length)
        encP encUnary := (length_list _).comp (hqs.comp hx)
    have hcond : ComputableInPolyTime
        (fun p : QBFInstance × ℕ => decide (p.2 + 1 < p.1.quantifiers.length)) encP encBool :=
      unary_lt.comp ((unary_add' hi (const 1)).prod hlen)
    have hisEx : ComputableInPolyTime
        (fun p : QBFInstance × ℕ => (p.1.quantifiers.getD (p.2 + 1) (true, 0)).1) encP encBool :=
      (fst _ _).comp (listGetDWithInput (hqs.comp hx) (unary_add' hi (const 1)) (true, 0))
    have ht1 : ComputableInPolyTime
        (fun p : QBFInstance × ℕ => 2 * (p.2 + 1) + 1) encP encNat :=
      unary_to_binary.comp (unary_add' (unary_mul' (const 2) (unary_add' hi (const 1))) (const 1))
    have hf1 : ComputableInPolyTime
        (fun p : QBFInstance × ℕ => 2 * (p.2 + 1) + 2) encP encNat :=
      unary_to_binary.comp (unary_add' (unary_mul' (const 2) (unary_add' hi (const 1))) (const 2))
    have hrow := hrowMk hisEx ht1 hf1
    have hp1 : ComputableInPolyTime (fun p : QBFInstance × ℕ => 2 * p.2 + 1) encP encNat :=
      unary_to_binary.comp (unary_add' (unary_mul' (const 2) hi) (const 1))
    have hp2 : ComputableInPolyTime (fun p : QBFInstance × ℕ => 2 * p.2 + 2) encP encNat :=
      unary_to_binary.comp (unary_add' (unary_mul' (const 2) hi) (const 2))
    have hself1 := cons' (cons' hp1 (cons' hp1 (const [])))
      (cons' (cons' hp1 (cons' hp1 (const []))) (const []))
    have hself2 := cons' (cons' hp2 (cons' hp2 (const [])))
      (cons' (cons' hp2 (cons' hp2 (const []))) (const []))
    exact ite' hcond (cons' hrow (cons' hrow (const []))) (cons' hself1 (cons' hself2 (const [])))
  unfold qbfArenaTrans
  exact cons' hhead (flatMapWithInput (range.comp ((length_list _).comp hqs)) hbody)

/-- `qbfToSNE` is computable in polynomial time. -/
theorem computableInPolyTime_qbfToSNE :
    ComputableInPolyTime qbfToSNE encQBFInstance encSNEInstance := by
  have hcl : ComputableInPolyTime (fun x : QBFInstance => !isClosedQBF x)
      encQBFInstance encBool := bool_not.comp computableInPolyTime_isClosedQBF
  have hmEmp : ComputableInPolyTime (fun x : QBFInstance => x.matrix.isEmpty)
      encQBFInstance encBool := by
    have hm := computableInPolyTime_qbf_matrix
    fun_prop
  have hqEmp : ComputableInPolyTime (fun x : QBFInstance => x.quantifiers.isEmpty)
      encQBFInstance encBool := by
    have hq := computableInPolyTime_qbf_quantifiers
    fun_prop
  have harena : ComputableInPolyTime (fun x : QBFInstance => qbfArena x.quantifiers x.matrix)
      encQBFInstance encConcreteGameArena := by
    unfold qbfArena
    exact computableInPolyTime_arena_mk.comp
      (computableInPolyTime_qbfArenaVal.prod
        ((const 1).prod ((const 1).prod computableInPolyTime_qbfArenaTrans)))
  have htree : ComputableInPolyTime (fun x : QBFInstance => sandAndTree x.matrix.length)
      encQBFInstance encAttackTree :=
    computableInPolyTime_sandAndTree.comp
      ((length_list _).comp computableInPolyTime_qbf_matrix)
  have hmain : ComputableInPolyTime
      (fun x : QBFInstance => SNEInstance.mk (qbfArena x.quantifiers x.matrix)
        (sandAndTree x.matrix.length))
      encQBFInstance encSNEInstance :=
    computableInPolyTime_sne_mk.comp (harena.prod htree)
  unfold qbfToSNE
  exact ite' hcl (const trivialFalseSNE)
    (ite' hmEmp (const trivialTrueSNE) (ite' hqEmp (const trivialFalseSNE) hmain))

/-- **Lemma `Lem:qbf` (`main.tex:986-989`)**: the `QBF` problem reduces to `SNE` in polynomial
time. -/
theorem polyTimeReducible_QBF_SNE :
    PolyTimeReducible encQBFInstance encSNEInstance QBFProblem SNE :=
  ⟨qbfToSNE, computableInPolyTime_qbfToSNE, qbfToSNE_mem_SNE_iff⟩

/-- Reduction from alternating prenex CNF (`TQBFCNF`) to general prenex CNF (`QBFProblem`). -/
@[expose]
def prenexCNFToQBF (x : PrenexCNF) : QBFInstance :=
  ⟨x.rounds.flatMap fun p => [(true, p.1), (false, p.2)], x.matrix⟩

/-- `TQBFCNF` reduces to `QBFProblem` in polynomial time. -/
theorem polyTimeReducible_TQBFCNF_QBF :
    PolyTimeReducible encPrenexCNF encQBFInstance TQBFCNF QBFProblem := by
  refine ⟨prenexCNFToQBF, ?_, fun x => ?_⟩
  · have hr : ComputableInPolyTime
        (fun x : PrenexCNF => x.rounds.flatMap fun p => [(true, p.1), (false, p.2)])
        encPrenexCNF (encList (encPair encBool encNat)) := by
      have hrounds : ComputableInPolyTime PrenexCNF.rounds encPrenexCNF
          (encList (encPair encNat encNat)) := by fun_prop
      refine flatMapWithInput hrounds ?_
      have hp1 : ComputableInPolyTime (fun q : PrenexCNF × (ℕ × ℕ) => (true, q.2.1))
          (encPair encPrenexCNF (encPair encNat encNat)) (encPair encBool encNat) :=
        (const true).prod ((fst _ _).comp (snd _ _))
      have hp2 : ComputableInPolyTime (fun q : PrenexCNF × (ℕ × ℕ) => (false, q.2.2))
          (encPair encPrenexCNF (encPair encNat encNat)) (encPair encBool encNat) :=
        (const false).prod ((snd _ _).comp (snd _ _))
      exact cons' hp1 (cons' hp2 (const []))
    have hm : ComputableInPolyTime PrenexCNF.matrix encPrenexCNF encCNF := by fun_prop
    have hmk : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × CNF ℕ => QBFInstance.mk p.1 p.2)
        (encPair (encList (encPair encBool encNat)) encCNF) encQBFInstance :=
      of_eq fun _ => rfl
    exact hmk.comp (hr.prod hm)
  · have hqbf_eq : ∀ (rs : List (ℕ × ℕ)) (φ : QBF ℕ),
        qbfFromPrefix (rs.flatMap fun p => [(true, p.1), (false, p.2)]) φ = QBF.rounds rs φ := by
      intro rs φ
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, qbfFromPrefix,
          List.foldr_cons, ↓reduceIte, Bool.false_eq_true, QBF.rounds]
        rw [← qbfFromPrefix, ih]
        rfl
    rw [mem_TQBFCNF]
    change TQBF.Mem (QBF.rounds x.rounds (QBF.ofCNF x.matrix)) ↔
      TQBF.Mem (qbfFromPrefix (prenexCNFToQBF x).quantifiers
        (QBF.ofCNF (prenexCNFToQBF x).matrix))
    dsimp only [prenexCNFToQBF]
    rw [hqbf_eq]

/-- **Lower bound of Theorem `thm:sne`**: `SNE` is `PSPACE`-hard. -/
theorem SNE_pspaceHard : PSPACEHard encSNEInstance SNE :=
  TQBFCNF_pspaceComplete.2.trans (polyTimeReducible_TQBFCNF_QBF.trans polyTimeReducible_QBF_SNE)

/-- **Theorem `thm:sne` (`main.tex:908-911`, `main.tex:1085`)**: the Strategy Non-Emptiness problem
`SNE` is `PSPACE`-complete. -/
theorem SNE_pspaceComplete : PSPACEComplete encSNEInstance SNE :=
  ⟨SNE_mem_PSPACE, SNE_pspaceHard⟩

end PolyTimeQBF

end QBFReduction

end Papers.arxiv_2209_10322
