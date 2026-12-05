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

public import Papers.arxiv_2209_10322.SMMembership
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Theorem `thm:SM` (`main.tex:1102-1105`): Strategy Membership (`SM`) is `coNP`-complete

Completes the proof of Theorem `thm:SM` (Section 5 of `arXiv:2209.10322`) by giving the
polynomial-time reduction `UNSAT ≤_p SM` on a Defender-only game arena with a positional
(`numMem = 0`) Attacker strategy (`main.tex:1109`), and combining it with `SM_mem_coNP`.

## Main definitions

* `Papers.arxiv_2209_10322.unsatArena`, `Papers.arxiv_2209_10322.unsatTree`,
  `Papers.arxiv_2209_10322.unsatToSM`: polynomial-time reduction from `UNSAT` to `SM` using a
  Defender-only game arena and a positional (`numMem = 0`) strategy (`main.tex:1109`).

## Main results

* `Papers.arxiv_2209_10322.unsatToSM_mem_SM_iff`: `φ ∈ UNSAT ↔ unsatToSM φ ∈ SM`.
* `Papers.arxiv_2209_10322.computableInPolyTime_unsatToSM`,
  `Papers.arxiv_2209_10322.polyTimeReducible_UNSAT_SM`,
  `Papers.arxiv_2209_10322.SM_coNPHard`: `UNSAT ≤_p SM` and `coNP`-hardness (`main.tex:1109`).
* `Papers.arxiv_2209_10322.SM_coNPComplete`: **Theorem `thm:SM` (`main.tex:1102-1105`)**,
  `SM` is `coNP`-complete.

## References

* Thomas Brihaye, Sophie Pinchinat, Alexandre Terefenko, *Adversarial Formal Semantics of Attack
  Trees and Related Problems*, EPTCS 370 (GandALF 2022), pp. 163–178,
  DOI `10.4204/EPTCS.370.11`, `arXiv:2209.10322`.
-/

public section

namespace Papers.arxiv_2209_10322

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### `UNSAT ≤_p SM` and `coNP`-completeness (`thm:SM`, `main.tex:1109`) -/

section SMHardness

/-- Fixed trivially-true `SM` instance (positional strategy winning immediately at `0`). -/
@[expose]
def trivialTrueSM : SMInstance :=
  ⟨⟨[[0]], 0, 0, [[[0]]]⟩, .leaf (.var 0), ⟨0, 0, [], [], 0⟩⟩

/-- Fixed trivially-false `SM` instance (leaf `⊥`, no winning witness). -/
@[expose]
def trivialFalseSM : SMInstance :=
  ⟨⟨[[]], 0, 0, [[[0]]]⟩, .leaf .bot, ⟨0, 0, [], [], 0⟩⟩

private theorem trivialTrueSM_mem_SM : trivialTrueSM ∈ SM := by
  refine ⟨by simp [trivialTrueSM], ?_⟩
  rw [exists_witness_finiteMemory_iff_forall_bounded]
  intro h hcons hhead hlen
  refine ⟨[⟨0, by simp [trivialTrueSM]⟩], ?_, ?_⟩
  · cases h with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨as, rfl⟩
  · change [⟨0, _⟩] ∈ pathSemantics trivialTrueSM.arena.toGameArena.toTransitionSystem
      (.leaf (.var 0))
    rw [mem_pathSemantics_leaf]
    exact ⟨IsStepChain.singleton _, by
      simp [TransitionSystem.satisfies_iff, BoolFormula.satisfies_var,
        GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val, trivialTrueSM]⟩

private theorem trivialFalseSM_notMem_SM : trivialFalseSM ∉ SM := by
  rintro ⟨_, T, ⟨_, hfin, hleaves⟩, -⟩
  obtain ⟨w, hw, -⟩ := STree.exists_leaf_of_mem_words hfin T.root_mem_words
  have hsem : w ∈ pathSemantics trivialFalseSM.arena.toGameArena.toTransitionSystem (.leaf .bot) :=
    hleaves hw
  rw [mem_pathSemantics_leaf] at hsem
  exact hsem.2

/-- Propositional valuation table for the Defender-only `m`-variable arena (`main.tex:1109`):
position `0` has `[0]`, position `2 * i + 1` has `[2 * i + 1]` (variable `i` set to `true`), and
position `2 * i + 2` has `[2 * i + 2]` (variable `i` set to `false`). -/
@[expose]
def unsatArenaVal (m : ℕ) : List (List ℕ) :=
  [0] :: (List.range m).flatMap fun i => [[2 * i + 1], [2 * i + 2]]

private theorem length_unsatArenaVal (m : ℕ) : (unsatArenaVal m).length = 2 * m + 1 := by
  simp only [unsatArenaVal, List.length_cons, List.length_flatMap, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  omega

/-- Transition table for the Defender-only `m`-variable arena: Attacker has 1 action (`Fin 1`),
Defender has 2 actions (`Fin 2`, where `1 ↦ true` and `0 ↦ false`), moving layer-by-layer from `0`
through layers `0, …, m - 1` and self-looping at the final layer. -/
@[expose]
def unsatArenaTrans (m : ℕ) : List (List (List ℕ)) :=
  [[2, 1]] :: (List.range m).flatMap fun i =>
    if i + 1 < m then
      [[[2 * (i + 1) + 2, 2 * (i + 1) + 1]], [[2 * (i + 1) + 2, 2 * (i + 1) + 1]]]
    else
      [[[2 * i + 1, 2 * i + 1]], [[2 * i + 2, 2 * i + 2]]]

private theorem length_unsatArenaTrans (m : ℕ) : (unsatArenaTrans m).length = 2 * m + 1 := by
  have hlen : ∀ i ∈ List.range m,
      (if i + 1 < m then
        [[[2 * (i + 1) + 2, 2 * (i + 1) + 1]], [[2 * (i + 1) + 2, 2 * (i + 1) + 1]]]
      else
        [[[2 * i + 1, 2 * i + 1]], [[2 * i + 2, 2 * i + 2]]]).length = 2 := by
    intro i _; split_ifs <;> rfl
  simp only [unsatArenaTrans, List.length_cons, List.length_flatMap]
  rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  omega

/-- The Defender-only game arena for `m` variable positions (`main.tex:1109`). -/
@[expose]
def unsatArena (m : ℕ) : ConcreteGameArena :=
  ⟨unsatArenaVal m, 0, 1, unsatArenaTrans m⟩

/-- Constant positional (`numMem = 0`) Attacker strategy starting at position `0`. -/
@[expose]
def constZeroStrat : ConcreteFMStrategy :=
  ⟨0, 0, [], [], 0⟩

/-- Last index `i < vs.length` at which variable `v` occurs in `vs` (computed via `filter`). -/
@[expose]
def lastVarIdx (vs : List ℕ) (v : ℕ) : ℕ :=
  let idxs := (List.range vs.length).filter fun i => decide (vs.getD i 0 = v)
  idxs.getD (idxs.length - 1) 0

/-- Proposition encoding that literal `l = (v, b)` is *falsified* by the value chosen at
`lastVarIdx vs v`: `2 * i + 2` for positive literal `(v, true)`, and `2 * i + 1` for negative
literal `(v, false)`. -/
@[expose]
def falsProp (vs : List ℕ) (l : ℕ × Bool) : ℕ :=
  if l.2 then 2 * lastVarIdx vs l.1 + 2 else 2 * lastVarIdx vs l.1 + 1

/-- Attack tree `AND(falsProp l₀, …, falsProp l_r)` expressing that every literal of clause `c` is
falsified. -/
@[expose]
def clauseFalsTree (vs : List ℕ) : Clause ℕ → AttackTree ℕ
  | [] => .leaf .top
  | l :: ls =>
    .node .and (.leaf (.var (falsProp vs l)))
      (ls.map fun l' => .leaf (.var (falsProp vs l')))

/-- Attack tree `OR_{c ∈ φ} AND_{l ∈ c} falsProp(l)` expressing that some clause of `φ` is
falsified. -/
@[expose]
def unsatTree (φ : CNF ℕ) : AttackTree ℕ :=
  match φ with
  | [] => .leaf .bot
  | c :: cs => .node .or (clauseFalsTree φ.vars c) (cs.map (clauseFalsTree φ.vars))

/-- Polynomial-time reduction from `UNSAT` to `SM` (`main.tex:1109`). -/
@[expose]
def unsatToSM (φ : CNF ℕ) : SMInstance :=
  if φ.isEmpty then trivialFalseSM
  else if φ.any List.isEmpty then trivialTrueSM
  else ⟨unsatArena φ.vars.length, unsatTree φ, constZeroStrat⟩

private theorem getElem_flatMap_pair_even {α β : Type} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun a => [f a, g a])[2 * i]'(by
      simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul]; omega) = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ r =>
      have hr : r < as.length := by simpa using hi
      have heq : 2 * (r + 1) = (2 * r) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        heq]
      exact ih r hr

private theorem getElem_flatMap_pair_odd {α β : Type} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun a => [f a, g a])[2 * i + 1]'(by
      simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul]; omega) = g l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ r =>
      have hr : r < as.length := by simpa using hi
      have heq : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        heq]
      exact ih r hr

private theorem unsatArenaVal_getElem (m : ℕ) (s : Fin (unsatArena m).val.length) :
    (unsatArena m).val[s.val] = [s.val] := by
  rcases s with ⟨v, hv⟩
  have hlt : v < 2 * m + 1 := by
    simp only [unsatArena, length_unsatArenaVal] at hv; exact hv
  cases v with
  | zero => simp [unsatArena, unsatArenaVal]
  | succ k =>
    set i := k / 2
    have hi : i < m := by omega
    by_cases hmod : k % 2 = 0
    · have hk : k = 2 * i := by omega
      have h := getElem_flatMap_pair_even (List.range m)
        (fun j => [2 * j + 1]) (fun j => [2 * j + 2]) i (by simp [hi])
      simp only [List.getElem_range] at h
      simp only [unsatArena, unsatArenaVal, List.getElem_cons_succ, hk]
      rw [h]
    · have hk : k = 2 * i + 1 := by omega
      have h := getElem_flatMap_pair_odd (List.range m)
        (fun j => [2 * j + 1]) (fun j => [2 * j + 2]) i (by simp [hi])
      simp only [List.getElem_range] at h
      simp only [unsatArena, unsatArenaVal, List.getElem_cons_succ, hk]
      rw [h]

private theorem unsatArenaTrans_getElem_step (m i : ℕ) (hi : i < m) :
    (unsatArenaTrans m)[2 * i + 1]'(by rw [length_unsatArenaTrans]; omega) =
      (if i + 1 < m then [[2 * (i + 1) + 2, 2 * (i + 1) + 1]] else [[2 * i + 1, 2 * i + 1]]) ∧
    (unsatArenaTrans m)[2 * i + 2]'(by rw [length_unsatArenaTrans]; omega) =
      (if i + 1 < m then [[2 * (i + 1) + 2, 2 * (i + 1) + 1]] else [[2 * i + 2, 2 * i + 2]]) := by
  let f : ℕ → List (List ℕ) := fun j =>
    if j + 1 < m then [[2 * (j + 1) + 2, 2 * (j + 1) + 1]] else [[2 * j + 1, 2 * j + 1]]
  let g : ℕ → List (List ℕ) := fun j =>
    if j + 1 < m then [[2 * (j + 1) + 2, 2 * (j + 1) + 1]] else [[2 * j + 2, 2 * j + 2]]
  have hbody : ((List.range m).flatMap fun j =>
      if j + 1 < m then
        [[[2 * (j + 1) + 2, 2 * (j + 1) + 1]], [[2 * (j + 1) + 2, 2 * (j + 1) + 1]]]
      else
        [[[2 * j + 1, 2 * j + 1]], [[2 * j + 2, 2 * j + 2]]]) =
      (List.range m).flatMap fun j => [f j, g j] := by
    refine List.flatMap_congr fun j _ => ?_
    simp only [f, g]
    split_ifs <;> rfl
  constructor
  · simp only [unsatArenaTrans, List.getElem_cons_succ, hbody]
    have h := getElem_flatMap_pair_even (List.range m) f g i (by simp [hi])
    simp only [List.getElem_range] at h
    exact h
  · simp only [unsatArenaTrans, List.getElem_cons_succ, hbody]
    have h := getElem_flatMap_pair_odd (List.range m) f g i (by simp [hi])
    simp only [List.getElem_range] at h
    exact h

private theorem unsatArena_stepPos_zero (m : ℕ) (hm : 0 < m) (a₁ : Fin 1) (a₂ : Fin 2) :
    (unsatArena m).stepPos 0 a₁.val a₂.val = if a₂.val = 1 then 1 else 2 := by
  have ha₁ : a₁.val = 0 := by omega
  simp only [ConcreteGameArena.stepPos_eq, ConcreteGameArena.rawTrans_eq, unsatArena,
    unsatArenaTrans, ha₁, List.getD_cons_zero, length_unsatArenaVal]
  fin_cases a₂ <;> simp <;> omega

private theorem unsatArena_stepPos_layer (m i : ℕ) (hi : i + 1 < m) (b : Bool)
    (a₁ : Fin 1) (a₂ : Fin 2) :
    (unsatArena m).stepPos (if b then 2 * i + 1 else 2 * i + 2) a₁.val a₂.val =
      if a₂.val = 1 then 2 * (i + 1) + 1 else 2 * (i + 1) + 2 := by
  have ha₁ : a₁.val = 0 := by omega
  have htr := unsatArenaTrans_getElem_step m i (by omega)
  have hlt1 : 2 * i + 1 < (unsatArenaTrans m).length := by rw [length_unsatArenaTrans]; omega
  have hlt2 : 2 * i + 2 < (unsatArenaTrans m).length := by rw [length_unsatArenaTrans]; omega
  simp only [ConcreteGameArena.stepPos_eq, ConcreteGameArena.rawTrans_eq, unsatArena, ha₁,
    length_unsatArenaVal]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt2, htr.2, hi]
    fin_cases a₂ <;> simp <;> omega
  · simp only [↓reduceIte, List.getD_eq_getElem _ _ hlt1, htr.1, hi]
    fin_cases a₂ <;> simp <;> omega

private theorem unsatArena_stepPos_last (m i : ℕ) (hi : i + 1 = m) (b : Bool)
    (a₁ : Fin 1) (a₂ : Fin 2) :
    (unsatArena m).stepPos (if b then 2 * i + 1 else 2 * i + 2) a₁.val a₂.val =
      if b then 2 * i + 1 else 2 * i + 2 := by
  have ha₁ : a₁.val = 0 := by omega
  have htr := unsatArenaTrans_getElem_step m i (by omega)
  have hlt1 : 2 * i + 1 < (unsatArenaTrans m).length := by rw [length_unsatArenaTrans]; omega
  have hlt2 : 2 * i + 2 < (unsatArenaTrans m).length := by rw [length_unsatArenaTrans]; omega
  have hnot : ¬(i + 1 < m) := by omega
  simp only [ConcreteGameArena.stepPos_eq, ConcreteGameArena.rawTrans_eq, unsatArena, ha₁,
    length_unsatArenaVal]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt2, htr.2, hnot]
    fin_cases a₂ <;> simp <;> omega
  · simp only [↓reduceIte, List.getD_eq_getElem _ _ hlt1, htr.1, hnot]
    fin_cases a₂ <;> simp <;> omega

private theorem lastVarIdx_lt {vs : List ℕ} {v : ℕ} (hv : v ∈ vs) :
    lastVarIdx vs v < vs.length := by
  let idxs := (List.range vs.length).filter fun i => decide (vs.getD i 0 = v)
  have hne : idxs ≠ [] := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    intro hemp
    have hmem : i ∈ idxs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hi, by rw [List.getD_eq_getElem _ _ hi]; simp⟩
    rw [hemp] at hmem
    simp at hmem
  have hlt : idxs.length - 1 < idxs.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)
  have hmem : idxs[idxs.length - 1]'hlt ∈ idxs := List.getElem_mem hlt
  have hlt' : idxs[idxs.length - 1]'hlt < vs.length :=
    List.mem_range.mp (List.mem_filter.mp hmem).1
  dsimp only [lastVarIdx]
  change idxs.getD (idxs.length - 1) 0 < vs.length
  rw [List.getD_eq_getElem _ _ hlt]
  exact hlt'

private theorem lastVarIdx_getElem {vs : List ℕ} {v : ℕ} (hv : v ∈ vs) :
    vs[lastVarIdx vs v]'(lastVarIdx_lt hv) = v := by
  let idxs := (List.range vs.length).filter fun i => decide (vs.getD i 0 = v)
  have hne : idxs ≠ [] := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    intro hemp
    have hmem : i ∈ idxs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hi, by rw [List.getD_eq_getElem _ _ hi]; simp⟩
    rw [hemp] at hmem
    simp at hmem
  have hlt : idxs.length - 1 < idxs.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)
  have hmem : idxs[idxs.length - 1]'hlt ∈ idxs := List.getElem_mem hlt
  obtain ⟨hrange, heq⟩ := List.mem_filter.mp hmem
  have hlt_vs : idxs[idxs.length - 1]'hlt < vs.length := List.mem_range.mp hrange
  have heq' : vs[idxs[idxs.length - 1]'hlt]'hlt_vs = v := by
    rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hlt_vs] at heq
    exact heq
  have hidx_eq : lastVarIdx vs v = idxs[idxs.length - 1]'hlt := by
    change idxs.getD (idxs.length - 1) 0 = _
    rw [List.getD_eq_getElem _ _ hlt]
  simpa only [hidx_eq] using heq'

private theorem mem_pathSemantics_clauseFalsTree_iff {S : Type*} (ts : TransitionSystem S ℕ)
    (vs : List ℕ) (l₀ : ℕ × Bool) (ls : List (ℕ × Bool)) (π : List S) :
    π ∈ pathSemantics ts (clauseFalsTree vs (l₀ :: ls)) ↔
      ∃ hpath : ts.IsPath π,
        (∃ l ∈ l₀ :: ls, falsProp vs l ∈ ts.val (π.getLast hpath.ne_nil)) ∧
        ∀ l ∈ l₀ :: ls, ∃ s ∈ π, falsProp vs l ∈ ts.val s := by
  simp only [clauseFalsTree]
  rw [mem_pathSemantics_and]
  have hmem_ch : ∀ t : AttackTree ℕ,
      t ∈ AttackTree.leaf (.var (falsProp vs l₀)) ::
        (ls.map fun l' => AttackTree.leaf (.var (falsProp vs l'))) ↔
        ∃ l ∈ l₀ :: ls, t = .leaf (.var (falsProp vs l)) := by
    intro t
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨l', hl', rfl⟩)
      · exact ⟨l₀, Or.inl rfl, rfl⟩
      · exact ⟨l', Or.inr hl', rfl⟩
    · rintro ⟨l, rfl | hl', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨l, hl', rfl⟩
  constructor
  · rintro ⟨⟨t, ht, hmem⟩, hall⟩
    obtain ⟨lStar, hlStar, rfl⟩ := (hmem_ch t).mp ht
    rw [mem_pathSemantics_leaf] at hmem
    obtain ⟨hpath, hsatStar⟩ := hmem
    refine ⟨hpath, ⟨lStar, hlStar, hsatStar⟩, fun l hl => ?_⟩
    obtain ⟨π', hπ'mem, hpr⟩ := hall _ ((hmem_ch _).mpr ⟨l, hl, rfl⟩)
    rw [mem_pathSemantics_leaf] at hπ'mem
    obtain ⟨hpath', hsat'⟩ := hπ'mem
    exact ⟨π'.getLast hpath'.ne_nil, hpr.subset (List.getLast_mem hpath'.ne_nil), hsat'⟩
  · rintro ⟨hpath, ⟨lStar, hlStar, hsatStar⟩, hall⟩
    refine ⟨⟨.leaf (.var (falsProp vs lStar)), (hmem_ch _).mpr ⟨lStar, hlStar, rfl⟩, ?_⟩,
      fun t ht => ?_⟩
    · rw [mem_pathSemantics_leaf]
      exact ⟨hpath, hsatStar⟩
    · obtain ⟨l, hl, rfl⟩ := (hmem_ch t).mp ht
      obtain ⟨s, hs, hsat⟩ := hall l hl
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
      refine ⟨π.take (idx + 1), ?_, List.take_prefix _ _⟩
      rw [mem_pathSemantics_leaf]
      have hne_tk : π.take (idx + 1) ≠ [] := by
        intro he
        have hlen := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hlen
        omega
      have hgl_tk : (π.take (idx + 1)).getLast hne_tk = π[idx]'hidx := by
        rw [List.getLast_eq_getElem]
        have hlen : (π.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
        simp only [List.getElem_take, hlen, Nat.add_sub_cancel]
      exact ⟨hpath.of_prefix (List.take_prefix _ _) hne_tk, by
        simpa [TransitionSystem.satisfies_iff, BoolFormula.satisfies_var, hgl_tk] using hsat⟩

/-- Correctness of the `UNSAT`-to-`SM` reduction (`main.tex:1109`):
`φ ∈ UNSAT ↔ unsatToSM φ ∈ SM`. -/
theorem unsatToSM_mem_SM_iff (φ : CNF ℕ) : φ ∈ UNSAT ↔ unsatToSM φ ∈ SM := by
  unfold unsatToSM
  cases hφ : φ with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, trivialFalseSM_notMem_SM, iff_false, mem_UNSAT,
      not_not]
    exact ⟨fun _ => false, by simp [CNF.eval]⟩
  | cons c₀ cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    set ψ : CNF ℕ := c₀ :: cs
    by_cases hemp : ψ.any List.isEmpty = true
    · simp only [hemp, ↓reduceIte, trivialTrueSM_mem_SM, iff_true, mem_UNSAT]
      rintro ⟨σ, hsat⟩
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hemp
      have hc_nil : c = [] := List.isEmpty_iff.mp hce
      have hceval := (CNF.eval_eq_true_iff σ ψ).mp hsat c hc
      rw [hc_nil] at hceval
      simp [Clause.eval] at hceval
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hnonempty : ∀ c ∈ ψ, c ≠ [] := by
        intro c hc he
        exact hemp (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
      have hc₀_ne : c₀ ≠ [] := hnonempty c₀ (List.mem_cons_self ..)
      have hm : 0 < ψ.vars.length := by
        cases hc₀ : c₀ with
        | nil => exact (hc₀_ne hc₀).elim
        | cons l ls =>
          have hmem : l.1 ∈ ψ.vars :=
            List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c₀, List.mem_cons_self ..,
              by rw [hc₀]; exact List.mem_cons_self ..⟩, rfl⟩
          exact List.length_pos_of_mem hmem
      set m := ψ.vars.length
      set G := unsatArena m
      set τ := unsatTree ψ
      set fm := constZeroStrat.toFiniteMemoryStrategy G
      have hstart0 : constZeroStrat.startPos < G.val.length := by
        simp [constZeroStrat, G, unsatArena, length_unsatArenaVal]
      have hsm_iff : (⟨G, τ, constZeroStrat⟩ : SMInstance) ∈ SM ↔
          ∀ h : List (Fin G.val.length),
            G.toGameArena.IsConsistentHistory₁ fm.toStrategy h →
            h.head? = some ⟨0, hstart0⟩ →
            h.length = Fintype.card (Fin G.val.length) * Fintype.card (Fin 1) * τ.numLeaves + 1 →
            ∃ h', h' <+: h ∧ h' ∈ arenaPathSemantics G.toGameArena τ := by
        constructor
        · rintro ⟨_, T, hT, hpref⟩
          exact (exists_witness_finiteMemory_iff_forall_bounded G.toGameArena τ fm
            ⟨0, hstart0⟩).mp ⟨T, hT, hpref⟩
        · intro hall
          exact ⟨hstart0, (exists_witness_finiteMemory_iff_forall_bounded G.toGameArena τ fm
            ⟨0, hstart0⟩).mpr hall⟩
      rw [hsm_iff, mem_UNSAT]
      constructor
      · intro hunsat h hcons hhead hlen
        have hleaves_pos : 1 ≤ τ.numLeaves := AttackTree.one_le_numLeaves τ
        have hm_le_len : m + 1 ≤ h.length := by
          have hlen' : h.length = (2 * m + 1) * τ.numLeaves + 1 := by
            simpa only [Fintype.card_fin, Nat.mul_one, G, unsatArena, length_unsatArenaVal] using
              hlen
          have h1 : (2 * m + 1) * 1 ≤ (2 * m + 1) * τ.numLeaves :=
            Nat.mul_le_mul_left _ hleaves_pos
          omega
        have hlayer : ∀ i (hi : i < m),
            (h[i + 1]'(by omega)).val = 2 * i + 1 ∨ (h[i + 1]'(by omega)).val = 2 * i + 2 := by
          intro i
          induction i with
          | zero =>
            intro _
            obtain ⟨a₂, ha₂⟩ := hcons.2 0 (by omega)
            have h0 : h[0]'(by omega) = ⟨0, hstart0⟩ := by
              cases h with
              | nil => simp at hhead
              | cons a as => simpa using hhead
            have ha₁_lt : (fm.toStrategy ⟨h.take 1, hcons.1.of_prefix (List.take_prefix _ _)
                (by simp [hcons.1.ne_nil])⟩).val < 1 := by
              simp [G, unsatArena]
            have ha₂_lt : a₂.val < 2 := by simpa [G, unsatArena] using a₂.isLt
            let a₁' : Fin 1 := ⟨_, ha₁_lt⟩
            let a₂' : Fin 2 := ⟨a₂.val, ha₂_lt⟩
            have hval : (unsatArena m).stepPos (h[0]'(by omega)).val a₁'.val a₂'.val =
                (h[0 + 1]'(by omega)).val := congrArg Fin.val ha₂
            rw [h0] at hval
            change (unsatArena m).stepPos 0 a₁'.val a₂'.val = (h[0 + 1]'(by omega)).val at hval
            rw [unsatArena_stepPos_zero m hm a₁' a₂'] at hval
            split_ifs at hval
            · left; exact hval.symm
            · right; exact hval.symm
          | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            obtain ⟨a₂, ha₂⟩ := hcons.2 (r + 1) (by omega)
            have ha₁_lt : (fm.toStrategy ⟨h.take (r + 2), hcons.1.of_prefix (List.take_prefix _ _)
                (by simp [hcons.1.ne_nil])⟩).val < 1 := by
              simp [G, unsatArena]
            have ha₂_lt : a₂.val < 2 := by simpa [G, unsatArena] using a₂.isLt
            let a₁' : Fin 1 := ⟨_, ha₁_lt⟩
            let a₂' : Fin 2 := ⟨a₂.val, ha₂_lt⟩
            have hval : (unsatArena m).stepPos (h[r + 1]'(by omega)).val a₁'.val a₂'.val =
                (h[r + 1 + 1]'(by omega)).val := congrArg Fin.val ha₂
            rcases hprev with hpos | hneg
            · have hstep := unsatArena_stepPos_layer m r hr true a₁' a₂'
              simp only [↓reduceIte] at hstep
              rw [hpos, hstep] at hval
              split_ifs at hval
              · left; exact hval.symm
              · right; exact hval.symm
            · have hstep := unsatArena_stepPos_layer m r hr false a₁' a₂'
              simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              rw [hneg, hstep] at hval
              split_ifs at hval
              · left; exact hval.symm
              · right; exact hval.symm
        let σ : ℕ → Bool := fun v =>
          if hv : v ∈ ψ.vars then
            decide ((h[lastVarIdx ψ.vars v + 1]'(by
              have := lastVarIdx_lt hv; omega)).val = 2 * lastVarIdx ψ.vars v + 1)
          else false
        have hnot_sat : CNF.eval σ ψ = false := by
          cases hev : CNF.eval σ ψ
          · rfl
          · exact (hunsat ⟨σ, hev⟩).elim
        have hex_false_clause : ∃ c ∈ ψ, Clause.eval σ c = false := by
          by_contra hall_c
          push Not at hall_c
          have hall_true : ∀ c ∈ ψ, Clause.eval σ c = true := fun c hc => by
            cases hce : Clause.eval σ c
            · exact (hall_c c hc hce).elim
            · rfl
          have htrue := (CNF.eval_eq_true_iff σ ψ).mpr hall_true
          rw [htrue] at hnot_sat
          exact Bool.noConfusion hnot_sat
        obtain ⟨c, hc_mem, hc_false⟩ := hex_false_clause
        have hlits_false : ∀ l ∈ c, σ l.1 ≠ l.2 := by
          intro l hl heq
          have hct := (Clause.eval_eq_true_iff σ c).mpr ⟨l, hl, heq⟩
          rw [hct] at hc_false
          exact Bool.noConfusion hc_false
        have hlit_sat : ∀ l ∈ c,
            ∃ idx, ∃ hlt : idx < m, idx = lastVarIdx ψ.vars l.1 ∧
              falsProp ψ.vars l ∈ G.toGameArena.toTransitionSystem.val (h[idx + 1]'(by omega)) := by
          rintro ⟨v, b⟩ hl
          have hv : v ∈ ψ.vars :=
            List.mem_map.mpr ⟨(v, b), List.mem_flatten.mpr ⟨c, hc_mem, hl⟩, rfl⟩
          have hlt : lastVarIdx ψ.vars v < m := lastVarIdx_lt hv
          refine ⟨lastVarIdx ψ.vars v, hlt, rfl, ?_⟩
          have hval_eq : G.toGameArena.toTransitionSystem.val
              (h[lastVarIdx ψ.vars v + 1]'(by omega)) =
              {p | p ∈ [(h[lastVarIdx ψ.vars v + 1]'(by omega)).val]} := by
            ext p
            simp only [GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val,
              Set.mem_ofPred_eq]
            change p ∈ (unsatArena m).val[(h[lastVarIdx ψ.vars v + 1]'(by omega)).val] ↔ _
            rw [unsatArenaVal_getElem m]
          rw [hval_eq, Set.mem_ofPred_eq, List.mem_singleton]
          have hlf := hlits_false (v, b) hl
          have hlay := hlayer (lastVarIdx ψ.vars v) hlt
          simp only [falsProp]
          simp only [σ, hv, ↓reduceDIte] at hlf
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hdec : decide ((h[lastVarIdx ψ.vars v + 1]'(by omega)).val =
                2 * lastVarIdx ψ.vars v + 1) = true := by
              cases hd : decide ((h[lastVarIdx ψ.vars v + 1]'(by omega)).val =
                  2 * lastVarIdx ψ.vars v + 1)
              · exact (hlf hd).elim
              · rfl
            exact (of_decide_eq_true hdec).symm
          · simp only [↓reduceIte]
            have hne : (h[lastVarIdx ψ.vars v + 1]'(by omega)).val ≠
                2 * lastVarIdx ψ.vars v + 1 := fun heq => hlf (decide_eq_true heq)
            rcases hlay with h1 | h2
            · exact (hne h1).elim
            · exact h2.symm
        cases hc_eq : c with
        | nil => exact (hnonempty c hc_mem hc_eq).elim
        | cons l₀ ls =>
          have hmax : ∀ (l' : ℕ × Bool) (ls' : List (ℕ × Bool)),
              (∀ l ∈ l' :: ls', l ∈ c) →
              ∃ M, ∃ _ : M < m,
                (∃ l ∈ l' :: ls', lastVarIdx ψ.vars l.1 = M) ∧
                ∀ l ∈ l' :: ls', lastVarIdx ψ.vars l.1 ≤ M := by
            intro l' ls'
            induction ls' generalizing l' with
            | nil =>
              intro hsub
              obtain ⟨idx, hlt, heq, -⟩ := hlit_sat l' (hsub l' (List.mem_cons_self ..))
              refine ⟨idx, hlt, ⟨l', List.mem_cons_self .., heq.symm⟩, fun l hl => ?_⟩
              simp only [List.mem_singleton] at hl
              rw [hl, ← heq]
            | cons l₁ ls'' ih =>
              intro hsub
              obtain ⟨M₁, hlt1, ⟨la, hla, hMa⟩, hall₁⟩ :=
                ih l₁ (fun l hl => hsub l (List.mem_cons_of_mem _ hl))
              obtain ⟨idx, hlt0, heq0, -⟩ := hlit_sat l' (hsub l' (List.mem_cons_self ..))
              by_cases hle : idx ≤ M₁
              · refine ⟨M₁, hlt1, ⟨la, List.mem_cons_of_mem _ hla, hMa⟩, fun l hl => ?_⟩
                rcases List.mem_cons.mp hl with rfl | hl'
                · omega
                · exact hall₁ l hl'
              · refine ⟨idx, hlt0, ⟨l', List.mem_cons_self .., heq0.symm⟩, fun l hl => ?_⟩
                rcases List.mem_cons.mp hl with rfl | hl'
                · omega
                · have := hall₁ l hl'; omega
          obtain ⟨M, hMlt, ⟨lStar, hlStar, hMlStar⟩, hallM⟩ :=
            hmax l₀ ls (fun l hl => hc_eq ▸ hl)
          refine ⟨h.take (M + 2), List.take_prefix _ _, ?_⟩
          rw [mem_arenaPathSemantics]
          simp only [τ, unsatTree]
          rw [mem_pathSemantics_or]
          have hc_in_trees : clauseFalsTree ψ.vars (l₀ :: ls) ∈
              clauseFalsTree ψ.vars c₀ :: cs.map (clauseFalsTree ψ.vars) := by
            rw [← hc_eq]
            rcases List.mem_cons.mp hc_mem with rfl | hcs
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hcs)
          refine ⟨clauseFalsTree ψ.vars (l₀ :: ls), hc_in_trees, ?_⟩
          rw [mem_pathSemantics_clauseFalsTree_iff]
          have hne_tk : h.take (M + 2) ≠ [] := by
            intro he
            have hlt := congrArg List.length he
            simp only [List.length_take, List.length_nil] at hlt
            omega
          have hpath_tk : G.toGameArena.toTransitionSystem.IsPath (h.take (M + 2)) :=
            hcons.1.isStepChain.of_prefix (List.take_prefix _ _) hne_tk
          have hgl_tk : (h.take (M + 2)).getLast hne_tk = h[M + 1]'(by omega) := by
            rw [List.getLast_eq_getElem]
            have hlen_tk : (h.take (M + 2)).length = M + 2 := List.length_take_of_le (by omega)
            simp only [List.getElem_take, hlen_tk]
            rfl
          refine ⟨hpath_tk, ?_, fun l hl => ?_⟩
          · obtain ⟨idx, _, heq, hsat⟩ := hlit_sat lStar (hc_eq ▸ hlStar)
            have : idx = M := by omega
            subst this
            exact ⟨lStar, hlStar, hgl_tk ▸ hsat⟩
          · obtain ⟨idx, _, heq, hsat⟩ := hlit_sat l (hc_eq ▸ hl)
            have hle_M : idx ≤ M := by rw [heq]; exact hallM l hl
            have hidx_tk : idx + 1 < (h.take (M + 2)).length := by simp; omega
            have hget_tk : (h.take (M + 2))[idx + 1]'hidx_tk = h[idx + 1]'(by omega) :=
              List.getElem_take
            exact ⟨h[idx + 1]'(by omega), hget_tk ▸ List.getElem_mem hidx_tk, hsat⟩
      · intro hall ⟨σ, hsat⟩
        set L := Fintype.card (Fin G.val.length) * Fintype.card (Fin 1) * τ.numLeaves + 1
        have hleaves_pos : 1 ≤ τ.numLeaves := AttackTree.one_le_numLeaves τ
        have hm_le_L : m + 1 ≤ L := by
          have hL_eq : L = (2 * m + 1) * τ.numLeaves + 1 := by
            simp only [L, Fintype.card_fin, Nat.mul_one, G, unsatArena, length_unsatArenaVal]
          have h1 : (2 * m + 1) * 1 ≤ (2 * m + 1) * τ.numLeaves :=
            Nat.mul_le_mul_left _ hleaves_pos
          omega
        let stateAt (t : ℕ) : Fin G.val.length :=
          if t = 0 then ⟨0, hstart0⟩
          else
            let i := min (t - 1) (m - 1)
            ⟨if σ (ψ.vars[i]'(by omega)) then 2 * i + 1 else 2 * i + 2, by
              simp only [G, unsatArena, length_unsatArenaVal]; split_ifs <;> omega⟩
        let h : List (Fin G.val.length) := (List.range L).map stateAt
        have hh_len : h.length = L := by simp [h]
        have hh_head : h.head? = some ⟨0, hstart0⟩ := by
          cases hL : L with
          | zero => omega
          | succ L' =>
            simp only [h, hL, List.range_succ_eq_map, List.map_cons, List.head?_cons, stateAt,
              ↓reduceIte]
        have hh_step : ∀ t (ht : t + 1 < h.length),
            ∃ a₂ : Fin 2, G.toGameArena.trans (h[t]'(by omega)) ⟨0, by omega⟩ a₂ = h[t + 1]'ht := by
          intro t ht
          have htL : t + 1 < L := by rw [hh_len] at ht; exact ht
          simp only [h, List.getElem_map, List.getElem_range]
          cases t with
          | zero =>
            refine ⟨⟨if σ (ψ.vars[0]'hm) then 1 else 0, by split_ifs <;> omega⟩, Fin.ext ?_⟩
            simp only [stateAt, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, Nat.zero_min]
            change (unsatArena m).stepPos 0 (⟨0, by omega⟩ : Fin 1).val
              (⟨if σ (ψ.vars[0]'hm) then 1 else 0, by split_ifs <;> omega⟩ : Fin 2).val = _
            rw [unsatArena_stepPos_zero m hm]
            cases σ (ψ.vars[0]'hm) <;> simp
          | succ r =>
            by_cases hr : r + 1 < m
            · refine ⟨⟨if σ (ψ.vars[r + 1]'hr) then 1 else 0, by split_ifs <;> omega⟩, Fin.ext ?_⟩
              have hmin1 : min r (m - 1) = r := by omega
              have hmin2 : min (r + 1) (m - 1) = r + 1 := by omega
              simp only [stateAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hmin1, hmin2]
              change (unsatArena m).stepPos
                (if σ (ψ.vars[r]'(by omega)) then 2 * r + 1 else 2 * r + 2)
                (⟨0, by omega⟩ : Fin 1).val
                (⟨if σ (ψ.vars[r + 1]'hr) then 1 else 0, by split_ifs <;> omega⟩ : Fin 2).val = _
              rw [unsatArena_stepPos_layer m r hr (σ (ψ.vars[r]'(by omega)))]
              cases σ (ψ.vars[r + 1]'hr) <;> simp
            · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
              have hmin1 : min r (m - 1) = m - 1 := by omega
              have hmin2 : min (r + 1) (m - 1) = m - 1 := by omega
              simp only [stateAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hmin1, hmin2]
              change (unsatArena m).stepPos
                (if σ (ψ.vars[m - 1]'(by omega)) then 2 * (m - 1) + 1 else 2 * (m - 1) + 2)
                (⟨0, by omega⟩ : Fin 1).val (⟨0, by omega⟩ : Fin 2).val = _
              rw [unsatArena_stepPos_last m (m - 1) (by omega) (σ (ψ.vars[m - 1]'(by omega)))]
        have hh_cons : G.toGameArena.IsConsistentHistory₁ fm.toStrategy h := by
          have hhist : G.toGameArena.IsHistory h := by
            rw [G.toGameArena.isHistory_iff_isStepChain, IsStepChain.iff_forall_getElem]
            refine ⟨by intro he; have := congrArg List.length he; simp [hh_len, L] at this,
              fun t ht => ?_⟩
            obtain ⟨a₂, ha₂⟩ := hh_step t ht
            exact ⟨⟨0, by omega⟩, a₂, ha₂⟩
          refine ⟨hhist, fun t ht => ?_⟩
          obtain ⟨a₂, ha₂⟩ := hh_step t ht
          refine ⟨a₂, ?_⟩
          have hlt1 : (fm.toStrategy ⟨h.take (t + 1), hhist.of_prefix (List.take_prefix _ _)
              (by simp [hhist.ne_nil])⟩).val < 1 := by
            simpa only [G, unsatArena] using
              (fm.toStrategy ⟨h.take (t + 1), hhist.of_prefix (List.take_prefix _ _)
                (by simp [hhist.ne_nil])⟩).isLt
          have hact0 : fm.toStrategy ⟨h.take (t + 1), hhist.of_prefix (List.take_prefix _ _)
              (by simp [hhist.ne_nil])⟩ = ⟨0, by omega⟩ :=
            Fin.ext (Nat.lt_one_iff.mp hlt1)
          rw [hact0]
          exact ha₂
        obtain ⟨h', hpr', hmem'⟩ := hall h hh_cons hh_head hh_len
        rw [mem_arenaPathSemantics] at hmem'
        simp only [τ, unsatTree] at hmem'
        rw [mem_pathSemantics_or] at hmem'
        obtain ⟨t, ht, hmem_t⟩ := hmem'
        have hex_c : ∃ c ∈ ψ, t = clauseFalsTree ψ.vars c := by
          rcases List.mem_cons.mp ht with rfl | htl
          · exact ⟨c₀, List.mem_cons_self .., rfl⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp htl
            exact ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
        obtain ⟨c, hc_mem, rfl⟩ := hex_c
        cases hc_eq : c with
        | nil => exact (hnonempty c hc_mem hc_eq).elim
        | cons l₀ ls =>
          rw [hc_eq, mem_pathSemantics_clauseFalsTree_iff] at hmem_t
          obtain ⟨_, -, hall_l⟩ := hmem_t
          have hc_true := (CNF.eval_eq_true_iff σ ψ).mp hsat c hc_mem
          obtain ⟨⟨v, b⟩, hl_mem, hl_true⟩ := (Clause.eval_eq_true_iff σ c).mp hc_true
          have hv : v ∈ ψ.vars :=
            List.mem_map.mpr ⟨(v, b), List.mem_flatten.mpr ⟨c, hc_mem, hl_mem⟩, rfl⟩
          have hidx_lt := lastVarIdx_lt hv
          have hidx_eq := lastVarIdx_getElem hv
          obtain ⟨s, hs_h', hsat_s⟩ := hall_l (v, b) (hc_eq ▸ hl_mem)
          have hs_h : s ∈ h := hpr'.subset hs_h'
          obtain ⟨t, ht_lt, rfl⟩ := List.mem_map.mp hs_h
          have hval_s : falsProp ψ.vars (v, b) = (stateAt t).val := by
            simp only [GameArena.toTransitionSystem_val, ConcreteGameArena.mem_toGameArena_val]
              at hsat_s
            change falsProp ψ.vars (v, b) ∈ (unsatArena m).val[(stateAt t).val] at hsat_s
            rw [unsatArenaVal_getElem m, List.mem_singleton] at hsat_s
            exact hsat_s
          simp only [falsProp] at hval_s
          have ht_ne0 : t ≠ 0 := by
            intro ht0; subst ht0; simp only [stateAt, ↓reduceIte] at hval_s
            cases b <;> simp at hval_s
          simp only [stateAt, ht_ne0, ↓reduceIte] at hval_s
          set i := min (t - 1) (m - 1)
          have hval_s' : (if b = true then 2 * lastVarIdx ψ.vars v + 2
              else 2 * lastVarIdx ψ.vars v + 1) =
              if σ (ψ.vars[i]'(by omega)) = true then 2 * i + 1 else 2 * i + 2 := hval_s
          have hieq : i = lastVarIdx ψ.vars v := by
            cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hval_s' <;>
              (split_ifs at hval_s' <;> omega)
          have hσv : σ (ψ.vars[i]'(by omega)) = b := by
            have hv_eq : ψ.vars[i]'(by omega) = v := by
              simpa only [hieq] using hidx_eq
            rw [hv_eq]
            exact hl_true
          rw [hσv] at hval_s'
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval_s' <;> omega

/-! ### Polynomial-time computability of `unsatToSM` and `coNP`-completeness (`thm:SM`) -/

section PolyTimeUNSAT

open ComputableInPolyTime

private theorem computableInPolyTime_unsatArenaVal :
    ComputableInPolyTime unsatArenaVal encUnary (encList (encList encNat)) := by
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ => [[2 * p.2 + 1], [2 * p.2 + 2]])
      (encPair encUnary encUnary) (encList (encList encNat)) := by
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
      snd _ _
    have h2i : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2)
        (encPair encUnary encUnary) encUnary := by
      have := unary_add' hi hi
      convert this using 1; funext p; omega
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => [2 * p.2 + 1])
        (encPair encUnary encUnary) (encList encNat) :=
      cons' (unary_to_binary.comp (unary_add' h2i (const 1))) (const [])
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => [2 * p.2 + 2])
        (encPair encUnary encUnary) (encList encNat) :=
      cons' (unary_to_binary.comp (unary_add' h2i (const 2))) (const [])
    exact cons' h1 (cons' h2 (const []))
  unfold unsatArenaVal
  exact cons' (const [0]) (flatMapWithInput range hbody)

private theorem computableInPolyTime_unsatArenaTrans :
    ComputableInPolyTime unsatArenaTrans encUnary (encList (encList (encList encNat))) := by
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if p.2 + 1 < p.1 then
          [[[2 * (p.2 + 1) + 2, 2 * (p.2 + 1) + 1]], [[2 * (p.2 + 1) + 2, 2 * (p.2 + 1) + 1]]]
        else
          [[[2 * p.2 + 1, 2 * p.2 + 1]], [[2 * p.2 + 2, 2 * p.2 + 2]]])
      (encPair encUnary encUnary) (encList (encList (encList encNat))) := by
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
      fst _ _
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
      snd _ _
    have hi1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
        (encPair encUnary encUnary) encUnary := unary_add' hi (const 1)
    have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 + 1 < p.1))
        (encPair encUnary encUnary) encBool :=
      binary_lt' (unary_to_binary.comp hi1) (unary_to_binary.comp hm)
    have h2i : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2)
        (encPair encUnary encUnary) encUnary := by
      have := unary_add' hi hi; convert this using 1; funext p; omega
    have h2i1 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * (p.2 + 1))
        (encPair encUnary encUnary) encUnary := by
      have := unary_add' hi1 hi1; convert this using 1; funext p; omega
    have htRow : ComputableInPolyTime
        (fun p : ℕ × ℕ => [[2 * (p.2 + 1) + 2, 2 * (p.2 + 1) + 1]])
        (encPair encUnary encUnary) (encList (encList encNat)) :=
      cons' (cons' (unary_to_binary.comp (unary_add' h2i1 (const 2)))
        (cons' (unary_to_binary.comp (unary_add' h2i1 (const 1))) (const []))) (const [])
    have htBranch := cons' htRow (cons' htRow (const []))
    have hodd : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2 + 1)
        (encPair encUnary encUnary) encNat := unary_to_binary.comp (unary_add' h2i (const 1))
    have heven : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2 + 2)
        (encPair encUnary encUnary) encNat := unary_to_binary.comp (unary_add' h2i (const 2))
    have hfRow1 := cons' (cons' hodd (cons' hodd (const []))) (const [])
    have hfRow2 := cons' (cons' heven (cons' heven (const []))) (const [])
    have hfBranch := cons' hfRow1 (cons' hfRow2 (const []))
    have hite := ite' hcond htBranch hfBranch
    convert hite using 1
    funext p
    by_cases h : p.2 + 1 < p.1 <;> simp [h]
  unfold unsatArenaTrans
  exact cons' (const [[2, 1]]) (flatMapWithInput range hbody)

private theorem computableInPolyTime_unsatArena :
    ComputableInPolyTime unsatArena encUnary encConcreteGameArena := by
  have hmk := computableInPolyTime_arena_mk.comp
    (computableInPolyTime_unsatArenaVal.prod
      ((const 0).prod ((const 1).prod computableInPolyTime_unsatArenaTrans)))
  unfold unsatArena
  simpa only [Function.comp_def] using hmk

private theorem computableInPolyTime_lastVarIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ => lastVarIdx p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  set encQ := encPair (encList encNat) encNat
  have hvs : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) encQ (encList encNat) := fst _ _
  have hv : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2) encQ encNat := snd _ _
  have hidxs : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun i => decide (p.1.getD i 0 = p.2))
      encQ (encList encUnary) := by
    refine filterWithInput (range.comp ((length_list _).comp hvs)) ?_
    exact decide_eq' (listGetDWithInput (hvs.comp (fst _ _)) (snd _ _) 0) (hv.comp (fst _ _))
  unfold lastVarIdx
  exact listGetDWithInput hidxs (unary_sub' ((length_list _).comp hidxs) (const 1)) 0

private theorem computableInPolyTime_falsProp :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × Bool) => falsProp p.1 p.2)
      (encPair (encList encNat) (encPair encNat encBool)) encNat := by
  set encQ := encPair (encList encNat) (encPair encNat encBool)
  have hvs : ComputableInPolyTime (fun p : List ℕ × (ℕ × Bool) => p.1)
      encQ (encList encNat) := fst _ _
  have hv : ComputableInPolyTime (fun p : List ℕ × (ℕ × Bool) => p.2.1)
      encQ encNat := (fst _ _).comp (snd _ _)
  have hb : ComputableInPolyTime (fun p : List ℕ × (ℕ × Bool) => p.2.2)
      encQ encBool := (snd _ _).comp (snd _ _)
  have hidx : ComputableInPolyTime (fun p : List ℕ × (ℕ × Bool) => lastVarIdx p.1 p.2.1)
      encQ encUnary := by
    simpa only [Function.comp_def] using computableInPolyTime_lastVarIdx.comp (hvs.prod hv)
  have h2idx : ComputableInPolyTime (fun p : List ℕ × (ℕ × Bool) => 2 * lastVarIdx p.1 p.2.1)
      encQ encUnary := by
    have := unary_add' hidx hidx
    convert this using 1; funext p; omega
  unfold falsProp
  exact ite' hb
    (unary_to_binary.comp (unary_add' h2idx (const 2)))
    (unary_to_binary.comp (unary_add' h2idx (const 1)))

private theorem tokens_clauseFalsTree (vs : List ℕ) (l₀ : ℕ × Bool) (ls : List (ℕ × Bool)) :
    (clauseFalsTree vs (l₀ :: ls)).tokens =
      ATToken.node .and ls.length ::
        (l₀ :: ls).map fun l => ATToken.leaf (.var (falsProp vs l)) := by
  have hflat : ∀ l : List (ℕ × Bool),
      ((l.map fun x => AttackTree.leaf (.var (falsProp vs x))).map AttackTree.tokens).flatten =
        l.map fun x => ATToken.leaf (.var (falsProp vs x)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, AttackTree.tokens_leaf, List.flatten_cons,
        List.singleton_append, ih]
  simp only [clauseFalsTree, AttackTree.tokens_node, AttackTree.tokens_leaf, List.length_map,
    List.map_cons, List.cons_append, List.nil_append, hflat]

private theorem tokens_unsatTree (c₀ : Clause ℕ) (cs : List (Clause ℕ))
    (hne : ∀ c ∈ c₀ :: cs, c ≠ []) :
    (unsatTree (c₀ :: cs)).tokens =
      ATToken.node .or cs.length ::
        (c₀ :: cs).flatMap fun c =>
          ATToken.node .and (c.length - 1) ::
            c.map fun l => ATToken.leaf (.var (falsProp (CNF.vars (c₀ :: cs)) l)) := by
  have hclause : ∀ c ∈ c₀ :: cs,
      (clauseFalsTree (CNF.vars (c₀ :: cs)) c).tokens =
        ATToken.node .and (c.length - 1) ::
          c.map fun l => ATToken.leaf (.var (falsProp (CNF.vars (c₀ :: cs)) l)) := by
    intro c hc
    cases c with
    | nil => exact (hne [] hc rfl).elim
    | cons l₀ ls =>
      simpa only [List.length_cons, Nat.add_sub_cancel] using
        tokens_clauseFalsTree (CNF.vars (c₀ :: cs)) l₀ ls
  simp only [unsatTree, AttackTree.tokens_node, List.length_map, List.flatMap_cons]
  rw [hclause c₀ (List.mem_cons_self ..)]
  congr 1
  congr 1
  rw [List.map_map, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun c hc => hclause c (List.mem_cons_of_mem _ hc)

/-- `unsatToSM` is computable in polynomial time. -/
theorem computableInPolyTime_unsatToSM :
    ComputableInPolyTime unsatToSM encCNF encSMInstance := by
  have hvs : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by fun_prop
  have hany : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    refine anyWithInput id' ?_
    have h2 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2)
        (encPair encCNF (encList (encPair encNat encBool))) (encList (encPair encNat encBool)) :=
      snd _ _
    fun_prop
  have harena : ComputableInPolyTime (fun φ : CNF ℕ => (unsatToSM φ).arena)
      encCNF encConcreteGameArena := by
    have hmain := computableInPolyTime_unsatArena.comp ((length_list _).comp hvs)
    have hite : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          if φ.isEmpty then trivialFalseSM.arena
          else if φ.any List.isEmpty then trivialTrueSM.arena
          else unsatArena φ.vars.length) encCNF encConcreteGameArena :=
      ite' hemp (const trivialFalseSM.arena) (ite' hany (const trivialTrueSM.arena) hmain)
    convert hite using 1
    funext φ
    unfold unsatToSM
    split_ifs <;> rfl
  have htree : ComputableInPolyTime (fun φ : CNF ℕ => (unsatToSM φ).tree)
      encCNF encAttackTree := by
    refine computableInPolyTime_attackTree_of_tokens ?_
    have hclauseTokens : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ =>
          ATToken.node .and (p.2.length - 1) ::
            p.2.map fun l => ATToken.leaf (.var (falsProp p.1.vars l)))
        (encPair encCNF (encList (encPair encNat encBool))) (encList encATToken) := by
      set encP := encPair encCNF (encList (encPair encNat encBool))
      have hc : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2)
          encP (encList (encPair encNat encBool)) := snd _ _
      have hhd : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ => ATToken.node .and (p.2.length - 1))
          encP encATToken :=
        (computableInPolyTime_atToken_node .and).comp
          (unary_sub' ((length_list _).comp hc) (const 1))
      have htl : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ => p.2.map fun l => ATToken.leaf (.var (falsProp p.1.vars l)))
          encP (encList encATToken) := by
        refine mapWithInput hc ?_
        have hfp : ComputableInPolyTime
            (fun q : (CNF ℕ × Clause ℕ) × (ℕ × Bool) => falsProp q.1.1.vars q.2)
            (encPair encP (encPair encNat encBool)) encNat := by
          simpa only [Function.comp_def] using
            computableInPolyTime_falsProp.comp
              ((hvs.comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
        exact computableInPolyTime_atToken_leafVar.comp hfp
      exact cons' hhd htl
    have hmainTokens : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          ATToken.node .or (φ.length - 1) ::
            φ.flatMap fun c =>
              ATToken.node .and (c.length - 1) ::
                c.map fun l => ATToken.leaf (.var (falsProp φ.vars l)))
        encCNF (encList encATToken) :=
      cons'
        ((computableInPolyTime_atToken_node .or).comp
          (unary_sub' ((length_list _).comp id') (const 1)))
        (flatMapWithInput id' hclauseTokens)
    have hite := ite' hemp (const trivialFalseSM.tree.tokens)
      (ite' hany (const trivialTrueSM.tree.tokens) hmainTokens)
    convert hite using 1
    funext φ
    unfold unsatToSM
    cases φ with
    | nil => simp
    | cons c₀ cs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (c₀ :: cs).any List.isEmpty = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
        exact tokens_unsatTree c₀ cs fun c hc he =>
          h1 (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
  have hstrat : ComputableInPolyTime (fun φ : CNF ℕ => (unsatToSM φ).strategy)
      encCNF encConcreteFMStrategy := by
    have hite : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          if φ.isEmpty then trivialFalseSM.strategy
          else if φ.any List.isEmpty then trivialTrueSM.strategy
          else constZeroStrat) encCNF encConcreteFMStrategy :=
      ite' hemp (const trivialFalseSM.strategy)
        (ite' hany (const trivialTrueSM.strategy) (const constZeroStrat))
    convert hite using 1
    funext φ
    unfold unsatToSM
    split_ifs <;> rfl
  have hmk : ComputableInPolyTime
      (fun q : ConcreteGameArena × AttackTree ℕ × ConcreteFMStrategy =>
        SMInstance.mk q.1 q.2.1 q.2.2)
      (encPair encConcreteGameArena (encPair encAttackTree encConcreteFMStrategy))
      encSMInstance :=
    of_eq fun q => encSMInstance_apply ⟨q.1, q.2.1, q.2.2⟩
  have hres := hmk.comp (harena.prod (htree.prod hstrat))
  simpa only [Function.comp_def] using hres

/-- `UNSAT` polynomial-time reduces to `SM` (`main.tex:1109`). -/
theorem polyTimeReducible_UNSAT_SM : PolyTimeReducible encCNF encSMInstance UNSAT SM :=
  ⟨unsatToSM, computableInPolyTime_unsatToSM, unsatToSM_mem_SM_iff⟩

/-- **Lower bound of Theorem `thm:SM`**: `SM` is `coNP`-hard (via `UNSAT ≤_p SM`). -/
theorem SM_coNPHard : coNPHard encSMInstance SM :=
  CookLevin.UNSAT_coNPComplete.2.trans polyTimeReducible_UNSAT_SM

/-- **Theorem `thm:SM` (`main.tex:1102-1105`)**: the Strategy Membership problem `SM` is
`coNP`-complete. -/
theorem SM_coNPComplete : coNPComplete encSMInstance SM :=
  ⟨SM_mem_coNP, SM_coNPHard⟩

end PolyTimeUNSAT

end SMHardness

end Papers.arxiv_2209_10322
