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

public import Papers.arxiv_2209_10322.PathMembership
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Theorem (`main.tex:1091-1093`): Path Non-Emptiness (`PNE`) is `NP`-complete

Formalizes the Path Non-Emptiness decision problem `PNE` (Section 5 of `arXiv:2209.10322`) and
proves it is `NP`-complete:

## Main definitions

* `Papers.arxiv_2209_10322.PNEInstance`, `Papers.arxiv_2209_10322.encPNEInstance`,
  `Papers.arxiv_2209_10322.PNE`: concrete instances and decision problem for Path Non-Emptiness.
* `Papers.arxiv_2209_10322.satToPNE`: polynomial-time reduction from `SAT` to `PNE`
  (`main.tex:1095`), instantiating the 1-player specialization of `qbfToSNE` with attack tree
  `SAND(start, AND(p₁, …, pₖ))`.

## Main results

* `Papers.arxiv_2209_10322.PNE_mem_NP`: `PNE ∈ NP` via the shortest-path bound
  `exists_mem_pathSemantics_length_le` and polynomial-time path-membership checking (`pmDecide`).
* `Papers.arxiv_2209_10322.polyTimeReducible_SAT_PNE`: `SAT ≤_p PNE`.
* `Papers.arxiv_2209_10322.PNE_npHard`, `Papers.arxiv_2209_10322.PNE_npComplete`:
  Theorem (`main.tex:1091-1093`) (`PNE` is `NP`-complete).
-/

public section

namespace Papers.arxiv_2209_10322

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

/-! ### Path Non-Emptiness (`PNE`) problem and `NP` membership -/

section PNEMembership

/-- An instance of the Path Non-Emptiness problem `PNE`: a concrete finite transition system `ts`
and an attack tree `tree`. -/
@[ext]
structure PNEInstance : Type where
  /-- Concrete transition system `S`. -/
  ts : ConcreteTS
  /-- Attack tree `τ`. -/
  tree : AttackTree ℕ
  deriving DecidableEq

/-- Standard binary encoding of `PNEInstance`. -/
def encPNEInstance : PNEInstance ↪ List Bool :=
  (⟨fun x => (x.ts, x.tree), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]⟩ : PNEInstance ↪ ConcreteTS × AttackTree ℕ).trans
    (encPair encConcreteTS encAttackTree)

/-- Explicit formula for `encPNEInstance`. -/
theorem encPNEInstance_apply (x : PNEInstance) :
    encPNEInstance x = encPair encConcreteTS encAttackTree (x.ts, x.tree) := by rfl

/-- The **Path Non-Emptiness problem `PNE`** (Section 5 of `arXiv:2209.10322`):
`(ts, τ) ∈ PNE` iff `Paths_{ts}(τ) ≠ ∅`. -/
@[expose]
def PNE : Set PNEInstance :=
  {x | (pathSemantics x.ts.toTS x.tree).Nonempty}

/-- Witness checker for `PNE`: checks whether candidate path `π` belongs to `Paths_{ts}(τ)`. -/
@[expose]
def pneCheck (p : PNEInstance × List ℕ) : Bool :=
  pmDecide ⟨p.1.ts, p.1.tree, p.2⟩

private theorem computableInPolyTime_pne_rep :
    ComputableInPolyTime (fun x : PNEInstance => (x.ts, x.tree)) encPNEInstance
      (encPair encConcreteTS encAttackTree) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_pne_mk :
    ComputableInPolyTime (fun p : ConcreteTS × AttackTree ℕ => PNEInstance.mk p.1 p.2)
      (encPair encConcreteTS encAttackTree) encPNEInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_pneCheck :
    ComputableInPolyTime pneCheck (encPair encPNEInstance (encList encNat)) encBool := by
  open ComputableInPolyTime in
  have hts : ComputableInPolyTime (fun p : PNEInstance × List ℕ => p.1.ts)
      (encPair encPNEInstance (encList encNat)) encConcreteTS :=
    ((fst _ _).comp computableInPolyTime_pne_rep).comp (fst _ _)
  have hτ : ComputableInPolyTime (fun p : PNEInstance × List ℕ => p.1.tree)
      (encPair encPNEInstance (encList encNat)) encAttackTree :=
    ((snd _ _).comp computableInPolyTime_pne_rep).comp (fst _ _)
  have hπ : ComputableInPolyTime (fun p : PNEInstance × List ℕ => p.2)
      (encPair encPNEInstance (encList encNat)) (encList encNat) := snd _ _
  have hmk : ComputableInPolyTime
      (fun q : ConcreteTS × AttackTree ℕ × List ℕ => PMInstance.mk q.1 q.2.1 q.2.2)
      (encPair encConcreteTS (encPair encAttackTree (encList encNat))) encPMInstance :=
    of_eq fun q => encPMInstance_apply ⟨q.1, q.2.1, q.2.2⟩
  have harg := hmk.comp (hts.prod (hτ.prod hπ))
  unfold pneCheck
  simpa only [Function.comp_def] using computableInPolyTime_pmDecide.comp harg

private theorem pne_component_bounds (x : PNEInstance) :
    x.ts.val.length ≤ (encPNEInstance x).length ∧
      x.tree.numLeaves ≤ (encPNEInstance x).length := by
  have h1 : x.ts.val.length ≤ (encList (encList encNat) x.ts.val).length :=
    length_le_length_encList _ _
  have h2 : x.tree.numLeaves ≤ (encAttackTree x.tree).length :=
    AttackTree.numLeaves_le_length_enc x.tree
  have hL : (encConcreteTS x.ts).length ≤ (encPNEInstance x).length := by
    rw [encPNEInstance_apply]
    exact length_le_encPair_left encConcreteTS encAttackTree (x.ts, x.tree)
  have hR : (encAttackTree x.tree).length ≤ (encPNEInstance x).length := by
    rw [encPNEInstance_apply]
    exact length_le_encPair_right encConcreteTS encAttackTree (x.ts, x.tree)
  have hTS := congrArg List.length (encConcreteTS_apply x.ts)
  simp only [length_encPair] at hTS
  omega

/-- **Upper bound of Theorem (`main.tex:1091-1093`)**: `PNE ∈ NP`. Every non-empty path semantics
contains a witness path of length at most `|S| × numLeaves(τ)`
(`exists_mem_pathSemantics_length_le`), which is verified in polynomial time by `pmDecide`. -/
theorem PNE_mem_NP : PNE ∈ NP encPNEInstance := by
  refine mem_NP_of_check (p := Polynomial.C 3 * (Polynomial.X + 1) ^ 3)
    (Decoder.list Decoder.nat) computableInPolyTime_pneCheck ?_ ?_
  · intro x π hchk
    have hpm := (pmDecide_eq_true_iff ⟨x.ts, x.tree, π⟩).mp hchk
    obtain ⟨hbound, hsem⟩ := hpm
    exact ⟨liftPath x.ts.val.length π hbound, hsem⟩
  · intro x hne
    obtain ⟨π', hπ'mem, hπ'len⟩ := exists_mem_pathSemantics_length_le x.ts.toTS x.tree hne
    simp only [Fintype.card_fin] at hπ'len
    let π : List ℕ := π'.map Fin.val
    have hbound : ∀ s ∈ π, s < x.ts.val.length := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      exact v.isLt
    have hlift : liftPath x.ts.val.length π hbound = π' := by
      apply List.ext_getElem
      · simp [π]
      · intro i h1 h2
        apply Fin.ext
        rw [getElem_liftPath]
        simp [π]
    refine ⟨π, ?_, ?_⟩
    · rw [pneCheck, pmDecide_eq_true_iff]
      exact ⟨hbound, hlift ▸ hπ'mem⟩
    · obtain ⟨hV, hL⟩ := pne_component_bounds x
      set n := (encPNEInstance x).length
      have hlen_π : π.length ≤ n * n := by
        have hmul : x.ts.val.length * x.tree.numLeaves ≤ n * n := Nat.mul_le_mul hV hL
        have hlen_eq : π.length = π'.length := by simp [π]
        omega
      have hentry : ∀ s ∈ π, (encNat s).length ≤ n := by
        intro s hs
        have hslt : s < x.ts.val.length := hbound s hs
        have h1 : (encNat s).length = s.size := by simp only [encNat_apply, Nat.size_eq_bits_len]
        have h2 : s.size ≤ s := Nat.size_le_self s
        omega
      have hlist := length_encList_le encNat π hentry
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have hstep : π.length * (2 * n + 1) ≤ (n * n) * (2 * n + 1) :=
        Nat.mul_le_mul_right _ hlen_π
      nlinarith

end PNEMembership

/-! ### `SAT ≤_p PNE` and `NP`-completeness (`main.tex:1091-1095`) -/

section PNEHardness

/-- Fixed trivially-true `PNE` instance. -/
@[expose]
def trivialTruePNE : PNEInstance :=
  ⟨⟨[[0]], [(0, 0)]⟩, .leaf (.var 0)⟩

/-- Fixed trivially-false `PNE` instance. -/
@[expose]
def trivialFalsePNE : PNEInstance :=
  ⟨⟨[[]], []⟩, .leaf .bot⟩

private theorem trivialTruePNE_mem_PNE : trivialTruePNE ∈ PNE := by
  refine ⟨[⟨0, by simp [trivialTruePNE]⟩], ?_⟩
  change _ ∈ pathSemantics trivialTruePNE.ts.toTS (.leaf (.var 0))
  rw [mem_pathSemantics_leaf]
  exact ⟨IsStepChain.singleton _, by simp [TransitionSystem.satisfies_iff,
    BoolFormula.satisfies_var, ConcreteTS.mem_toTS_val, trivialTruePNE]⟩

private theorem trivialFalsePNE_notMem_PNE : trivialFalsePNE ∉ PNE := by
  rintro ⟨π, hsem⟩
  change π ∈ pathSemantics trivialFalsePNE.ts.toTS (.leaf .bot) at hsem
  rw [mem_pathSemantics_leaf] at hsem
  exact hsem.2

/-- Propositional valuation table for the SAT-to-PNE transition system (`main.tex:1095`). -/
@[expose]
def satTSVal (φ : CNF ℕ) : List (List ℕ) :=
  let vs := φ.vars
  [0] :: (List.range vs.length).flatMap fun i =>
    let v := vs.getD i 0
    let isLast := !(vs.drop (i + 1)).contains v
    let posClauses :=
      if isLast then
        ((List.range φ.length).filter fun j => (φ.getD j []).contains (v, true)).map (· + 1)
      else []
    let negClauses :=
      if isLast then
        ((List.range φ.length).filter fun j => (φ.getD j []).contains (v, false)).map (· + 1)
      else []
    [posClauses, negClauses]

/-- Directed edges of the layered DAG transition system with `m ≥ 1` variable layers. -/
@[expose]
def satTSEdges (m : ℕ) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2)] ++
    (List.range (m - 1)).flatMap fun i =>
      [(2 * i + 1, 2 * (i + 1) + 1), (2 * i + 1, 2 * (i + 1) + 2),
       (2 * i + 2, 2 * (i + 1) + 1), (2 * i + 2, 2 * (i + 1) + 2)]

/-- Concrete transition system built from a CNF formula `φ`. -/
@[expose]
def satTS (φ : CNF ℕ) : ConcreteTS :=
  ⟨satTSVal φ, satTSEdges φ.vars.length⟩

/-- **Polynomial-time reduction from `SAT` to `PNE`** (`main.tex:1095`). -/
@[expose]
def satToPNE (φ : CNF ℕ) : PNEInstance :=
  if φ.isEmpty then
    trivialTruePNE
  else if φ.vars.isEmpty then
    trivialFalsePNE
  else
    ⟨satTS φ, sandAndTree φ.length⟩

private theorem length_flatMap_pair' {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun a => [f a, g a]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]; omega

private theorem getElem_flatMap_pair_even' {α β : Type*} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun a => [f a, g a])[2 * i]'(by rw [length_flatMap_pair']; omega) = f l[i] := by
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

private theorem getElem_flatMap_pair_odd' {α β : Type*} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun a => [f a, g a])[2 * i + 1]'(by rw [length_flatMap_pair']; omega) = g l[i] := by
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

private theorem length_satTSVal (φ : CNF ℕ) : (satTSVal φ).length = 2 * φ.vars.length + 1 := by
  simp only [satTSVal, List.length_cons, length_flatMap_pair', List.length_range]

private theorem satTSVal_getElem_pos (φ : CNF ℕ) (i : ℕ) (hi : i < φ.vars.length) :
    (satTSVal φ)[2 * i + 1]'(by rw [length_satTSVal]; omega) =
      if !(φ.vars.drop (i + 1)).contains φ.vars[i] then
        ((List.range φ.length).filter fun j => (φ.getD j []).contains (φ.vars[i], true)).map (· + 1)
      else [] := by
  simp only [satTSVal, List.getElem_cons_succ]
  have h := getElem_flatMap_pair_even' (List.range φ.vars.length)
    (fun i =>
      if !(φ.vars.drop (i + 1)).contains (φ.vars.getD i 0) then
        ((List.range φ.length).filter fun j =>
          (φ.getD j []).contains (φ.vars.getD i 0, true)).map (· + 1)
      else [])
    (fun i =>
      if !(φ.vars.drop (i + 1)).contains (φ.vars.getD i 0) then
        ((List.range φ.length).filter fun j =>
          (φ.getD j []).contains (φ.vars.getD i 0, false)).map (· + 1)
      else [])
    i (by simp [hi])
  simpa only [List.getElem_range, List.getD_eq_getElem _ _ hi] using h

private theorem satTSVal_getElem_neg (φ : CNF ℕ) (i : ℕ) (hi : i < φ.vars.length) :
    (satTSVal φ)[2 * i + 2]'(by rw [length_satTSVal]; omega) =
      if !(φ.vars.drop (i + 1)).contains φ.vars[i] then
        ((List.range φ.length).filter fun j =>
          (φ.getD j []).contains (φ.vars[i], false)).map (· + 1)
      else [] := by
  simp only [satTSVal, List.getElem_cons_succ]
  have h := getElem_flatMap_pair_odd' (List.range φ.vars.length)
    (fun i =>
      if !(φ.vars.drop (i + 1)).contains (φ.vars.getD i 0) then
        ((List.range φ.length).filter fun j =>
          (φ.getD j []).contains (φ.vars.getD i 0, true)).map (· + 1)
      else [])
    (fun i =>
      if !(φ.vars.drop (i + 1)).contains (φ.vars.getD i 0) then
        ((List.range φ.length).filter fun j =>
          (φ.getD j []).contains (φ.vars.getD i 0, false)).map (· + 1)
      else [])
    i (by simp [hi])
  simpa only [List.getElem_range, List.getD_eq_getElem _ _ hi] using h

private theorem satTS_start_iff (φ : CNF ℕ) (s : Fin (satTS φ).val.length) :
    0 ∈ (satTS φ).toTS.val s ↔ s = ⟨0, by simp [satTS, length_satTSVal]⟩ := by
  rcases s with ⟨sv, hsv⟩
  simp only [ConcreteTS.mem_toTS_val, satTS, Fin.ext_iff]
  cases sv with
  | zero => simp [satTSVal]
  | succ k =>
    have hlt : k + 1 < 2 * φ.vars.length + 1 := by
      simp only [satTS, length_satTSVal] at hsv; omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    by_cases hev : k % 2 = 0
    · set i := k / 2
      have hk : k + 1 = 2 * i + 1 := by omega
      have hi : i < φ.vars.length := by omega
      rw [show (satTSVal φ)[k + 1]'(by rw [length_satTSVal]; omega) =
        (satTSVal φ)[2 * i + 1]'(by rw [length_satTSVal]; omega) by congr 1]
      rw [satTSVal_getElem_pos φ i hi]
      split_ifs <;> simp
    · set i := k / 2
      have hk : k + 1 = 2 * i + 2 := by omega
      have hi : i < φ.vars.length := by omega
      rw [show (satTSVal φ)[k + 1]'(by rw [length_satTSVal]; omega) =
        (satTSVal φ)[2 * i + 2]'(by rw [length_satTSVal]; omega) by congr 1]
      rw [satTSVal_getElem_neg φ i hi]
      split_ifs <;> simp

private theorem satTSEdges_layer (m u v : ℕ) (h : (u, v) ∈ satTSEdges m) :
    (v + 1) / 2 = (u + 1) / 2 + 1 := by
  simp only [satTSEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, Prod.mk.injEq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, -, h4⟩
  · omega
  · omega
  · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem satTS_no_in_zero (φ : CNF ℕ) (s : Fin (satTS φ).val.length) :
    ¬(satTS φ).toTS.trans s ⟨0, by simp [satTS, length_satTSVal]⟩ := by
  intro h
  have hlay := satTSEdges_layer φ.vars.length s.val 0 h
  omega

private theorem exists_last_index' {α : Type*} (vs : List α) {v : α}
    (hv : v ∈ vs) : ∃ i, ∃ hi : i < vs.length, vs[i] = v ∧ v ∉ vs.drop (i + 1) := by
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

private theorem last_index_unique {α : Type*} {vs : List α} {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) (heq : vs[i] = vs[j])
    (hlast_i : vs[i] ∉ vs.drop (i + 1)) (hlast_j : vs[j] ∉ vs.drop (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hlast_i
    rw [heq]
    have hmem : vs[j] ∈ vs.drop (i + 1) := by
      have hidx : j - (i + 1) < (vs.drop (i + 1)).length := by simp; omega
      have hget : (vs.drop (i + 1))[j - (i + 1)]'hidx = vs[j] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]
      exact List.getElem_mem hidx
    exact hmem
  · apply hlast_j
    rw [← heq]
    have hmem : vs[i] ∈ vs.drop (j + 1) := by
      have hidx : i - (j + 1) < (vs.drop (j + 1)).length := by simp; omega
      have hget : (vs.drop (j + 1))[i - (j + 1)]'hidx = vs[i] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]
      exact List.getElem_mem hidx
    exact hmem

/-- Exact semantic correctness of `satToPNE`: `φ ∈ SAT ↔ satToPNE φ ∈ PNE`. -/
theorem satToPNE_mem_PNE_iff (φ : CNF ℕ) : φ ∈ SAT ↔ satToPNE φ ∈ PNE := by
  unfold satToPNE
  cases hφ : φ with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, trivialTruePNE_mem_PNE, iff_true]
    exact ⟨fun _ => false, rfl⟩
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    set ψ : CNF ℕ := c :: cs
    by_cases hv : ψ.vars.isEmpty = true
    · simp only [hv, ↓reduceIte, trivialFalsePNE_notMem_PNE, iff_false]
      rintro ⟨σ, hsat⟩
      have hc_nil : c = [] := by
        cases hc : c with
        | nil => rfl
        | cons l ls =>
          simp only [ψ, CNF.vars, hc, List.flatten_cons, List.cons_append, List.map_cons,
            List.isEmpty_cons] at hv
          exact absurd hv (by decide)
      simp [ψ, hc_nil] at hsat
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hψ_pos : 0 < ψ.length := by simp [ψ]
      have hvs_pos : 0 < ψ.vars.length := by
        cases h : ψ.vars with
        | nil => simp [ψ, h] at hv
        | cons _ _ => simp
      constructor
      · rintro ⟨σ, hsat⟩
        -- Build the full path `[0, u₀, …, u_{m-1}]` determined by `σ`.
        let fullPath : List (Fin (satTS ψ).val.length) :=
          ⟨0, by simp [satTS, length_satTSVal]⟩ ::
            (List.range ψ.vars.length).attach.map fun ⟨i, hi⟩ =>
              ⟨if σ (ψ.vars[i]'(List.mem_range.mp hi)) then 2 * i + 1 else 2 * i + 2, by
                have hi' := List.mem_range.mp hi
                simp only [satTS, length_satTSVal]
                split_ifs <;> omega⟩
        have hfull_path : (satTS ψ).toTS.IsPath fullPath := by
          rw [TransitionSystem.isPath_iff, IsStepChain.iff_forall_getElem]
          refine ⟨by simp [fullPath], fun t ht => ?_⟩
          simp only [fullPath, List.length_cons, List.length_map, List.length_attach,
            List.length_range] at ht
          cases t with
          | zero =>
            simp only [fullPath, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
              List.getElem_attach, List.getElem_range, ConcreteTS.toTS_trans, satTS, satTSEdges,
              List.mem_append, List.mem_cons]
            split_ifs <;> simp
          | succ r =>
            simp only [fullPath, List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
              List.getElem_range, ConcreteTS.toTS_trans, satTS, satTSEdges, List.mem_append,
              List.mem_flatMap, List.mem_range]
            right
            refine ⟨r, by omega, ?_⟩
            split_ifs <;> simp
        -- Every clause `j < ψ.length` is satisfied at some index `idx(j) ∈ 1 .. ψ.vars.length`.
        have hex_clause : ∀ j < ψ.length, ∃ idx, ∃ hlt : idx < fullPath.length, 1 ≤ idx ∧
            (j + 1) ∈ (satTS ψ).toTS.val (fullPath[idx]'hlt) := by
          intro j hj
          have hc := (CNF.eval_eq_true_iff σ ψ).mp hsat ψ[j] (List.getElem_mem hj)
          obtain ⟨⟨v, b⟩, hlit, hval⟩ := (Clause.eval_eq_true_iff σ ψ[j]).mp hc
          have hv_mem : v ∈ ψ.vars :=
            List.mem_map.mpr ⟨(v, b), List.mem_flatten.mpr ⟨ψ[j], List.getElem_mem hj, hlit⟩, rfl⟩
          obtain ⟨i, hi, hget_v, hlast⟩ := exists_last_index' ψ.vars hv_mem
          refine ⟨i + 1, by simp [fullPath, hi], by omega, ?_⟩
          simp only [fullPath, List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
            List.getElem_range, ConcreteTS.mem_toTS_val, satTS]
          have hlastB : (!(ψ.vars.drop (i + 1)).contains ψ.vars[i]) = true := by
            simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, hget_v]
            exact hlast
          have hσb : σ ψ.vars[i] = b := by rw [hget_v, hval]
          cases b
          · simp only [hσb, Bool.false_eq_true, ↓reduceIte]
            rw [satTSVal_getElem_neg ψ i hi, hlastB]
            simp only [↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
              List.contains_eq_mem, decide_eq_true_eq]
            exact ⟨j, ⟨hj, by rw [List.getD_eq_getElem _ _ hj, hget_v]; exact hlit⟩, rfl⟩
          · simp only [hσb, ↓reduceIte]
            rw [satTSVal_getElem_pos ψ i hi, hlastB]
            simp only [↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
              List.contains_eq_mem, decide_eq_true_eq]
            exact ⟨j, ⟨hj, by rw [List.getD_eq_getElem _ _ hj, hget_v]; exact hlit⟩, rfl⟩
        -- Choose the maximum satisfying index `M` over all clauses `j < ψ.length`.
        have hmax : ∀ k, 0 < k → k ≤ ψ.length →
            ∃ M, ∃ hMlt : M < fullPath.length, 1 ≤ M ∧
              (∃ j < k, (j + 1) ∈ (satTS ψ).toTS.val (fullPath[M]'hMlt)) ∧
              ∀ j < k, ∃ idx, ∃ hidx : idx ≤ M,
                (j + 1) ∈ (satTS ψ).toTS.val (fullPath[idx]'(by omega)) := by
          intro k
          induction k with
          | zero => intro hk; omega
          | succ k ih =>
            intro _ hk_le
            cases k with
            | zero =>
              obtain ⟨idx, hlt, h1, hsat0⟩ := hex_clause 0 hψ_pos
              exact ⟨idx, hlt, h1, ⟨0, by omega, hsat0⟩,
                fun j hj => ⟨idx, le_refl _, by
                  have hj0 : j = 0 := by omega
                  rw [hj0]
                  exact hsat0⟩⟩
            | succ k' =>
              obtain ⟨M₁, hlt1, h1, ⟨j₁, hj₁, hsat₁⟩, hall₁⟩ := ih (by omega) (by omega)
              obtain ⟨idx, hlt', h1', hsat_new⟩ := hex_clause (k' + 1) (by omega)
              by_cases hle : idx ≤ M₁
              · refine ⟨M₁, hlt1, h1, ⟨j₁, by omega, hsat₁⟩, fun j hj => ?_⟩
                by_cases hltj : j < k' + 1
                · exact hall₁ j hltj
                · have hjeq : j = k' + 1 := by omega
                  rw [hjeq]
                  exact ⟨idx, hle, hsat_new⟩
              · refine ⟨idx, hlt', h1', ⟨k' + 1, by omega, hsat_new⟩, fun j hj => ?_⟩
                by_cases hltj : j < k' + 1
                · obtain ⟨idx', hle', hsat'⟩ := hall₁ j hltj
                  exact ⟨idx', by omega, hsat'⟩
                · have hjeq : j = k' + 1 := by omega
                  rw [hjeq]
                  exact ⟨idx, le_refl _, hsat_new⟩
        obtain ⟨M, hMlt, _, ⟨j₀, hj₀, hsatM⟩, hallM⟩ := hmax ψ.length hψ_pos (le_refl _)
        refine ⟨fullPath.take (M + 1), ?_⟩
        rw [mem_pathSemantics_sandAndTree_iff _ _ hψ_pos ⟨0, by simp [satTS, length_satTSVal]⟩
          (satTS_start_iff ψ) (satTS_no_in_zero ψ)]
        have hne_tk : fullPath.take (M + 1) ≠ [] := by
          intro he
          have hlen := congrArg List.length he
          simp only [List.length_take, List.length_nil] at hlen
          omega
        have hgl_tk : (fullPath.take (M + 1)).getLast hne_tk = fullPath[M]'hMlt := by
          rw [List.getLast_eq_getElem]
          have hlen : (fullPath.take (M + 1)).length = M + 1 := List.length_take_of_le (by omega)
          simp only [List.getElem_take, hlen, Nat.add_sub_cancel]
        refine ⟨hfull_path.of_prefix (List.take_prefix _ _) hne_tk, ?_, ⟨j₀, hj₀, hgl_tk ▸ hsatM⟩,
          fun j hj => ?_⟩
        · simp [fullPath]
        · obtain ⟨idx, hle_idx, hsat_idx⟩ := hallM j hj
          have hidx_tk : idx < (fullPath.take (M + 1)).length := by simp; omega
          have hget_tk : (fullPath.take (M + 1))[idx]'hidx_tk = fullPath[idx]'(by omega) :=
            List.getElem_take
          exact ⟨fullPath[idx]'(by omega), hget_tk ▸ List.getElem_mem hidx_tk, hsat_idx⟩
      · rintro ⟨π, hsem⟩
        rw [mem_pathSemantics_sandAndTree_iff _ _ hψ_pos ⟨0, by simp [satTS, length_satTSVal]⟩
          (satTS_start_iff ψ) (satTS_no_in_zero ψ)] at hsem
        obtain ⟨hpath, hhead, -, hall⟩ := hsem
        -- Along `π`, layer strictly increases by 1 at each step, so no layer is visited twice.
        have hlayer_step : ∀ (t : ℕ) (ht : t < π.length), (π[t].val + 1) / 2 = t := by
          intro t
          induction t with
          | zero =>
            intro ht
            cases π with
            | nil => simp at ht
            | cons a as =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              simp [hhead]
          | succ t ih =>
            intro ht
            have hstep := (IsStepChain.iff_forall_getElem.mp hpath).2 t ht
            have hlay := satTSEdges_layer ψ.vars.length π[t].val π[t + 1].val hstep
            rw [hlay, ih (by omega)]
        have hdisj : ∀ (i : ℕ),
            ¬((∃ s ∈ π, s.val = 2 * i + 1) ∧ (∃ s ∈ π, s.val = 2 * i + 2)) := by
          rintro i ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩
          obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem hs₁
          obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem hs₂
          have hl1 := hlayer_step t₁ ht₁
          have hl2 := hlayer_step t₂ ht₂
          have hteq : t₁ = t₂ := by omega
          subst hteq
          omega
        classical
        let σ : ℕ → Bool := fun v =>
          if ∃ s ∈ π, ∃ i, ∃ hi : i < ψ.vars.length,
              ψ.vars[i] = v ∧ v ∉ ψ.vars.drop (i + 1) ∧ s.val = 2 * i + 1
          then true else false
        refine ⟨σ, (CNF.eval_eq_true_iff σ ψ).mpr fun c' hc' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        obtain ⟨s, hs, hsat⟩ := hall j hj
        rw [ConcreteTS.mem_toTS_val] at hsat
        simp only [satTS] at hsat
        cases hsv : s.val with
        | zero => simp [hsv, satTSVal] at hsat
        | succ k =>
          have hlt : k + 1 < 2 * ψ.vars.length + 1 := by
            have := s.isLt; simp only [satTS, length_satTSVal] at this; omega
          set i := k / 2
          have hi : i < ψ.vars.length := by omega
          rw [Clause.eval_eq_true_iff]
          by_cases hev : k % 2 = 0
          · have hk : k + 1 = 2 * i + 1 := by omega
            have hsat' : j + 1 ∈ (satTSVal ψ)[2 * i + 1]'(by rw [length_satTSVal]; omega) := by
              convert hsat using 2
              omega
            rw [satTSVal_getElem_pos ψ i hi] at hsat'
            split_ifs at hsat' with hlast
            · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hlast
              simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
                decide_eq_true_eq] at hsat'
              obtain ⟨j', ⟨_, hlit⟩, hjeq⟩ := hsat'
              have : j' = j := by omega
              subst this
              rw [List.getD_eq_getElem _ _ hj] at hlit
              refine ⟨(ψ.vars[i], true), hlit, ?_⟩
              simp only [σ]
              split_ifs with hex
              · rfl
              · exfalso
                exact hex ⟨s, hs, i, hi, rfl, hlast, by omega⟩
            · simp at hsat'
          · have hk : k + 1 = 2 * i + 2 := by omega
            have hsat' : j + 1 ∈ (satTSVal ψ)[2 * i + 2]'(by rw [length_satTSVal]; omega) := by
              convert hsat using 2
              omega
            rw [satTSVal_getElem_neg ψ i hi] at hsat'
            split_ifs at hsat' with hlast
            · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hlast
              simp only [List.mem_map, List.mem_filter, List.mem_range, List.contains_eq_mem,
                decide_eq_true_eq] at hsat'
              obtain ⟨j', ⟨_, hlit⟩, hjeq⟩ := hsat'
              have : j' = j := by omega
              subst this
              rw [List.getD_eq_getElem _ _ hj] at hlit
              refine ⟨(ψ.vars[i], false), hlit, ?_⟩
              simp only [σ]
              split_ifs with hex
              · exfalso
                obtain ⟨s', hs', i', hi', hv_eq, hlast', hs'val⟩ := hex
                have hieq : i' = i := last_index_unique hi' hi hv_eq (hv_eq ▸ hlast') hlast
                subst hieq
                exact hdisj i ⟨⟨s', hs', hs'val⟩, ⟨s, hs, by omega⟩⟩
              · rfl
            · simp at hsat'

/-- `satTSVal` is computable in polynomial time. -/
private theorem computableInPolyTime_satTSVal :
    ComputableInPolyTime satTSVal encCNF (encList (encList encNat)) := by
  open ComputableInPolyTime in
  have hvs : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have hbody : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        let v := p.1.vars.getD p.2 0
        let isLast := !(p.1.vars.drop (p.2 + 1)).contains v
        [if isLast then
            ((List.range p.1.length).filter fun j =>
              (p.1.getD j []).contains (v, true)).map (· + 1)
          else [],
         if isLast then
            ((List.range p.1.length).filter fun j =>
              (p.1.getD j []).contains (v, false)).map (· + 1)
          else []])
      (encPair encCNF encUnary) (encList (encList encNat)) := by
    set encP := encPair encCNF encUnary
    have hφ : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1) encP encCNF := fst _ _
    have hi : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) encP encUnary := snd _ _
    have hv : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.vars.getD p.2 0) encP encNat :=
      listGetDWithInput (hvs.comp hφ) hi 0
    have hdrop : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.vars.drop (p.2 + 1))
        encP (encList encNat) :=
      listDropWithInput (hvs.comp hφ) (unary_add' hi (const 1))
    have hlast : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => !(p.1.vars.drop (p.2 + 1)).contains (p.1.vars.getD p.2 0))
        encP encBool := by
      have hany : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ =>
            !(p.1.vars.drop (p.2 + 1)).any fun u => decide (u = p.1.vars.getD p.2 0))
          encP encBool :=
        bool_not.comp (anyWithInput hdrop (decide_eq' (snd _ _) (hv.comp (fst _ _))))
      convert hany using 1
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_eq_mem,
        decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun h ⟨_, hm, he⟩ => h (he ▸ hm), fun h hm => h ⟨_, hm, rfl⟩⟩
    have hclauses (pol : Bool) : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          ((List.range p.1.length).filter fun j =>
            (p.1.getD j []).contains (p.1.vars.getD p.2 0, pol)).map (· + 1))
        encP (encList encNat) := by
      have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length) encP encUnary :=
        (length_list _).comp hφ
      have hfilt : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ =>
            (List.range p.1.length).filter fun j =>
              (p.1.getD j []).contains (p.1.vars.getD p.2 0, pol))
          encP (encList encUnary) := by
        refine filterWithInput (range.comp hlen) ?_
        have hcl : ComputableInPolyTime
            (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1.getD q.2 [])
            (encPair encP encUnary) (encList (encPair encNat encBool)) :=
          listGetDWithInput (hφ.comp (fst _ _)) (snd _ _) []
        have hlit : ComputableInPolyTime
            (fun q : (CNF ℕ × ℕ) × ℕ => (q.1.1.vars.getD q.1.2 0, pol))
            (encPair encP encUnary) (encPair encNat encBool) :=
          (hv.comp (fst _ _)).prod (const pol)
        have hany : ComputableInPolyTime
            (fun q : (CNF ℕ × ℕ) × ℕ =>
              (q.1.1.getD q.2 []).any fun l => decide (l = (q.1.1.vars.getD q.1.2 0, pol)))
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
  unfold satTSVal
  exact cons' (const [0]) (flatMapWithInput (range.comp ((length_list _).comp hvs)) hbody)

/-- `satTSEdges` is computable in polynomial time. -/
private theorem computableInPolyTime_satTSEdges :
    ComputableInPolyTime satTSEdges encUnary (encList (encPair encNat encNat)) := by
  open ComputableInPolyTime in
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        [(2 * p.2 + 1, 2 * (p.2 + 1) + 1), (2 * p.2 + 1, 2 * (p.2 + 1) + 2),
         (2 * p.2 + 2, 2 * (p.2 + 1) + 1), (2 * p.2 + 2, 2 * (p.2 + 1) + 2)])
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
      snd _ _
    have ha1 := unary_to_binary.comp (unary_add' (unary_mul' (const 2) hi) (const 1))
    have ha2 := unary_to_binary.comp (unary_add' (unary_mul' (const 2) hi) (const 2))
    have hb1 := unary_to_binary.comp
      (unary_add' (unary_mul' (const 2) (unary_add' hi (const 1))) (const 1))
    have hb2 := unary_to_binary.comp
      (unary_add' (unary_mul' (const 2) (unary_add' hi (const 1))) (const 2))
    exact cons' (ha1.prod hb1)
      (cons' (ha1.prod hb2) (cons' (ha2.prod hb1) (cons' (ha2.prod hb2) (const []))))
  unfold satTSEdges
  exact cons' (const (0, 1))
    (cons' (const (0, 2)) (flatMapWithInput (range.comp (unary_sub' id' (const 1))) hbody))

/-- `satToPNE` is computable in polynomial time. -/
theorem computableInPolyTime_satToPNE :
    ComputableInPolyTime satToPNE encCNF encPNEInstance := by
  open ComputableInPolyTime in
  have hvs : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have hφEmp : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by fun_prop
  have hvEmp : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.isEmpty) encCNF encBool := by
    fun_prop
  have hts : ComputableInPolyTime satTS encCNF encConcreteTS := by
    unfold satTS
    exact computableInPolyTime_concreteTS_mk.comp
      (computableInPolyTime_satTSVal.prod
        (computableInPolyTime_satTSEdges.comp ((length_list _).comp hvs)))
  have htree : ComputableInPolyTime (fun φ : CNF ℕ => sandAndTree φ.length) encCNF encAttackTree :=
    computableInPolyTime_sandAndTree.comp (length_list _)
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ => PNEInstance.mk (satTS φ) (sandAndTree φ.length))
      encCNF encPNEInstance :=
    computableInPolyTime_pne_mk.comp (hts.prod htree)
  unfold satToPNE
  exact ite' hφEmp (const trivialTruePNE) (ite' hvEmp (const trivialFalsePNE) hmain)

/-- **Polynomial-time reduction `SAT ≤_p PNE`** (`main.tex:1095`). -/
theorem polyTimeReducible_SAT_PNE : PolyTimeReducible encCNF encPNEInstance SAT PNE :=
  ⟨satToPNE, computableInPolyTime_satToPNE, satToPNE_mem_PNE_iff⟩

/-- **Lower bound of Theorem (`main.tex:1091-1093`)**: `PNE` is `NP`-hard. -/
theorem PNE_npHard : NPHard encPNEInstance PNE :=
  CookLevin.SAT_npComplete.2.trans polyTimeReducible_SAT_PNE

/-- **Theorem (`main.tex:1091-1093`)**: the Path Non-Emptiness problem `PNE` is `NP`-complete. -/
theorem PNE_npComplete : NPComplete encPNEInstance PNE :=
  ⟨PNE_mem_NP, PNE_npHard⟩

end PNEHardness

end Papers.arxiv_2209_10322
