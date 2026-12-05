module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2202_01660.Defs
public import Papers.arxiv_2202_01660.MinSat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3: Approximation Algorithms via Reduction to MIN k-SAT

This module formalizes all definitions, claims, lemmas, algorithms, and theorems of Section 3
(`sec:approx`) of `arXiv:2202.01660` (`main.tex:241-379`):

* **DNF dissatisfaction formula `C_{ij}` and Claim 1** (`main.tex:276-318`):
  `issueDissatDNF`, `claim1_dissat_iff_dnf_eval`.
* **CNF conversion and Lemma 1 (`lem:DNFtoCNF`)** (`main.tex:323-326`, plus `k = 2` at
  `main.tex:365` and general `k` at `main.tex:368`): `issueDissatCNFExact`,
  `issueDissatCNFBounded`, `lemma1_dnf_to_cnf`, `lemma1_dnf_to_cnf_bounded`.
* **Equation (1) and Algorithm 1 (`alg:approx-msat`)** (`main.tex:330-348`): `profileToCNF`,
  `cmsApproxFromMinSat`, `computableInPolyTime_profileToCNF`,
  `computableInPolyTime_cmsApproxFromMinSat`.
* **Lemma 2 (`lem:opt`) and its general-`k` extension** (`main.tex:355-357, 365-368`):
  `totalDissat_le_satCount_profileToCNF`, `satCount_profileToCNF_le`, `lemma2_opt_le`,
  `opt_profileToCNF_le`.
* **Theorem 1 (`thm:approx-msat`)** (`main.tex:269-272`):
  `theorem1_approx_msat` (deterministic `α(1 + ρ)`-approximation reduction from any
  `α`-approximation for `MIN 2-SAT`), `theorem1_approx_msat_polyTime` (polynomial-time
  preservation), `theorem1_approx_msat_randomized` (randomized expected-cost reduction),
  `theorem1_approx_msat_unconditional_two` (unconditional polynomial-time `2(1 + ρ)`
  instantiation via Marathe–Ravi), and `approx_inDegree_le_two` (`main.tex:365`).
* **Theorem 2 (`thm:cmboundeddegree`)** (`main.tex:374-377`):
  `cmsBoundedDegreeApprox`, `theorem2_cmboundeddegree_ratio`,
  `theorem2_cmboundeddegree_polyTime` (unconditional deterministic polynomial-time
  `2(1 + ρ)`-approximation for every constant in-degree bound `k`).
-/

public section

namespace Papers.arxiv_2202_01660

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### DNF formula `C_{ij}` and Claim 1 (`main.tex:276-318`) -/

/-- Enumeration of all `2 ^ d` Boolean tuples of length `d`. -/
def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBoolLists d).map (false :: ·) ++ (allBoolLists d).map (true :: ·)

/-- Membership in `allBoolLists d` characterizes Boolean lists of length `d`. -/
theorem mem_allBoolLists_iff {d : ℕ} {t : List Bool} :
    t ∈ allBoolLists d ↔ t.length = d := by
  induction d generalizing t with
  | zero =>
    simp only [allBoolLists, List.mem_singleton, List.length_eq_zero_iff]
  | succ d ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩) <;>
        simp [ih.mp ht']
    · intro hlen
      cases t with
      | nil => simp at hlen
      | cons b t' =>
        have ht' : t' ∈ allBoolLists d := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨t', ht', rfl⟩
        · exact Or.inr ⟨t', ht', rfl⟩

/-- The DNF formula `C_{ij}` (`main.tex:276-314`) whose terms enumerate all combinations
`(t, d)` of predecessor outcomes and issue outcome that dissatisfy ballot `ib` on issue `j`. -/
def issueDissatDNF (ib : IssueBallot) (j : ℕ) : DNF ℕ :=
  (allBoolLists ib.preds.length).flatMap fun t =>
    [false, true].flatMap fun d =>
      if ib.approved.contains (t, d) then [] else [(ib.preds.zip t) ++ [(j, d)]]

private theorem term_eval_zip_eq_true_iff (s : ℕ → Bool) :
    ∀ (ps : List ℕ) (t : List Bool), t.length = ps.length →
      (Term.eval s (ps.zip t) = true ↔ ps.map s = t) := by
  intro ps
  induction ps with
  | nil =>
    intro t ht
    cases t with
    | nil => simp [Term.eval]
    | cons _ _ => simp at ht
  | cons u ps ih =>
    intro t ht
    cases t with
    | nil => simp at ht
    | cons b t' =>
      have ht' : t'.length = ps.length := by simpa using ht
      simp only [List.zip_cons_cons, Term.eval_cons, Bool.and_eq_true, List.map_cons,
        List.cons.injEq, Literal.eval, beq_iff_eq, ih t' ht']

/-- **Claim 1 (`main.tex:316-318`)**: under any outcome `s`, voter ballot `ib` is dissatisfied
with issue `j` if and only if the DNF formula `C_{ij} = issueDissatDNF ib j` evaluates to
`true`. -/
theorem claim1_dissat_iff_dnf_eval (ib : IssueBallot) (j : ℕ) (s : ℕ → Bool) :
    ib.isDissatisfied s j = true ↔ (issueDissatDNF ib j).eval s = true := by
  rw [IssueBallot.isDissatisfied_eq_true_iff, DNF.eval_eq_true_iff]
  unfold issueDissatDNF
  constructor
  · intro hnot
    refine ⟨(ib.preds.zip (ib.preds.map s)) ++ [(j, s j)], ?_, ?_⟩
    · rw [List.mem_flatMap]
      refine ⟨ib.preds.map s, mem_allBoolLists_iff.mpr (by simp), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨s j, by cases s j <;> simp, ?_⟩
      have hcont : ib.approved.contains (ib.preds.map s, s j) = false := by
        cases h : ib.approved.contains (ib.preds.map s, s j)
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hnot
      simp only [hcont, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
    · rw [Term.eval_eq_true_iff]
      intro l hl
      rw [List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · have hz := (term_eval_zip_eq_true_iff s ib.preds (ib.preds.map s) (by simp)).mpr rfl
        exact (Term.eval_eq_true_iff s _).mp hz l hl
      · rfl
  · rintro ⟨term, hmem, heval⟩
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨t, ht, hmem⟩
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨d, _, hmem⟩
    split_ifs at hmem with hcont
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      rw [Term.eval_eq_true_iff] at heval
      have hmap : ib.preds.map s = t := by
        refine (term_eval_zip_eq_true_iff s ib.preds t (mem_allBoolLists_iff.mp ht)).mp ?_
        rw [Term.eval_eq_true_iff]
        intro l hl
        exact heval l (List.mem_append_left _ hl)
      have hdj : s j = d := heval (j, d) (List.mem_append_right _ (List.mem_singleton_self _))
      rw [hmap, hdj]
      intro hin
      exact hcont (List.contains_iff_mem.mpr hin)

/-! ### DNF-to-CNF conversion and Lemma 1 (`lem:DNFtoCNF`, `main.tex:323-326, 365-368`) -/

/-- Exact 2-variable CNF synthesis for a truth table on `(u, j)` given by four Booleans
`(f00, f01, f10, f11)` where `fab` is `true` iff `(u = a, j = b)` is dissatisfied.
Always produces `1` or `2` clauses, each of length `≤ 2`. -/
def cnfTwoVar (u j : ℕ) (f00 f01 f10 f11 : Bool) : CNF ℕ :=
  if f00 then
    if f01 then
      if f10 then
        if f11 then [[(j, true), (j, false)]]
        else [[(u, false), (j, false)]]
      else
        if f11 then [[(u, false), (j, true)]]
        else [[(u, false), (j, true)], [(u, false), (j, false)]]
    else
      if f10 then
        if f11 then [[(u, true), (j, false)]]
        else [[(u, true), (j, false)], [(u, false), (j, false)]]
      else
        if f11 then [[(u, true), (j, false)], [(u, false), (j, true)]]
        else [[(u, false)], [(j, false)]]
  else
    if f01 then
      if f10 then
        if f11 then [[(u, true), (j, true)]]
        else [[(u, true), (j, true)], [(u, false), (j, false)]]
      else
        if f11 then [[(u, true), (j, true)], [(u, false), (j, true)]]
        else [[(u, false)], [(j, true)]]
    else
      if f10 then
        if f11 then [[(u, true), (j, true)], [(u, true), (j, false)]]
        else [[(u, true)], [(j, false)]]
      else
        if f11 then [[(u, true)], [(j, true)]]
        else [[(j, true)], [(j, false)]]

private theorem cnfTwoVar_spec (u j : ℕ) (f00 f01 f10 f11 : Bool) :
    1 ≤ (cnfTwoVar u j f00 f01 f10 f11).length ∧
    (cnfTwoVar u j f00 f01 f10 f11).length ≤ 2 ∧
    (∀ c ∈ cnfTwoVar u j f00 f01 f10 f11, c.length ≤ 2) ∧
    ∀ (σ : ℕ → Bool), u ≠ j →
      (cnfTwoVar u j f00 f01 f10 f11).eval σ =
        match σ u, σ j with
        | false, false => f00
        | false, true => f01
        | true, false => f10
        | true, true => f11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> simp [cnfTwoVar]
  · cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> simp [cnfTwoVar]
  · cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> simp [cnfTwoVar]
  · intro σ _hne
    cases hu : σ u <;> cases hj : σ j <;>
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
      simp [cnfTwoVar, CNF.eval, Clause.eval, Literal.eval, hu, hj]

/-- Recursive nonempty CNF synthesis for `d + 1` predecessors (`d = 0` is 1 predecessor = 2 vars,
and each increment of `d` splits on one predecessor variable via Shannon expansion).
Always produces between `1` and `2 ^ (d + 1)` clauses, each of length at most `d + 2`. -/
def cnfRec : ℕ → IssueBallot → ℕ → List Bool → List ℕ → CNF ℕ
  | 0, ib, j, acc, ps =>
    let u := ps.headD 0
    cnfTwoVar u j
      (!ib.approved.contains (acc ++ [false], false))
      (!ib.approved.contains (acc ++ [false], true))
      (!ib.approved.contains (acc ++ [true], false))
      (!ib.approved.contains (acc ++ [true], true))
  | d + 1, ib, j, acc, ps =>
    let u := ps.headD 0
    let rest := ps.tail
    let cF := cnfRec d ib j (acc ++ [false]) rest
    let cT := cnfRec d ib j (acc ++ [true]) rest
    cF.map ((u, true) :: ·) ++ cT.map ((u, false) :: ·)

private theorem cnfRec_spec (d : ℕ) :
    ∀ (ib : IssueBallot) (j : ℕ) (acc : List Bool) (ps : List ℕ),
      ps.length = d + 1 →
      (∀ u ∈ ps, u ≠ j) →
      1 ≤ (cnfRec d ib j acc ps).length ∧
      (cnfRec d ib j acc ps).length ≤ 2 ^ (d + 1) ∧
      (∀ c ∈ cnfRec d ib j acc ps, c.length ≤ d + 2) ∧
      ∀ σ : ℕ → Bool,
        (cnfRec d ib j acc ps).eval σ = !ib.approved.contains (acc ++ ps.map σ, σ j) := by
  induction d with
  | zero =>
    intro ib j acc ps hlen hne
    cases ps with
    | nil => simp at hlen
    | cons u rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hrest
      have huj : u ≠ j := hne u (List.mem_cons_self ..)
      have hsp := cnfTwoVar_spec u j
        (!ib.approved.contains (acc ++ [false], false))
        (!ib.approved.contains (acc ++ [false], true))
        (!ib.approved.contains (acc ++ [true], false))
        (!ib.approved.contains (acc ++ [true], true))
      refine ⟨hsp.1, ?_, hsp.2.2.1, fun σ => ?_⟩
      · exact hsp.2.1
      · change (cnfTwoVar u j _ _ _ _).eval σ = _
        rw [hsp.2.2.2 σ huj]
        cases hu : σ u <;> cases hj : σ j <;> simp [hu]
  | succ d ih =>
    intro ib j acc ps hlen hne
    cases ps with
    | nil => simp at hlen
    | cons u rest =>
      have hrest : rest.length = d + 1 := by simpa using hlen
      have hne_rest : ∀ v ∈ rest, v ≠ j := fun v hv => hne v (List.mem_cons_of_mem _ hv)
      have hF := ih ib j (acc ++ [false]) rest hrest hne_rest
      have hT := ih ib j (acc ++ [true]) rest hrest hne_rest
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [cnfRec, List.headD_cons, List.tail_cons, List.length_append, List.length_map]
        omega
      · simp only [cnfRec, List.headD_cons, List.tail_cons, List.length_append, List.length_map]
        have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      · intro c hc
        simp only [cnfRec, List.headD_cons, List.tail_cons, List.mem_append, List.mem_map] at hc
        rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
        · have := hF.2.2.1 c' hc'; simp; omega
        · have := hT.2.2.1 c' hc'; simp; omega
      · intro σ
        simp only [cnfRec, List.headD_cons, List.tail_cons, CNF.eval_append]
        have heval_map : ∀ (φ : CNF ℕ) (l : Literal ℕ),
            CNF.eval σ (φ.map (l :: ·)) = (l.eval σ || CNF.eval σ φ) := by
          intro φ l
          induction φ with
          | nil => simp [CNF.eval]
          | cons c φ ihφ =>
            simp only [List.map_cons, CNF.eval_cons, Clause.eval_cons, ihφ]
            cases l.eval σ <;> simp
        rw [heval_map, heval_map, hF.2.2.2 σ, hT.2.2.2 σ]
        cases hu : σ u <;> simp [hu, List.append_assoc]

/-- Exact CNF encoding of a single issue ballot `ib` with `d` predecessors for use in the
`MIN SAT` reduction (`Table 1` and `Lemma 1`, `main.tex:284-326`): if the voter is always
satisfied on `ib`, emits `[]` (`0` clauses); otherwise emits a nonempty CNF of at most `2 ^ d`
clauses (each of length `≤ d + 1` when `d ≥ 1`, and `≤ 2` when `d = 0`). -/
def issueDissatCNFExact (d : ℕ) (ib : IssueBallot) (j : ℕ) : CNF ℕ :=
  if (allBoolLists d).all fun t =>
      ib.approved.contains (t, false) && ib.approved.contains (t, true)
  then []
  else
    match d with
    | 0 =>
      let f0 := !ib.approved.contains ([], false)
      let f1 := !ib.approved.contains ([], true)
      if f0 && f1 then [[(j, true), (j, false)]]
      else if f0 then [[(j, false)]]
      else [[(j, true)]]
    | d' + 1 => cnfRec d' ib j [] ib.preds

/-- Constant-depth dispatcher `issueDissatCNFBounded k ib j` computing `issueDissatCNFExact`
whenever `ib.preds.length ≤ k`. Structuring the dispatch on the constant `k` makes
`ComputableInPolyTime` follow immediately by induction on `k`. -/
def issueDissatCNFBounded : ℕ → IssueBallot → ℕ → CNF ℕ
  | 0, ib, j => issueDissatCNFExact 0 ib j
  | k + 1, ib, j =>
    if ib.preds.length == k + 1 then issueDissatCNFExact (k + 1) ib j
    else issueDissatCNFBounded k ib j

/-- When `ib.preds.length ≤ k`, `issueDissatCNFBounded k ib j` agrees with
`issueDissatCNFExact ib.preds.length ib j`. -/
theorem issueDissatCNFBounded_eq_exact {k : ℕ} {ib : IssueBallot} {j : ℕ}
    (hle : ib.preds.length ≤ k) :
    issueDissatCNFBounded k ib j = issueDissatCNFExact ib.preds.length ib j := by
  induction k with
  | zero =>
    have h0 : ib.preds.length = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0]
    rfl
  | succ k ih =>
    unfold issueDissatCNFBounded
    by_cases heq : ib.preds.length = k + 1
    · simp [heq]
    · have hlt : ib.preds.length ≤ k := by omega
      simp [heq, ih hlt]

private theorem issueDissatCNFExact_clause_bounds {d : ℕ} {ib : IssueBallot} {j : ℕ}
    (hlen : ib.preds.length = d) (hne : ∀ u ∈ ib.preds, u ≠ j) :
    (issueDissatCNFExact d ib j).length ≤ 2 ^ d ∧
    (∀ c ∈ issueDissatCNFExact d ib j, c.length ≤ max 2 (d + 1)) := by
  unfold issueDissatCNFExact
  split_ifs with hall
  · simp
  · cases d with
    | zero =>
      dsimp only
      split_ifs <;> refine ⟨by simp, fun c hc => ?_⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp)
    | succ d' =>
      have hsp := cnfRec_spec d' ib j [] ib.preds hlen hne
      refine ⟨hsp.2.1, fun c hc => ?_⟩
      have := hsp.2.2.1 c hc
      omega

private theorem issueDissatCNFExact_satCount_bounds {d : ℕ} {ib : IssueBallot} {j : ℕ}
    (hlen : ib.preds.length = d) (hne : ∀ u ∈ ib.preds, u ≠ j) (s : ℕ → Bool) :
    (if ib.isDissatisfied s j then 1 else 0) ≤ satCount (issueDissatCNFExact d ib j) s ∧
    satCount (issueDissatCNFExact d ib j) s ≤
      (if ib.isDissatisfied s j then 1 else 0) + (2 ^ d - 1) := by
  have hdis_iff : ib.isDissatisfied s j = !ib.approved.contains (ib.preds.map s, s j) :=
    ib.isDissatisfied_eq_not_contains s j
  by_cases hall :
      ((allBoolLists d).all fun t =>
        ib.approved.contains (t, false) && ib.approved.contains (t, true)) = true
  · have heq : issueDissatCNFExact d ib j = [] := by
      simp only [issueDissatCNFExact, hall, ↓reduceIte]
    rw [heq]
    have hsat : ib.approved.contains (ib.preds.map s, s j) = true := by
      have hall' : (ib.approved.contains (ib.preds.map s, false) &&
          ib.approved.contains (ib.preds.map s, true)) = true :=
        List.all_eq_true.mp hall (ib.preds.map s) (mem_allBoolLists_iff.mpr (by simp [hlen]))
      simp only [Bool.and_eq_true] at hall'
      cases hsj : s j
      · exact hall'.1
      · exact hall'.2
    have hdis : ib.isDissatisfied s j = false := by rw [hdis_iff, hsat]; rfl
    simp [hdis]
  · have hhall_f :
        ((allBoolLists d).all fun t =>
          ib.approved.contains (t, false) && ib.approved.contains (t, true)) = false := by
      cases h : ((allBoolLists d).all fun t =>
          ib.approved.contains (t, false) && ib.approved.contains (t, true))
      · rfl
      · exact absurd h hall
    have hcnf_eq : issueDissatCNFExact d ib j =
        match d with
        | 0 =>
          let f0 := !ib.approved.contains ([], false)
          let f1 := !ib.approved.contains ([], true)
          if f0 && f1 then [[(j, true), (j, false)]]
          else if f0 then [[(j, false)]]
          else [[(j, true)]]
        | d' + 1 => cnfRec d' ib j [] ib.preds := by
      simp only [issueDissatCNFExact, hhall_f, Bool.false_eq_true, ↓reduceIte]
      cases d <;> rfl
    rw [hcnf_eq]
    cases d with
    | zero =>
      have hp_nil : ib.preds = [] := List.eq_nil_of_length_eq_zero hlen
      have hmap : ib.preds.map s = [] := by simp [hp_nil]
      dsimp only
      have hnot_all : ¬(ib.approved.contains ([], false) = true ∧
          ib.approved.contains ([], true) = true) := by
        intro hboth
        apply hall
        refine List.all_eq_true.mpr fun t ht => ?_
        have htnil : t = [] := List.eq_nil_of_length_eq_zero (mem_allBoolLists_iff.mp ht)
        subst htnil
        simp only [hboth.1, hboth.2, Bool.and_self]
      have hdis0 : ib.isDissatisfied s j = !ib.approved.contains ([], s j) := by
        rw [hdis_iff, hmap]
      rw [hdis0]
      cases h0 : ib.approved.contains ([], false) <;>
        cases h1 : ib.approved.contains ([], true)
      · cases hsj : s j
        · simp only [h0, Bool.not_false, Bool.and_self, ↓reduceIte, satCount_cons, satCount_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hsj, Bool.false_beq,
            beq_self_eq_true, Bool.or_false, Bool.or_true, Nat.add_zero, Nat.pow_zero,
            Nat.sub_self, le_refl, and_self]
        · simp only [h1, Bool.not_false, Bool.and_self, ↓reduceIte, satCount_cons, satCount_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hsj, beq_self_eq_true,
            Bool.true_or, Nat.add_zero, Nat.pow_zero, Nat.sub_self, le_refl, and_self]
      · cases hsj : s j
        · simp only [h0, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, satCount_cons, satCount_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval, hsj, beq_self_eq_true, Bool.or_false, Nat.add_zero, Nat.pow_zero,
            Nat.sub_self, le_refl, and_self]
        · simp only [h1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, satCount_cons, satCount_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval, hsj, Bool.true_beq, Bool.or_false, Nat.add_zero, Nat.pow_zero,
            Nat.sub_self, le_refl, and_self]
      · cases hsj : s j
        · simp only [h0, Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, satCount_cons, satCount_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval, hsj, Bool.false_beq, Bool.or_false, Nat.add_zero, Nat.pow_zero,
            Nat.sub_self, le_refl, and_self]
        · simp only [h1, Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, satCount_cons, satCount_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval, hsj, beq_self_eq_true, Bool.or_false, Nat.add_zero, Nat.pow_zero,
            Nat.sub_self, le_refl, and_self]
      · exact absurd ⟨h0, h1⟩ hnot_all
    | succ d' =>
      dsimp only
      have hsp := cnfRec_spec d' ib j [] ib.preds hlen hne
      have heval : (cnfRec d' ib j [] ib.preds).eval s = ib.isDissatisfied s j := by
        simpa [hdis_iff] using hsp.2.2.2 s
      have hlen_le : (cnfRec d' ib j [] ib.preds).length ≤ 2 ^ (d' + 1) := hsp.2.1
      have hlen_pos : 1 ≤ (cnfRec d' ib j [] ib.preds).length := hsp.1
      cases hdis : ib.isDissatisfied s j with
      | true =>
        rw [hdis] at heval
        have hall_sat : satCount (cnfRec d' ib j [] ib.preds) s =
            (cnfRec d' ib j [] ib.preds).length :=
          satCount_eq_length_iff.mpr fun c hc => (CNF.eval_eq_true_iff s _).mp heval c hc
        have hpow_pos : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_two_pow
        simp only [↓reduceIte, hall_sat]
        omega
      | false =>
        rw [hdis] at heval
        have hex_false : ∃ c ∈ cnfRec d' ib j [] ib.preds, c.eval s = false := by
          by_contra hall_true
          push Not at hall_true
          have htrue : (cnfRec d' ib j [] ib.preds).eval s = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            cases hce : c.eval s
            · exact absurd hce (hall_true c hc)
            · rfl
          rw [htrue] at heval
          cases heval
        have hlt : satCount (cnfRec d' ib j [] ib.preds) s <
            (cnfRec d' ib j [] ib.preds).length :=
          satCount_lt_length_iff.mpr hex_false
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega

/-- **Lemma 1 (`lem:DNFtoCNF`, `main.tex:323-326`)**: whenever issue `j` has at most `1`
direct predecessor (`ib.preds.length ≤ 1` and `j ∉ ib.preds`), the dissatisfaction formula
`C_{ij}` can be written as a logically equivalent CNF with at most `2` clauses, each containing
at most `2` literals. -/
theorem lemma1_dnf_to_cnf {ib : IssueBallot} {j : ℕ}
    (hdeg : ib.preds.length ≤ 1) (hne : ∀ u ∈ ib.preds, u ≠ j) :
    ∃ φ : CNF ℕ, φ.length ≤ 2 ∧ (∀ c ∈ φ, c.length ≤ 2) ∧
      ∀ s : ℕ → Bool, φ.eval s = (issueDissatDNF ib j).eval s := by
  have heq_dnf : ∀ s, (issueDissatDNF ib j).eval s = ib.isDissatisfied s j := by
    intro s
    cases h : ib.isDissatisfied s j
    · cases h' : (issueDissatDNF ib j).eval s
      · rfl
      · exact absurd ((claim1_dissat_iff_dnf_eval ib j s).mpr h') (by rw [h]; decide)
    · exact (claim1_dissat_iff_dnf_eval ib j s).mp h
  cases hp : ib.preds with
  | nil =>
    cases h0 : ib.approved.contains ([], false) <;>
      cases h1 : ib.approved.contains ([], true)
    · refine ⟨[[(j, true), (j, false)]], by simp, ?_, fun s => ?_⟩
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp
      · rw [heq_dnf, ib.isDissatisfied_eq_not_contains, hp]
        cases hs : s j
        · simp only [List.map_nil, h0, Bool.not_false, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, Bool.false_beq, beq_self_eq_true,
            Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_true]
        · simp only [List.map_nil, h1, Bool.not_false, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, beq_self_eq_true, Bool.true_or,
            Bool.and_true]
    · refine ⟨[[(j, false)]], by simp, ?_, fun s => ?_⟩
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp
      · rw [heq_dnf, ib.isDissatisfied_eq_not_contains, hp]
        cases hs : s j
        · simp only [List.map_nil, h0, Bool.not_false, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, beq_self_eq_true,
            Bool.or_false, Bool.and_true]
        · simp only [List.map_nil, h1, Bool.not_true, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, Bool.true_beq,
            Bool.or_false, Bool.and_true]
    · refine ⟨[[(j, true)]], by simp, ?_, fun s => ?_⟩
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp
      · rw [heq_dnf, ib.isDissatisfied_eq_not_contains, hp]
        cases hs : s j
        · simp only [List.map_nil, h0, Bool.not_true, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, Bool.false_beq,
            Bool.or_false, Bool.and_true]
        · simp only [List.map_nil, h1, Bool.not_false, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, beq_self_eq_true,
            Bool.or_false, Bool.and_true]
    · refine ⟨[[(j, true)], [(j, false)]], by simp, ?_, fun s => ?_⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      · rw [heq_dnf, ib.isDissatisfied_eq_not_contains, hp]
        cases hs : s j
        · simp only [List.map_nil, h0, Bool.not_true, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, Bool.false_beq,
            Bool.or_false, Bool.false_and]
        · simp only [List.map_nil, h1, Bool.not_true, CNF.eval_cons, CNF.eval_nil,
            Clause.eval_cons, Clause.eval_nil, Literal.eval, hs, beq_self_eq_true, Bool.true_beq,
            Bool.or_false, Bool.true_and, Bool.and_true]
  | cons u rest =>
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hp] at hdeg; simpa using hdeg)
    subst hrest
    have hsp := cnfRec_spec 0 ib j [] [u] rfl (by simpa [hp] using hne)
    refine ⟨cnfRec 0 ib j [] [u], by simpa using hsp.2.1, hsp.2.2.1, fun s => ?_⟩
    rw [heq_dnf, ib.isDissatisfied_eq_not_contains, hsp.2.2.2 s, hp]
    simp

/-- **Generalized Lemma 1 (`main.tex:365-368`)**: for any `k ≥ 1`, whenever `ib.preds.length ≤ k`
and `j ∉ ib.preds`, the dissatisfaction formula `C_{ij}` can be written as a logically
equivalent CNF with at most `2 ^ k` clauses, each containing at most `k + 1` literals. -/
theorem lemma1_dnf_to_cnf_bounded {k : ℕ} (hk : 1 ≤ k) {ib : IssueBallot} {j : ℕ}
    (hdeg : ib.preds.length ≤ k) (hne : ∀ u ∈ ib.preds, u ≠ j) :
    ∃ φ : CNF ℕ, φ.length ≤ 2 ^ k ∧ (∀ c ∈ φ, c.length ≤ k + 1) ∧
      ∀ s : ℕ → Bool, φ.eval s = (issueDissatDNF ib j).eval s := by
  by_cases h1 : ib.preds.length ≤ 1
  · obtain ⟨φ, hlen, hcl, heval⟩ := lemma1_dnf_to_cnf h1 hne
    have hpow : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact ⟨φ, hlen.trans hpow, fun c hc => (hcl c hc).trans (by omega), heval⟩
  · have hpos : 1 ≤ ib.preds.length := by omega
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hpos
    have hsp := cnfRec_spec d' ib j [] ib.preds hd' hne
    have hle_k : d' + 1 ≤ k := hd' ▸ hdeg
    have hpow : 2 ^ (d' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hle_k
    refine ⟨cnfRec d' ib j [] ib.preds, hsp.2.1.trans hpow,
      fun c hc => (hsp.2.2.1 c hc).trans (by omega), fun s => ?_⟩
    rw [hsp.2.2.2 s]
    have heq_dnf : (issueDissatDNF ib j).eval s = ib.isDissatisfied s j := by
      cases h : ib.isDissatisfied s j
      · cases h' : (issueDissatDNF ib j).eval s
        · rfl
        · exact absurd ((claim1_dissat_iff_dnf_eval ib j s).mpr h') (by rw [h]; decide)
      · exact (claim1_dissat_iff_dnf_eval ib j s).mp h
    rw [heq_dnf, ib.isDissatisfied_eq_not_contains]
    simp

/-! ### Equation (1), Algorithm 1, and Lemma 2 (`main.tex:330-357`) -/

/-- The `MIN SAT` CNF instance `P'` (`Equation (1)`, `main.tex:330-333`) obtained by
concatenating all clauses of `C_{ij}` across all voters `i` and issues `j` for in-degree bound
`k`. -/
def profileToCNF (k : ℕ) (P : Profile) : CNF ℕ :=
  P.ballots.flatMap fun b =>
    b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2

private theorem satCount_flatMap {α : Type*} (l : List α) (f : α → CNF ℕ) (s : ℕ → Bool) :
    satCount (l.flatMap f) s = (l.map fun a => satCount (f a) s).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Every clause of `profileToCNF k P` has at most `max 2 (k + 1)` literals (in particular, at
most `2` literals when `k = 1`, `3` literals when `k = 2`, and `k + 1` literals for `k ≥ 1`). -/
theorem profileToCNF_clause_length_le {k : ℕ} {P : Profile}
    (hP : P.WellFormed) (hdeg : P.InDegreeLe k) :
    ∀ c ∈ profileToCNF k P, c.length ≤ max 2 (k + 1) := by
  intro c hc
  unfold profileToCNF at hc
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨b, hb, hc⟩
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨⟨ib, j⟩, hmem, hc⟩
  have hzip := List.mem_zipIdx hmem
  simp only [Nat.zero_le, Nat.sub_zero, Nat.zero_add, true_and] at hzip
  rcases hzip with ⟨hj_lt, hib_eq⟩
  have hc' : c ∈ issueDissatCNFBounded k b[j] j := by simpa [hib_eq] using hc
  have hdeg_ib : b[j].preds.length ≤ k := hdeg.preds_length_le hb (List.getElem_mem hj_lt)
  have hne_ib : ∀ u ∈ b[j].preds, u ≠ j := fun u hu => hP.preds_ne hb hj_lt hu
  rw [issueDissatCNFBounded_eq_exact hdeg_ib] at hc'
  have hbd := (issueDissatCNFExact_clause_bounds rfl hne_ib).2 c hc'
  omega

/-- Lower bound (`main.tex:360`): for every outcome `s`, the total CMS dissatisfaction of `s`
is at most the number of satisfied clauses in `profileToCNF k P`. -/
theorem totalDissat_le_satCount_profileToCNF {k : ℕ} {P : Profile}
    (hP : P.WellFormed) (hdeg : P.InDegreeLe k) (s : ℕ → Bool) :
    P.totalDissat s ≤ satCount (profileToCNF k P) s := by
  have hvoter : ∀ b ∈ P.ballots,
      voterDissat b s ≤
        satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s := by
    intro b hb
    rw [voterDissat_eq_sum]
    have hsat_flat :
        satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s =
          ∑ j : Fin b.length, satCount (issueDissatCNFBounded k b[j] j.val) s := by
      rw [satCount_flatMap, ← Fin.sum_univ_fun_getElem b.zipIdx
        (fun p => satCount (issueDissatCNFBounded k p.1 p.2) s)]
      have hlen_zip : b.zipIdx.length = b.length := List.length_zipIdx
      refine Finset.sum_equiv (finCongr hlen_zip) (by simp) fun j _ => ?_
      simp only [finCongr_apply, Fin.val_cast, List.getElem_zipIdx, Nat.zero_add, Fin.getElem_fin]
    rw [hsat_flat]
    refine Finset.sum_le_sum fun j _ => ?_
    have hdeg_j : b[j].preds.length ≤ k := hdeg.preds_length_le hb (List.getElem_mem j.isLt)
    have hne_j : ∀ u ∈ b[j].preds, u ≠ j.val := fun u hu => hP.preds_ne hb j.isLt hu
    rw [issueDissatCNFBounded_eq_exact hdeg_j]
    exact (issueDissatCNFExact_satCount_bounds rfl hne_j s).1
  rw [Profile.totalDissat_eq_listSum]
  unfold profileToCNF
  rw [satCount_flatMap]
  suffices ∀ bs : List (List IssueBallot),
      (∀ b ∈ bs, voterDissat b s ≤
        satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s) →
      (bs.map fun b => voterDissat b s).sum ≤
        (bs.map fun b =>
          satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s).sum from
    this P.ballots hvoter
  intro bs
  induction bs with
  | nil => intro _; simp
  | cons b bs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h b (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Upper bound (`main.tex:355-368`): for every outcome `s`, the number of satisfied clauses in
`profileToCNF k P` is at most `P.totalDissat s + n * m * (2 ^ k - 1)`. -/
theorem satCount_profileToCNF_le {k : ℕ} {P : Profile}
    (hP : P.WellFormed) (hdeg : P.InDegreeLe k) (s : ℕ → Bool) :
    satCount (profileToCNF k P) s ≤ P.totalDissat s + P.numVoters * P.numIssues * (2 ^ k - 1) := by
  have hvoter : ∀ b ∈ P.ballots,
      satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s ≤
        voterDissat b s + P.numIssues * (2 ^ k - 1) := by
    intro b hb
    rw [voterDissat_eq_sum]
    have hlen_b : b.length = P.numIssues := hP.ballot_length hb
    have hsat_flat :
        satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s =
          ∑ j : Fin b.length, satCount (issueDissatCNFBounded k b[j] j.val) s := by
      rw [satCount_flatMap, ← Fin.sum_univ_fun_getElem b.zipIdx
        (fun p => satCount (issueDissatCNFBounded k p.1 p.2) s)]
      have hlen_zip : b.zipIdx.length = b.length := List.length_zipIdx
      refine Finset.sum_equiv (finCongr hlen_zip) (by simp) fun j _ => ?_
      simp only [finCongr_apply, Fin.val_cast, List.getElem_zipIdx, Nat.zero_add, Fin.getElem_fin]
    rw [hsat_flat]
    calc
      ∑ j : Fin b.length, satCount (issueDissatCNFBounded k b[j] j.val) s
        ≤ ∑ j : Fin b.length,
            ((if b[j].isDissatisfied s j.val then 1 else 0) + (2 ^ k - 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdeg_j : b[j].preds.length ≤ k := hdeg.preds_length_le hb (List.getElem_mem j.isLt)
          have hne_j : ∀ u ∈ b[j].preds, u ≠ j.val := fun u hu => hP.preds_ne hb j.isLt hu
          rw [issueDissatCNFBounded_eq_exact hdeg_j]
          have hbd := (issueDissatCNFExact_satCount_bounds rfl hne_j s).2
          have hpow : 2 ^ b[j].preds.length ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hdeg_j
          omega
      _ = (∑ j : Fin b.length, if b[j].isDissatisfied s j.val then 1 else 0) +
            b.length * (2 ^ k - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = (∑ j : Fin b.length, if b[j].isDissatisfied s j.val then 1 else 0) +
            P.numIssues * (2 ^ k - 1) := congrArg (_ + · * (2 ^ k - 1)) hlen_b
  rw [Profile.totalDissat_eq_listSum]
  unfold profileToCNF
  rw [satCount_flatMap]
  suffices ∀ bs : List (List IssueBallot),
      (∀ b ∈ bs,
        satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s ≤
          voterDissat b s + P.numIssues * (2 ^ k - 1)) →
      (bs.map fun b =>
        satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s).sum ≤
        (bs.map fun b => voterDissat b s).sum + bs.length * P.numIssues * (2 ^ k - 1) from
    this P.ballots hvoter
  intro bs
  induction bs with
  | nil => intro _; simp
  | cons b bs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h b (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    calc
      satCount (b.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s +
          (bs.map fun x =>
            satCount (x.zipIdx.flatMap fun p => issueDissatCNFBounded k p.1 p.2) s).sum
        ≤ (voterDissat b s + P.numIssues * (2 ^ k - 1)) +
            ((bs.map fun x => voterDissat x s).sum +
              bs.length * P.numIssues * (2 ^ k - 1)) := Nat.add_le_add h1 h2
      _ = voterDissat b s + (bs.map fun x => voterDissat x s).sum +
            (bs.length + 1) * P.numIssues * (2 ^ k - 1) := by ring

/-- **Generalized Lemma 2 (`lem:opt`, `main.tex:355-357, 365-368`)**: when every voter has
in-degree at most `k` and `OPT(P) ≥ n * m * (2 ^ k - 1) / ρ` for some `ρ > 0`, the optimal
`MIN SAT` cost satisfies `OPT(P') ≤ (1 + ρ) * OPT(P)`. -/
theorem opt_profileToCNF_le {k : ℕ} {P : Profile} {ρ : ℝ}
    (hP : P.WellFormed) (hdeg : P.InDegreeLe k) (hρ : 0 < ρ)
    (hopt : ((P.numVoters * P.numIssues * (2 ^ k - 1) : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (minSatOpt (profileToCNF k P) : ℝ) ≤ (1 + ρ) * (P.optCost : ℝ) := by
  obtain ⟨s, hs⟩ := P.exists_optimal
  have h1 : minSatOpt (profileToCNF k P) ≤ satCount (profileToCNF k P) s :=
    minSatOpt_le _ s
  have h2 : satCount (profileToCNF k P) s ≤
      P.optCost + P.numVoters * P.numIssues * (2 ^ k - 1) := by
    rw [← hs]
    exact satCount_profileToCNF_le hP hdeg s
  have h12 : (minSatOpt (profileToCNF k P) : ℝ) ≤
      (P.optCost : ℝ) + ((P.numVoters * P.numIssues * (2 ^ k - 1) : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h2
  have hmul : ((P.numVoters * P.numIssues * (2 ^ k - 1) : ℕ) : ℝ) ≤ ρ * (P.optCost : ℝ) := by
    exact (div_le_iff₀ hρ).mp hopt |>.trans (by rw [mul_comm])
  linarith

/-- **Lemma 2 (`lem:opt`, `main.tex:355-357`)**: for in-degree at most `1`, when
`OPT(P) ≥ n * m / ρ` (`ρ > 0`), `OPT(P') ≤ (1 + ρ) * OPT(P)`. -/
theorem lemma2_opt_le {P : Profile} {ρ : ℝ}
    (hP : P.WellFormed) (hdeg : P.InDegreeLe 1) (hρ : 0 < ρ)
    (hopt : ((P.numVoters * P.numIssues : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (minSatOpt (profileToCNF 1 P) : ℝ) ≤ (1 + ρ) * (P.optCost : ℝ) := by
  refine opt_profileToCNF_le (k := 1) hP hdeg hρ ?_
  simpa using hopt

/-! ### Algorithm 1, Theorem 1 (`thm:approx-msat`), and Theorem 2 (`thm:cmboundeddegree`) -/

/-- **Algorithm 1 (`alg:approx-msat`, `main.tex:341-348`)**: construct `P' = profileToCNF k P`,
run a `MIN SAT` solver `alg` on `P'`, and return the resulting Boolean outcome for issues
`0, ..., m - 1`. -/
def cmsApproxFromMinSat (k : ℕ) (alg : CNF ℕ → List ℕ) (P : Profile) : List Bool :=
  let vs := alg (profileToCNF k P)
  (List.range P.numIssues).map fun j => vs.contains j

/-- Output length of `cmsApproxFromMinSat` equals `P.numIssues`. -/
theorem length_cmsApproxFromMinSat (k : ℕ) (alg : CNF ℕ → List ℕ) (P : Profile) :
    (cmsApproxFromMinSat k alg P).length = P.numIssues := by
  simp [cmsApproxFromMinSat]

private theorem totalDissatList_cmsApproxFromMinSat {k : ℕ} {P : Profile}
    (hP : P.WellFormed) (alg : CNF ℕ → List ℕ) :
    P.totalDissatList (cmsApproxFromMinSat k alg P) =
      P.totalDissat (evalTrueVars (alg (profileToCNF k P))) := by
  rw [Profile.totalDissatList_eq]
  unfold cmsApproxFromMinSat
  refine P.totalDissat_congr hP fun j hj => ?_
  rw [List.getD_eq_getElem _ _ (by simp [hj]), evalTrueVars_eq_contains]
  simp

/-- General black-box approximation reduction for in-degree bound `k`: any `α`-approximation
algorithm for `MIN (max 2 (k + 1))-SAT` yields an `α(1 + ρ)`-approximation for CMS on profiles
with `Δ_i ≤ k` and `OPT(P) ≥ n * m * (2 ^ k - 1) / ρ`. -/
theorem cms_approx_of_minKSat_approx {k : ℕ} {α ρ : ℝ}
    (hα : 0 ≤ α) (hρ : 0 < ρ)
    {alg : CNF ℕ → List ℕ} (halg : IsMinKSatApprox (max 2 (k + 1)) α alg)
    {P : Profile} (hP : P.WellFormed) (hdeg : P.InDegreeLe k)
    (hopt : ((P.numVoters * P.numIssues * (2 ^ k - 1) : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (P.totalDissatList (cmsApproxFromMinSat k alg P) : ℝ) ≤
      α * (1 + ρ) * (P.optCost : ℝ) := by
  rw [totalDissatList_cmsApproxFromMinSat hP alg]
  have hstep1 : (P.totalDissat (evalTrueVars (alg (profileToCNF k P))) : ℝ) ≤
      (satCount (profileToCNF k P) (evalTrueVars (alg (profileToCNF k P))) : ℝ) := by
    exact_mod_cast totalDissat_le_satCount_profileToCNF hP hdeg _
  have hstep2 : (satCount (profileToCNF k P) (evalTrueVars (alg (profileToCNF k P))) : ℝ) ≤
      α * (minSatOpt (profileToCNF k P) : ℝ) :=
    halg.bound (profileToCNF_clause_length_le hP hdeg)
  have hstep3 : α * (minSatOpt (profileToCNF k P) : ℝ) ≤
      α * ((1 + ρ) * (P.optCost : ℝ)) :=
    mul_le_mul_of_nonneg_left (opt_profileToCNF_le hP hdeg hρ hopt) hα
  linarith

/-- **Theorem 1 (`thm:approx-msat`, `main.tex:269-272`)**: for the family `F` of profiles with
`Δ_i ≤ 1` for every voter and `OPT(P) ≥ n * m / ρ` (`ρ > 0`), any `α`-approximation algorithm
for `MIN 2-SAT` (`α ≥ 0`) yields an `α(1 + ρ)`-approximation algorithm for `F` via Algorithm 1.
(In particular, supplying any polynomial-time `1.1037`-approximation for `MIN 2-SAT` such as
Avidor–Zwick 2005 immediately yields a `1.1037(1 + ρ)`-approximation.) -/
theorem theorem1_approx_msat {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    {alg : CNF ℕ → List ℕ} (halg : IsMinKSatApprox 2 α alg)
    {P : Profile} (hP : P.WellFormed) (hdeg : P.InDegreeLe 1)
    (hopt : ((P.numVoters * P.numIssues : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (P.totalDissatList (cmsApproxFromMinSat 1 alg P) : ℝ) ≤
      α * (1 + ρ) * (P.optCost : ℝ) := by
  refine cms_approx_of_minKSat_approx (k := 1) hα hρ ?_ hP hdeg ?_
  · simpa using halg
  · simpa using hopt

/-- **Randomized Theorem 1 (`thm:approx-msat`, expected-cost version)**: any randomized
`α`-approximation algorithm `alg : CNF ℕ → PMF (List ℕ)` for `MIN 2-SAT` (such as Avidor–Zwick
2005) yields a randomized `α(1 + ρ)`-approximation for `F` in expectation. -/
theorem theorem1_approx_msat_randomized {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    {alg : CNF ℕ → PMF (List ℕ)} (halg : IsRandMinKSatApprox 2 α alg)
    {P : Profile} (hP : P.WellFormed) (hdeg : P.InDegreeLe 1)
    (hopt : ((P.numVoters * P.numIssues : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (∑' vs : List ℕ,
        (alg (profileToCNF 1 P) vs).toReal * (P.totalDissat (evalTrueVars vs) : ℝ)) ≤
      α * (1 + ρ) * (P.optCost : ℝ) := by
  let φ := profileToCNF 1 P
  have hle_pt : ∀ vs : List ℕ,
      (alg φ vs).toReal * (P.totalDissat (evalTrueVars vs) : ℝ) ≤
        (alg φ vs).toReal * (satCount φ (evalTrueVars vs) : ℝ) := by
    intro vs
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact_mod_cast totalDissat_le_satCount_profileToCNF hP hdeg (evalTrueVars vs)
  have hsum_pmf : Summable (fun vs : List ℕ => (alg φ vs).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_rhs : Summable (fun vs : List ℕ =>
      (alg φ vs).toReal * (satCount φ (evalTrueVars vs) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun vs => by positivity)
      (fun vs => mul_le_mul_of_nonneg_left
        (show (satCount φ (evalTrueVars vs) : ℝ) ≤ (φ.length : ℝ) by
          exact_mod_cast satCount_le_length φ _) ENNReal.toReal_nonneg)
      (hsum_pmf.mul_right (φ.length : ℝ))
  have hsum_lhs : Summable (fun vs : List ℕ =>
      (alg φ vs).toReal * (P.totalDissat (evalTrueVars vs) : ℝ)) :=
    Summable.of_nonneg_of_le (fun vs => by positivity) hle_pt hsum_rhs
  have h1 := hsum_lhs.tsum_le_tsum hle_pt hsum_rhs
  have h2 : (∑' vs : List ℕ, (alg φ vs).toReal * (satCount φ (evalTrueVars vs) : ℝ)) ≤
      α * (minSatOpt φ : ℝ) :=
    halg.bound (by simpa using profileToCNF_clause_length_le hP hdeg)
  have h3 : α * (minSatOpt φ : ℝ) ≤ α * ((1 + ρ) * (P.optCost : ℝ)) :=
    mul_le_mul_of_nonneg_left (lemma2_opt_le hP hdeg hρ hopt) hα
  linarith

/-- **In-degree `≤ 2` remark (`main.tex:365`)**: when `Δ_i ≤ 2` and `OPT(P) ≥ 3 n m / ρ`,
any `α`-approximation for `MIN 3-SAT` yields an `α(1 + ρ)`-approximation for CMS. -/
theorem approx_inDegree_le_two {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ)
    {alg : CNF ℕ → List ℕ} (halg : IsMinKSatApprox 3 α alg)
    {P : Profile} (hP : P.WellFormed) (hdeg : P.InDegreeLe 2)
    (hopt : ((3 * (P.numVoters * P.numIssues) : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (P.totalDissatList (cmsApproxFromMinSat 2 alg P) : ℝ) ≤
      α * (1 + ρ) * (P.optCost : ℝ) := by
  refine cms_approx_of_minKSat_approx (k := 2) hα hρ ?_ hP hdeg ?_
  · simpa using halg
  · convert hopt using 2
    push_cast
    ring

/-- The unconditional deterministic `2(1 + ρ)`-approximation algorithm for `CMS` with constant
in-degree bound `k`, instantiating Algorithm 1 with Marathe–Ravi's `minSatTwoApprox`
(`main.tex:368-377`). -/
def cmsBoundedDegreeApprox (k : ℕ) (P : Profile) : List Bool :=
  cmsApproxFromMinSat k minSatTwoApprox P

/-- Output length of `cmsBoundedDegreeApprox k P` equals `P.numIssues`. -/
theorem length_cmsBoundedDegreeApprox (k : ℕ) (P : Profile) :
    (cmsBoundedDegreeApprox k P).length = P.numIssues :=
  length_cmsApproxFromMinSat k minSatTwoApprox P

/-- **Theorem 2 (`thm:cmboundeddegree`, approximation ratio, `main.tex:374-377`)**: for every
constant `k : ℕ` and every well-formed profile `P` with `Δ_i ≤ k` and
`OPT(P) ≥ n * m * (2 ^ k - 1) / ρ` (`ρ > 0`), `cmsBoundedDegreeApprox k P` achieves a
`2(1 + ρ)`-approximation unconditionally under standard Lean axioms. -/
theorem theorem2_cmboundeddegree_ratio {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Profile} (hP : P.WellFormed) (hdeg : P.InDegreeLe k)
    (hopt : ((P.numVoters * P.numIssues * (2 ^ k - 1) : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (P.totalDissatList (cmsBoundedDegreeApprox k P) : ℝ) ≤
      2 * (1 + ρ) * (P.optCost : ℝ) :=
  cms_approx_of_minKSat_approx (k := k) (by norm_num) hρ
    (isMinSatApprox_minSatTwoApprox.toMinKSat _) hP hdeg hopt

/-- Unconditional `2(1 + ρ)`-approximation on the in-degree-1 family `F` of Theorem 1
(`main.tex:269-272`) via Marathe–Ravi's `MIN SAT` 2-approximation. -/
theorem theorem1_approx_msat_unconditional_two {ρ : ℝ} (hρ : 0 < ρ)
    {P : Profile} (hP : P.WellFormed) (hdeg : P.InDegreeLe 1)
    (hopt : ((P.numVoters * P.numIssues : ℕ) : ℝ) / ρ ≤ (P.optCost : ℝ)) :
    (P.totalDissatList (cmsBoundedDegreeApprox 1 P) : ℝ) ≤
      2 * (1 + ρ) * (P.optCost : ℝ) :=
  theorem1_approx_msat (by norm_num) hρ (isMinSatApprox_minSatTwoApprox.toMinKSat 2)
    hP hdeg hopt

/-! ### Polynomial-time computability of Algorithm 1, Theorem 1, and Theorem 2 -/

private theorem computableInPolyTime_cnfTwoVar :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (Bool × Bool)) × (Bool × Bool) =>
        cnfTwoVar p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNat encNat) (encPair encBool encBool))
        (encPair encBool encBool))
      (encList (encClause encNat)) := by
  unfold cnfTwoVar
  fun_prop

private theorem computableInPolyTime_cnfRec (d : ℕ) :
    ComputableInPolyTime
      (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ =>
        cnfRec d p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIssueBallot encUnary) (encList encBool)) (encList encUnary))
      (encList (encClause encNat)) := by
  let encS := encPair (encPair (encPair encIssueBallot encUnary) (encList encBool))
    (encList encUnary)
  have hbin : ComputableInPolyTime (id : ℕ → ℕ) encUnary encNat := unary_to_binary
  have hIB : ComputableInPolyTime
      (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.1.1.1) encS encIssueBallot := by
    fun_prop
  have hJ : ComputableInPolyTime
      (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.1.1.2) encS encUnary := by
    fun_prop
  have hAcc : ComputableInPolyTime
      (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.1.2) encS (encList encBool) := by
    fun_prop
  have hPs : ComputableInPolyTime
      (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.2) encS (encList encUnary) := by
    fun_prop
  induction d with
  | zero =>
    have h2 := computableInPolyTime_cnfTwoVar
    have hU : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.2.headD 0) encS encUnary := by
      fun_prop
    have hUbin : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.2.headD 0) encS encNat :=
      hbin.comp hU
    have hJbin : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.1.1.2) encS encNat :=
      hbin.comp hJ
    have hApp : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.1.1.1.approved)
        encS (encList (encPair (encList encBool) encBool)) := by
      fun_prop
    have hval (a b : Bool) : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ =>
          !p.1.1.1.approved.contains (p.1.2 ++ [a], b)) encS encBool := by
      fun_prop
    unfold cnfRec
    exact h2.comp (((hUbin.prod hJbin).prod ((hval false false).prod (hval false true))).prod
      ((hval true false).prod (hval true true)))
  | succ d ih =>
    have hU : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.2.headD 0) encS encUnary := by
      fun_prop
    have hUbin : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.2.headD 0) encS encNat :=
      hbin.comp hU
    have hTail : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.2.tail) encS (encList encUnary) := by
      fun_prop
    have hAccB (a : Bool) : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ => p.1.2 ++ [a])
        encS (encList encBool) := by
      fun_prop
    have hF : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ =>
          cnfRec d p.1.1.1 p.1.1.2 (p.1.2 ++ [false]) p.2.tail)
        encS (encList (encClause encNat)) :=
      ih.comp (((hIB.prod hJ).prod (hAccB false)).prod hTail)
    have hT : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ =>
          cnfRec d p.1.1.1 p.1.1.2 (p.1.2 ++ [true]) p.2.tail)
        encS (encList (encClause encNat)) :=
      ih.comp (((hIB.prod hJ).prod (hAccB true)).prod hTail)
    have hPre (b : Bool) : ComputableInPolyTime
        (fun q : ℕ × Clause ℕ => (q.1, b) :: q.2)
        (encPair encNat (encClause encNat)) (encClause encNat) := by
      fun_prop
    unfold cnfRec
    have hmapF : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ =>
          (cnfRec d p.1.1.1 p.1.1.2 (p.1.2 ++ [false]) p.2.tail).map ((p.2.headD 0, true) :: ·))
        encS (encList (encClause encNat)) :=
      mapWith (hPre true) hUbin hF
    have hmapT : ComputableInPolyTime
        (fun p : ((IssueBallot × ℕ) × List Bool) × List ℕ =>
          (cnfRec d p.1.1.1 p.1.1.2 (p.1.2 ++ [true]) p.2.tail).map ((p.2.headD 0, false) :: ·))
        encS (encList (encClause encNat)) :=
      mapWith (hPre false) hUbin hT
    exact (listAppend (encClause encNat)).comp (hmapF.prod hmapT)

private theorem computableInPolyTime_issueDissatCNFExact (d : ℕ) :
    ComputableInPolyTime
      (fun p : IssueBallot × ℕ => issueDissatCNFExact d p.1 p.2)
      (encPair encIssueBallot encUnary) (encList (encClause encNat)) := by
  have hall : ComputableInPolyTime
      (fun p : IssueBallot × ℕ =>
        (allBoolLists d).all fun t =>
          p.1.approved.contains (t, false) && p.1.approved.contains (t, true))
      (encPair encIssueBallot encUnary) encBool := by
    refine allConst (allBoolLists d) fun t _ => ?_
    fun_prop
  unfold issueDissatCNFExact
  cases d with
  | zero =>
    have hbin : ComputableInPolyTime (id : ℕ → ℕ) encUnary encNat := unary_to_binary
    have hJbin : ComputableInPolyTime (fun p : IssueBallot × ℕ => p.2)
        (encPair encIssueBallot encUnary) encNat :=
      hbin.comp (snd encIssueBallot encUnary)
    have hf0 : ComputableInPolyTime
        (fun p : IssueBallot × ℕ => !p.1.approved.contains ([], false))
        (encPair encIssueBallot encUnary) encBool := by
      fun_prop
    have hf1 : ComputableInPolyTime
        (fun p : IssueBallot × ℕ => !p.1.approved.contains ([], true))
        (encPair encIssueBallot encUnary) encBool := by
      fun_prop
    have hcBoth : ComputableInPolyTime
        (fun p : IssueBallot × ℕ => [[(p.2, true), (p.2, false)]])
        (encPair encIssueBallot encUnary) (encList (encClause encNat)) :=
      (show ComputableInPolyTime (fun x : ℕ => [[(x, true), (x, false)]])
        encNat (encList (encClause encNat)) by fun_prop).comp hJbin
    have hcF : ComputableInPolyTime
        (fun p : IssueBallot × ℕ => [[(p.2, false)]])
        (encPair encIssueBallot encUnary) (encList (encClause encNat)) :=
      (show ComputableInPolyTime (fun x : ℕ => [[(x, false)]])
        encNat (encList (encClause encNat)) by fun_prop).comp hJbin
    have hcT : ComputableInPolyTime
        (fun p : IssueBallot × ℕ => [[(p.2, true)]])
        (encPair encIssueBallot encUnary) (encList (encClause encNat)) :=
      (show ComputableInPolyTime (fun x : ℕ => [[(x, true)]])
        encNat (encList (encClause encNat)) by fun_prop).comp hJbin
    have hf01 : ComputableInPolyTime
        (fun p : IssueBallot × ℕ =>
          !p.1.approved.contains ([], false) && !p.1.approved.contains ([], true))
        (encPair encIssueBallot encUnary) encBool := by
      fun_prop
    dsimp only
    exact hall.ite (const []) (hf01.ite hcBoth (hf0.ite hcF hcT))
  | succ d' =>
    have hrec : ComputableInPolyTime
        (fun p : IssueBallot × ℕ => cnfRec d' p.1 p.2 [] p.1.preds)
        (encPair encIssueBallot encUnary) (encList (encClause encNat)) :=
      (computableInPolyTime_cnfRec d').comp
        ((id'.prod (const [])).prod
          (computableInPolyTime_issueBallot_preds.comp (fst encIssueBallot encUnary)))
    dsimp only
    exact hall.ite (const []) hrec

private theorem computableInPolyTime_issueDissatCNFBounded (k : ℕ) :
    ComputableInPolyTime
      (fun p : IssueBallot × ℕ => issueDissatCNFBounded k p.1 p.2)
      (encPair encIssueBallot encUnary) (encList (encClause encNat)) := by
  induction k with
  | zero => exact computableInPolyTime_issueDissatCNFExact 0
  | succ k ih =>
    have hex := computableInPolyTime_issueDissatCNFExact (k + 1)
    unfold issueDissatCNFBounded
    fun_prop

/-- **Polynomial-time computability of Step 1 of Algorithm 1 (`main.tex:344, 368`)**: for every
constant in-degree bound `k`, constructing `P' = profileToCNF k P` from `P` is computable in
polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`). -/
@[fun_prop]
theorem computableInPolyTime_profileToCNF (k : ℕ) :
    ComputableInPolyTime (profileToCNF k) encProfile encCNF := by
  have hib := computableInPolyTime_issueDissatCNFBounded k
  change ComputableInPolyTime (profileToCNF k) encProfile (encList (encClause encNat))
  unfold profileToCNF
  fun_prop

/-- **Polynomial-time preservation of Algorithm 1 and Theorem 1 (`thm:approx-msat`,
`main.tex:271, 341-348`)**: for every constant `k`, if `alg` is computable in polynomial time
on `encCNF`, then `cmsApproxFromMinSat k alg` is computable in polynomial time on
`encProfile`. -/
theorem computableInPolyTime_cmsApproxFromMinSat (k : ℕ)
    {alg : CNF ℕ → List ℕ}
    (halg : ComputableInPolyTime alg encCNF (encList encNat)) :
    ComputableInPolyTime (cmsApproxFromMinSat k alg) encProfile (encList encBool) := by
  have hcnf : ComputableInPolyTime (profileToCNF k) encProfile encCNF :=
    computableInPolyTime_profileToCNF k
  have hvs : ComputableInPolyTime (fun P => alg (profileToCNF k P)) encProfile (encList encNat) :=
    halg.comp hcnf
  have hbin : ComputableInPolyTime (id : ℕ → ℕ) encUnary encNat := unary_to_binary
  have hcont : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.contains p.2)
      (encPair (encList encNat) encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.contains p.2)
        (encPair (encList encNat) encNat) encBool := by fun_prop
    exact h1.comp ((fst (encList encNat) encUnary).prod (hbin.comp (snd (encList encNat) encUnary)))
  unfold cmsApproxFromMinSat
  have heq : (fun P => (List.range P.numIssues).map fun j => (alg (profileToCNF k P)).contains j) =
      fun P => (List.range P.numIssues).map fun j =>
        (fun p : List ℕ × ℕ => p.1.contains p.2) (alg (profileToCNF k P), j) := rfl
  rw [heq]
  exact mapWith hcont hvs (range.comp computableInPolyTime_profile_numIssues)

/-- **Theorem 1 polynomial-time reduction (`thm:approx-msat`, `main.tex:269-272`)**: any
polynomial-time `MIN 2-SAT` solver lifts via Algorithm 1 to a polynomial-time CMS solver. -/
theorem theorem1_approx_msat_polyTime
    {alg : CNF ℕ → List ℕ}
    (halg : ComputableInPolyTime alg encCNF (encList encNat)) :
    ComputableInPolyTime (cmsApproxFromMinSat 1 alg) encProfile (encList encBool) :=
  computableInPolyTime_cmsApproxFromMinSat 1 halg

/-- **Theorem 2 polynomial-time computability (`thm:cmboundeddegree`, `main.tex:374-377`)**: for
every constant `k : ℕ`, `cmsBoundedDegreeApprox k` is computable in deterministic polynomial
time (`ComputableInPolyTime`) on `encProfile`. -/
@[fun_prop]
theorem theorem2_cmboundeddegree_polyTime (k : ℕ) :
    ComputableInPolyTime (cmsBoundedDegreeApprox k) encProfile (encList encBool) :=
  computableInPolyTime_cmsApproxFromMinSat k computableInPolyTime_minSatTwoApprox

end Papers.arxiv_2202_01660
