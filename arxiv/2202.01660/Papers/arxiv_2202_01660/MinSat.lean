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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# MIN SAT and Marathe–Ravi's Polynomial-Time 2-Approximation

This module defines the `MIN SAT` and `MIN k-SAT` optimization problems on the canonical
propositional CNF carrier `Cslib.Logic.PL.CNF ℕ` (`main.tex:251, 336`), together with an
unconditional, deterministic, polynomial-time (`ComputableInPolyTime`) 2-approximation algorithm
for `MIN SAT` following Marathe and Ravi (1996, *Inform. Process. Lett.* 58(1), 23–29) as cited
in Section 3 of `arXiv:2202.01660` (`main.tex:368`).

## Main definitions

* `satCount`: number of clauses of a `CNF ℕ` satisfied by a Boolean assignment `σ : ℕ → Bool`.
* `minSatOpt`: optimal `MIN SAT` cost `min_σ satCount φ σ`.
* `evalTrueVars`: Boolean assignment encoded by a finite list `vs : List ℕ` of true variables.
* `IsMinKSatApprox`, `IsMinSatApprox`, `IsRandMinKSatApprox`: deterministic and randomized
  multiplicative approximation guarantees for `MIN k-SAT` and `MIN SAT`.
* `minSatTwoApprox`: Marathe–Ravi greedy maximal-matching 2-approximation for `MIN SAT`.

## Main results

* `satCount_minSatTwoApprox_le`: for every `φ : CNF ℕ`,
  `satCount φ (evalTrueVars (minSatTwoApprox φ)) ≤ 2 * minSatOpt φ`.
* `isMinSatApprox_minSatTwoApprox`: `minSatTwoApprox` is a `2`-approximation for `MIN SAT`.
* `computableInPolyTime_minSatTwoApprox`: `minSatTwoApprox` is computable in polynomial time
  (`Turing.MultiTapeTM.ComputableInPolyTime`) on `encCNF`.
-/

public section

namespace Papers.arxiv_2202_01660

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### MIN SAT / MIN k-SAT objective and approximation notions -/

/-- Number of clauses in `φ : CNF ℕ` satisfied by assignment `σ : ℕ → Bool`. -/
def satCount (φ : CNF ℕ) (σ : ℕ → Bool) : ℕ :=
  φ.countP (Clause.eval σ)

/-- Satisfied-clause count is additive under list concatenation. -/
@[simp]
theorem satCount_append (φ ψ : CNF ℕ) (σ : ℕ → Bool) :
    satCount (φ ++ ψ) σ = satCount φ σ + satCount ψ σ := by
  simp [satCount, List.countP_append]

/-- Satisfied-clause count of the empty formula is zero. -/
@[simp]
theorem satCount_nil (σ : ℕ → Bool) : satCount [] σ = 0 := by
  simp [satCount]

/-- Satisfied-clause count of a cons formula. -/
@[simp]
theorem satCount_cons (c : Clause ℕ) (φ : CNF ℕ) (σ : ℕ → Bool) :
    satCount (c :: φ) σ = (if c.eval σ then 1 else 0) + satCount φ σ := by
  unfold satCount
  rw [List.countP_cons]
  cases h : c.eval σ <;> simp [Nat.add_comm]

/-- Satisfied-clause count is invariant under clause permutation. -/
theorem satCount_perm {φ ψ : CNF ℕ} (h : φ.Perm ψ) (σ : ℕ → Bool) :
    satCount φ σ = satCount ψ σ :=
  h.countP_eq (Clause.eval σ)

/-- Satisfied-clause count is bounded by the number of clauses. -/
theorem satCount_le_length (φ : CNF ℕ) (σ : ℕ → Bool) :
    satCount φ σ ≤ φ.length :=
  List.countP_le_length

/-- Every clause of `φ` is satisfied iff `satCount φ σ = φ.length`. -/
theorem satCount_eq_length_iff {φ : CNF ℕ} {σ : ℕ → Bool} :
    satCount φ σ = φ.length ↔ ∀ c ∈ φ, c.eval σ = true := by
  unfold satCount
  exact List.countP_eq_length

/-- Some clause of `φ` is falsified iff `satCount φ σ < φ.length`. -/
theorem satCount_lt_length_iff {φ : CNF ℕ} {σ : ℕ → Bool} :
    satCount φ σ < φ.length ↔ ∃ c ∈ φ, c.eval σ = false := by
  have hle := satCount_le_length φ σ
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, satCount_eq_length_iff]
  push Not
  constructor
  · rintro ⟨c, hc, hne⟩
    refine ⟨c, hc, ?_⟩
    cases h : c.eval σ
    · rfl
    · exact absurd h hne
  · rintro ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [hf]; decide⟩

/-- Satisfied-clause count of a flattened list of formulas equals the sum of counts. -/
theorem satCount_flatten (L : List (CNF ℕ)) (σ : ℕ → Bool) :
    satCount L.flatten σ = (L.map fun φ => satCount φ σ).sum := by
  induction L with
  | nil => simp
  | cons φ L ih => simp [List.flatten_cons, ih]

/-- Optimal `MIN SAT` cost `OPT(φ) = min_σ satCount φ σ` (`main.tex:251, 355`). -/
noncomputable def minSatOpt (φ : CNF ℕ) : ℕ :=
  sInf (Set.range (satCount φ))

/-- `minSatOpt φ` is at most the satisfied-clause count of any assignment `σ`. -/
theorem minSatOpt_le (φ : CNF ℕ) (σ : ℕ → Bool) :
    minSatOpt φ ≤ satCount φ σ :=
  Nat.sInf_le ⟨σ, rfl⟩

/-- Every CNF formula admits an assignment achieving `minSatOpt φ`. -/
theorem exists_minSatOpt (φ : CNF ℕ) :
    ∃ σ : ℕ → Bool, satCount φ σ = minSatOpt φ :=
  Nat.sInf_mem (Set.range_nonempty (satCount φ))

/-- Finite-support Boolean assignment encoded by the list `vs : List ℕ` of variables set to
`true`. -/
def evalTrueVars (vs : List ℕ) (x : ℕ) : Bool :=
  vs.contains x

/-- Boolean formula for `evalTrueVars`. -/
theorem evalTrueVars_eq_contains (vs : List ℕ) (x : ℕ) :
    evalTrueVars vs x = vs.contains x := by rfl

/-- Semantic characterization of `evalTrueVars`. -/
theorem evalTrueVars_eq_true_iff (vs : List ℕ) (x : ℕ) :
    evalTrueVars vs x = true ↔ x ∈ vs := by
  simp [evalTrueVars]

/-- An algorithm `alg : CNF ℕ → List ℕ` achieves a multiplicative `α`-approximation for
`MIN k-SAT` (`main.tex:246, 271`) if on every `k`-CNF formula `φ` its assignment satisfies at
most `α * minSatOpt φ` clauses. -/
def IsMinKSatApprox (k : ℕ) (α : ℝ) (alg : CNF ℕ → List ℕ) : Prop :=
  ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) →
    (satCount φ (evalTrueVars (alg φ)) : ℝ) ≤ α * (minSatOpt φ : ℝ)

/-- Apply a `MIN k-SAT` `α`-approximation guarantee to a `k`-CNF formula. -/
theorem IsMinKSatApprox.bound {k : ℕ} {α : ℝ} {alg : CNF ℕ → List ℕ}
    (h : IsMinKSatApprox k α alg) {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    (satCount φ (evalTrueVars (alg φ)) : ℝ) ≤ α * (minSatOpt φ : ℝ) :=
  h φ hφ

/-- An algorithm `alg : CNF ℕ → List ℕ` achieves a multiplicative `α`-approximation for general
`MIN SAT` (arbitrary clause lengths). -/
def IsMinSatApprox (α : ℝ) (alg : CNF ℕ → List ℕ) : Prop :=
  ∀ φ : CNF ℕ, (satCount φ (evalTrueVars (alg φ)) : ℝ) ≤ α * (minSatOpt φ : ℝ)

/-- A general `MIN SAT` `α`-approximation is in particular a `MIN k-SAT` `α`-approximation for
every `k`. -/
theorem IsMinSatApprox.toMinKSat {α : ℝ} {alg : CNF ℕ → List ℕ}
    (h : IsMinSatApprox α alg) (k : ℕ) : IsMinKSatApprox k α alg :=
  fun φ _ => h φ

/-- A randomized algorithm `alg : CNF ℕ → PMF (List ℕ)` achieves an expected multiplicative
`α`-approximation for `MIN k-SAT` if on every `k`-CNF formula `φ` the expected number of
satisfied clauses is at most `α * minSatOpt φ`. -/
def IsRandMinKSatApprox (k : ℕ) (α : ℝ) (alg : CNF ℕ → PMF (List ℕ)) : Prop :=
  ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) →
    (∑' vs : List ℕ, (alg φ vs).toReal * (satCount φ (evalTrueVars vs) : ℝ)) ≤
      α * (minSatOpt φ : ℝ)

/-- Apply a randomized `MIN k-SAT` `α`-approximation guarantee to a `k`-CNF formula. -/
theorem IsRandMinKSatApprox.bound {k : ℕ} {α : ℝ} {alg : CNF ℕ → PMF (List ℕ)}
    (h : IsRandMinKSatApprox k α alg) {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    (∑' vs : List ℕ, (alg φ vs).toReal * (satCount φ (evalTrueVars vs) : ℝ)) ≤
      α * (minSatOpt φ : ℝ) :=
  h φ hφ

/-! ### Marathe–Ravi (1996) polynomial-time 2-approximation for MIN SAT -/

/-- Whether a clause is a tautology (contains both a literal and its complement). -/
def clauseIsTautology (c : Clause ℕ) : Bool :=
  c.any fun l => c.contains (l.1, !l.2)

/-- Whether two clauses conflict (contain complementary literals). -/
def clauseConflicts (c₁ c₂ : Clause ℕ) : Bool :=
  c₁.any fun l => c₂.contains (l.1, !l.2)

/-- A tautological clause is satisfied by every Boolean assignment. -/
theorem eval_eq_true_of_clauseIsTautology {c : Clause ℕ} (ht : clauseIsTautology c = true)
    (σ : ℕ → Bool) : c.eval σ = true := by
  unfold clauseIsTautology at ht
  simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨x, b⟩, hl₁, hl₂⟩
  rw [Clause.eval_eq_true_iff]
  cases hσ : σ x
  · cases b
    · exact ⟨(x, false), hl₁, by simp [hσ]⟩
    · exact ⟨(x, false), hl₂, by simp [hσ]⟩
  · cases b
    · exact ⟨(x, true), hl₂, by simp [hσ]⟩
    · exact ⟨(x, true), hl₁, by simp [hσ]⟩

/-- Any assignment satisfies at least one of two conflicting clauses. -/
theorem eval_or_eval_of_clauseConflicts {c₁ c₂ : Clause ℕ} (hc : clauseConflicts c₁ c₂ = true)
    (σ : ℕ → Bool) : c₁.eval σ = true ∨ c₂.eval σ = true := by
  unfold clauseConflicts at hc
  simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨x, b⟩, hl₁, hl₂⟩
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  cases hσ : σ x
  · cases b
    · exact Or.inl ⟨(x, false), hl₁, by simp [hσ]⟩
    · exact Or.inr ⟨(x, false), hl₂, by simp [hσ]⟩
  · cases b
    · exact Or.inr ⟨(x, true), hl₂, by simp [hσ]⟩
    · exact Or.inl ⟨(x, true), hl₁, by simp [hσ]⟩

/-- One step of the greedy maximal-matching fold on the clause conflict graph: if `c` conflicts
with some clause in `unmatched`, delete the first such partner (matching them); otherwise insert
`c` into `unmatched`. -/
def greedyMatchStep (unmatched : CNF ℕ) (c : Clause ℕ) : CNF ℕ :=
  match (List.range unmatched.length).find? fun i =>
      clauseConflicts c (unmatched.getD i []) with
  | none => unmatched ++ [c]
  | some i => unmatched.take i ++ unmatched.drop (i + 1)

/-- Independent set of non-tautological clauses remaining unmatched after greedy maximal matching
on the conflict graph. -/
def greedyUnmatched (l : CNF ℕ) : CNF ℕ :=
  l.foldl greedyMatchStep []

/-- Marathe–Ravi (1996) 2-approximation algorithm for `MIN SAT`: filter out tautologies, run
greedy maximal matching on the clause conflict graph to obtain an independent set `unmatched`,
and falsify every literal appearing in `unmatched` by setting `x = true` iff `(x, false)` occurs
in `unmatched`. -/
def minSatTwoApprox (φ : CNF ℕ) : List ℕ :=
  let nonTaut := φ.filter fun c => !clauseIsTautology c
  let unmatched := greedyUnmatched nonTaut
  (unmatched.flatten.filter fun l => !l.2).map Prod.fst

/-- Proof-side companion to `greedyUnmatched` that also collects the matched conflicting pairs. -/
private def greedyMatchPairsStep (st : CNF ℕ × List (Clause ℕ × Clause ℕ)) (c : Clause ℕ) :
    CNF ℕ × List (Clause ℕ × Clause ℕ) :=
  match (List.range st.1.length).find? fun i =>
      clauseConflicts c (st.1.getD i []) with
  | none => (st.1 ++ [c], st.2)
  | some i => (st.1.take i ++ st.1.drop (i + 1), (c, st.1.getD i []) :: st.2)

private theorem greedyMatchPairsStep_fst (st : CNF ℕ × List (Clause ℕ × Clause ℕ))
    (c : Clause ℕ) : (greedyMatchPairsStep st c).1 = greedyMatchStep st.1 c := by
  unfold greedyMatchPairsStep greedyMatchStep
  cases (List.range st.1.length).find? fun i => clauseConflicts c (st.1.getD i []) <;> rfl

private theorem foldl_greedyMatchPairsStep_fst (l : CNF ℕ)
    (st : CNF ℕ × List (Clause ℕ × Clause ℕ)) :
    (l.foldl greedyMatchPairsStep st).1 = l.foldl greedyMatchStep st.1 := by
  induction l generalizing st with
  | nil => rfl
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih, greedyMatchPairsStep_fst]

private theorem perm_take_append_drop_succ {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.Perm (l[i] :: (l.take i ++ l.drop (i + 1))) := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    have h1 := (List.take_append_drop i l).symm
    have h2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1
  conv_lhs => rw [hsplit]
  exact List.perm_middle

private theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter fun a => !p a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact List.Perm.cons a ih
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm

private theorem clauseConflicts_symm (c₁ c₂ : Clause ℕ) :
    clauseConflicts c₁ c₂ = clauseConflicts c₂ c₁ := by
  have himp : ∀ a b : Clause ℕ, clauseConflicts a b = true → clauseConflicts b a = true := by
    intro a b h
    unfold clauseConflicts at h ⊢
    simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨x, p⟩, h1, h2⟩
    exact ⟨(x, !p), h2, by simpa using h1⟩
  cases h1 : clauseConflicts c₁ c₂ <;> cases h2 : clauseConflicts c₂ c₁
  · rfl
  · exact absurd (himp _ _ h2) (by rw [h1]; decide)
  · exact absurd (himp _ _ h1) (by rw [h2]; decide)
  · rfl

private theorem greedyUnmatched_invariants (l : CNF ℕ)
    (hnt : ∀ c ∈ l, clauseIsTautology c = false) :
    ∃ mp : List (Clause ℕ × Clause ℕ),
      l.Perm (greedyUnmatched l ++ mp.flatMap fun p => [p.1, p.2]) ∧
      (∀ c ∈ greedyUnmatched l, clauseIsTautology c = false) ∧
      (∀ c₁ ∈ greedyUnmatched l, ∀ c₂ ∈ greedyUnmatched l,
        clauseConflicts c₁ c₂ = false) ∧
      (∀ p ∈ mp, clauseConflicts p.1 p.2 = true) := by
  suffices hgen : ∀ (xs : CNF ℕ) (u : CNF ℕ) (mp : List (Clause ℕ × Clause ℕ)),
      (∀ c ∈ xs, clauseIsTautology c = false) →
      (∀ c ∈ u, clauseIsTautology c = false) →
      (∀ c₁ ∈ u, ∀ c₂ ∈ u, clauseConflicts c₁ c₂ = false) →
      (∀ p ∈ mp, clauseConflicts p.1 p.2 = true) →
      let res := xs.foldl greedyMatchPairsStep (u, mp)
      (xs ++ u ++ mp.flatMap fun p => [p.1, p.2]).Perm
          (res.1 ++ res.2.flatMap fun p => [p.1, p.2]) ∧
        (∀ c ∈ res.1, clauseIsTautology c = false) ∧
        (∀ c₁ ∈ res.1, ∀ c₂ ∈ res.1, clauseConflicts c₁ c₂ = false) ∧
        (∀ p ∈ res.2, clauseConflicts p.1 p.2 = true) by
    have h := hgen l [] [] hnt (by simp) (by simp) (by simp)
    have hfst : (l.foldl greedyMatchPairsStep ([], [])).1 = greedyUnmatched l :=
      foldl_greedyMatchPairsStep_fst l ([], [])
    refine ⟨(l.foldl greedyMatchPairsStep ([], [])).2, ?_, ?_, ?_, h.2.2.2⟩
    · rw [← hfst]; simpa using h.1
    · rw [← hfst]; exact h.2.1
    · rw [← hfst]; exact h.2.2.1
  intro xs
  induction xs with
  | nil =>
    intro u mp _ hu hno hmp
    exact ⟨List.Perm.refl _, hu, hno, hmp⟩
  | cons c xs ih =>
    intro u mp hxs hu hno hmp
    have hc_nt : clauseIsTautology c = false := hxs c (List.mem_cons_self ..)
    have hxs' : ∀ d ∈ xs, clauseIsTautology d = false :=
      fun d hd => hxs d (List.mem_cons_of_mem _ hd)
    simp only [List.foldl_cons]
    cases hfind : (List.range u.length).find? fun i => clauseConflicts c (u.getD i []) with
    | none =>
      have hstep_eq : greedyMatchPairsStep (u, mp) c = (u ++ [c], mp) := by
        simp only [greedyMatchPairsStep, hfind]
      rw [hstep_eq]
      have hno_c : ∀ d ∈ u, clauseConflicts c d = false := by
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
        rw [List.getD_eq_getElem _ _ hi] at hnone
        cases hc : clauseConflicts c u[i]
        · rfl
        · exact absurd hc hnone
      have hu' : ∀ d ∈ u ++ [c], clauseIsTautology d = false := by
        intro d hd
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hu d hd
        · exact hc_nt
      have hno' : ∀ c₁ ∈ u ++ [c], ∀ c₂ ∈ u ++ [c], clauseConflicts c₁ c₂ = false := by
        intro c₁ h₁ c₂ h₂
        rw [List.mem_append, List.mem_singleton] at h₁ h₂
        rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
        · exact hno c₁ h₁ c₂ h₂
        · rw [clauseConflicts_symm]; exact hno_c c₁ h₁
        · exact hno_c c₂ h₂
        · exact hc_nt
      have hstep := ih (u ++ [c]) mp hxs' hu' hno' hmp
      refine ⟨?_, hstep.2.1, hstep.2.2.1, hstep.2.2.2⟩
      have hperm0 : ((c :: xs) ++ u ++ mp.flatMap fun p => [p.1, p.2]).Perm
          (xs ++ (u ++ [c]) ++ mp.flatMap fun p => [p.1, p.2]) := by
        refine List.Perm.append_right _ ?_
        have hp1 : (c :: (xs ++ u)).Perm ((xs ++ u) ++ [c]) :=
          (List.perm_append_singleton c (xs ++ u)).symm
        simpa [List.append_assoc] using hp1
      exact hperm0.trans hstep.1
    | some i =>
      have hstep_eq : greedyMatchPairsStep (u, mp) c =
          (u.take i ++ u.drop (i + 1), (c, u.getD i []) :: mp) := by
        simp only [greedyMatchPairsStep, hfind]
      rw [hstep_eq]
      have hi_mem := List.mem_of_find?_eq_some hfind
      have hi : i < u.length := List.mem_range.mp hi_mem
      have hconf : clauseConflicts c (u.getD i []) = true :=
        List.find?_some (p := fun i => clauseConflicts c (u.getD i [])) hfind
      have hsub : ∀ d ∈ u.take i ++ u.drop (i + 1), d ∈ u := by
        intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact List.mem_of_mem_take hd
        · exact List.mem_of_mem_drop hd
      have hu' : ∀ d ∈ u.take i ++ u.drop (i + 1), clauseIsTautology d = false :=
        fun d hd => hu d (hsub d hd)
      have hno' : ∀ c₁ ∈ u.take i ++ u.drop (i + 1), ∀ c₂ ∈ u.take i ++ u.drop (i + 1),
          clauseConflicts c₁ c₂ = false :=
        fun c₁ h₁ c₂ h₂ => hno c₁ (hsub c₁ h₁) c₂ (hsub c₂ h₂)
      have hmp' : ∀ p ∈ (c, u.getD i []) :: mp, clauseConflicts p.1 p.2 = true := by
        intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hconf
        · exact hmp p hp
      have hstep := ih (u.take i ++ u.drop (i + 1)) ((c, u.getD i []) :: mp)
        hxs' hu' hno' hmp'
      refine ⟨?_, hstep.2.1, hstep.2.2.1, hstep.2.2.2⟩
      have hu_perm : u.Perm (u.getD i [] :: (u.take i ++ u.drop (i + 1))) := by
        rw [List.getD_eq_getElem _ _ hi]
        exact perm_take_append_drop_succ u hi
      have hperm0 : ((c :: xs) ++ u ++ mp.flatMap fun p => [p.1, p.2]).Perm
          (xs ++ (u.take i ++ u.drop (i + 1)) ++
            ((c, u.getD i []) :: mp).flatMap fun p => [p.1, p.2]) := by
        simp only [List.flatMap_cons, List.cons_append]
        have h1 : (c :: (xs ++ u ++ mp.flatMap fun p => [p.1, p.2])).Perm
            (c :: (xs ++ (u.getD i [] :: (u.take i ++ u.drop (i + 1))) ++
              mp.flatMap fun p => [p.1, p.2])) :=
          List.Perm.cons c (List.Perm.append_right _ (List.Perm.append_left xs hu_perm))
        have h2 : (xs ++ (u.getD i [] :: (u.take i ++ u.drop (i + 1)))).Perm
            (u.getD i [] :: (xs ++ (u.take i ++ u.drop (i + 1)))) :=
          List.perm_middle
        have h3 := List.Perm.cons c (List.Perm.append_right (mp.flatMap fun p => [p.1, p.2]) h2)
        have h4 : (([c, u.getD i []] ++ (xs ++ (u.take i ++ u.drop (i + 1)))) ++
              mp.flatMap fun p => [p.1, p.2]).Perm
            (((xs ++ (u.take i ++ u.drop (i + 1))) ++ [c, u.getD i []]) ++
              mp.flatMap fun p => [p.1, p.2]) :=
          List.Perm.append_right _ List.perm_append_comm
        have h4' : (c :: u.getD i [] ::
              (xs ++ (u.take i ++ u.drop (i + 1)) ++ mp.flatMap fun p => [p.1, p.2])).Perm
            (xs ++ (u.take i ++ u.drop (i + 1)) ++
              (c :: u.getD i [] :: mp.flatMap fun p => [p.1, p.2])) := by
          simpa [List.append_assoc] using h4
        exact (h1.trans h3).trans h4'
      exact hperm0.trans hstep.1

private theorem eval_eq_false_of_mem_unmatched {u : CNF ℕ}
    (hno : ∀ c₁ ∈ u, ∀ c₂ ∈ u, clauseConflicts c₁ c₂ = false)
    {c : Clause ℕ} (hc : c ∈ u) :
    c.eval (evalTrueVars ((u.flatten.filter fun l => !l.2).map Prod.fst)) = false := by
  let vs := (u.flatten.filter fun l => !l.2).map Prod.fst
  change c.eval (evalTrueVars vs) = false
  by_contra htrue
  have hct : c.eval (evalTrueVars vs) = true := by
    cases h : c.eval (evalTrueVars vs)
    · exact absurd h htrue
    · rfl
  rw [Clause.eval_eq_true_iff] at hct
  rcases hct with ⟨⟨x, b⟩, hxb, heval⟩
  cases b with
  | false =>
    have hmem : x ∈ vs := by
      rw [List.mem_map]
      refine ⟨(x, false), ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_flatten.mpr ⟨c, hc, hxb⟩, rfl⟩
    have htv : evalTrueVars vs x = true := (evalTrueVars_eq_true_iff vs x).mpr hmem
    simp only [htv] at heval
    cases heval
  | true =>
    have htv : evalTrueVars vs x = true := by
      simpa only [Literal.eval, beq_true] using heval
    have hmem := (evalTrueVars_eq_true_iff vs x).mp htv
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨y, b'⟩, hflt, rfl⟩
    rw [List.mem_filter] at hflt
    have hb' : b' = false := by cases b' <;> simp_all
    subst hb'
    obtain ⟨c', hc', hmem'⟩ := List.mem_flatten.mp hflt.1
    have hconf : clauseConflicts c c' = true := by
      unfold clauseConflicts
      simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨(y, true), hxb, hmem'⟩
    have hno' := hno c hc c' hc'
    rw [hconf] at hno'
    cases hno'

private theorem satCount_flatMap_pairs_ge (mp : List (Clause ℕ × Clause ℕ))
    (hmp : ∀ p ∈ mp, clauseConflicts p.1 p.2 = true) (σ : ℕ → Bool) :
    mp.length ≤ satCount (mp.flatMap fun p => [p.1, p.2]) σ := by
  induction mp with
  | nil => simp
  | cons p mp ih =>
    have hconf := hmp p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hmp q (List.mem_cons_of_mem _ hq))
    have h12 := eval_or_eval_of_clauseConflicts hconf σ
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, satCount_cons,
      List.length_cons]
    rcases h12 with h1 | h2
    · rw [h1]; simp only [↓reduceIte]; omega
    · rw [h2]; simp only [↓reduceIte]; omega

private theorem satCount_flatMap_pairs_le (mp : List (Clause ℕ × Clause ℕ)) (σ : ℕ → Bool) :
    satCount (mp.flatMap fun p => [p.1, p.2]) σ ≤ 2 * mp.length := by
  have hlen : (mp.flatMap fun p => [p.1, p.2]).length = 2 * mp.length := by
    induction mp with
    | nil => simp
    | cons p mp ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  have h := satCount_le_length (mp.flatMap fun p => [p.1, p.2]) σ
  omega

/-- **Marathe–Ravi (1996) 2-approximation guarantee for `MIN SAT`**: for every CNF formula `φ`
and every Boolean assignment `τ`, `minSatTwoApprox φ` satisfies at most `2 * satCount φ τ`
clauses. -/
theorem satCount_minSatTwoApprox_le_two_mul (φ : CNF ℕ) (τ : ℕ → Bool) :
    satCount φ (evalTrueVars (minSatTwoApprox φ)) ≤ 2 * satCount φ τ := by
  let taut := φ.filter clauseIsTautology
  let nonTaut := φ.filter fun c => !clauseIsTautology c
  have hpart : φ.Perm (taut ++ nonTaut) := perm_filter_append_filter_not clauseIsTautology φ
  have hnt : ∀ c ∈ nonTaut, clauseIsTautology c = false := by
    intro c hc
    have h := (List.mem_filter.mp hc).2
    cases ht : clauseIsTautology c <;> simp_all
  obtain ⟨mp, hperm_nt, _hu_nt, hu_no, hmp_conf⟩ := greedyUnmatched_invariants nonTaut hnt
  have hperm_all : φ.Perm (taut ++ greedyUnmatched nonTaut ++ mp.flatMap fun p => [p.1, p.2]) := by
    rw [List.append_assoc]
    exact hpart.trans (List.Perm.append_left taut hperm_nt)
  have htaut_sat : ∀ σ, satCount taut σ = taut.length := by
    intro σ
    unfold satCount
    rw [List.countP_eq_length]
    intro c hc
    exact eval_eq_true_of_clauseIsTautology (List.mem_filter.mp hc).2 σ
  have hu_unsat : satCount (greedyUnmatched nonTaut) (evalTrueVars (minSatTwoApprox φ)) = 0 := by
    unfold satCount
    rw [List.countP_eq_zero]
    intro c hc
    have hf := eval_eq_false_of_mem_unmatched hu_no hc
    change c.eval (evalTrueVars (((greedyUnmatched nonTaut).flatten.filter fun l => !l.2).map
      Prod.fst)) = true → False
    rw [hf]
    decide
  have hupper : satCount φ (evalTrueVars (minSatTwoApprox φ)) ≤ taut.length + 2 * mp.length := by
    rw [satCount_perm hperm_all, satCount_append, satCount_append, htaut_sat, hu_unsat,
      Nat.add_zero]
    exact Nat.add_le_add_left (satCount_flatMap_pairs_le mp _) _
  have hlower : taut.length + mp.length ≤ satCount φ τ := by
    rw [satCount_perm hperm_all, satCount_append, satCount_append, htaut_sat]
    have hmp_ge := satCount_flatMap_pairs_ge mp hmp_conf τ
    omega
  omega

/-- **Marathe–Ravi (1996) 2-approximation vs. `minSatOpt`**: for every CNF formula `φ`,
`satCount φ (evalTrueVars (minSatTwoApprox φ)) ≤ 2 * minSatOpt φ`. -/
theorem satCount_minSatTwoApprox_le (φ : CNF ℕ) :
    satCount φ (evalTrueVars (minSatTwoApprox φ)) ≤ 2 * minSatOpt φ := by
  obtain ⟨τ, hτ⟩ := exists_minSatOpt φ
  rw [← hτ]
  exact satCount_minSatTwoApprox_le_two_mul φ τ

/-- `minSatTwoApprox` is a `2`-approximation algorithm for general `MIN SAT`. -/
theorem isMinSatApprox_minSatTwoApprox : IsMinSatApprox 2 minSatTwoApprox := by
  intro φ
  have h := satCount_minSatTwoApprox_le φ
  exact_mod_cast h

/-! ### Polynomial-time computability of `minSatTwoApprox` -/

private theorem greedyMatchStep_sublist_append (u : CNF ℕ) (c : Clause ℕ) :
    (greedyMatchStep u c).Sublist (u ++ [c]) := by
  unfold greedyMatchStep
  cases h : (List.range u.length).find? fun i => clauseConflicts c (u.getD i []) with
  | none => exact List.Sublist.refl _
  | some i =>
    have h1 : (u.take i ++ u.drop (i + 1)).Sublist u := by
      have hsplit : u = u.take i ++ u.drop i := (List.take_append_drop i u).symm
      conv_rhs => rw [hsplit]
      refine List.Sublist.append (List.Sublist.refl _) ?_
      by_cases hi : i < u.length
      · rw [List.drop_eq_getElem_cons hi]
        exact List.sublist_cons_self _ _
      · have hle : u.length ≤ i := Nat.le_of_not_lt hi
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le hle]
    exact h1.trans (List.sublist_append_left u [c])

private theorem foldl_greedyMatchStep_sublist (l : CNF ℕ) :
    (l.foldl greedyMatchStep []).Sublist l := by
  suffices ∀ (xs acc : CNF ℕ),
      ∀ base : CNF ℕ, acc.Sublist base → (xs.foldl greedyMatchStep acc).Sublist (base ++ xs) by
    simpa using this l [] [] (List.Sublist.refl _)
  intro xs
  induction xs with
  | nil =>
    intro acc base hsub
    simpa using hsub
  | cons c xs ih =>
    intro acc base hsub
    simp only [List.foldl_cons]
    have hstep : (greedyMatchStep acc c).Sublist (base ++ [c]) :=
      (greedyMatchStep_sublist_append acc c).trans (List.Sublist.append_right hsub [c])
    have hrec := ih (greedyMatchStep acc c) (base ++ [c]) hstep
    simpa [List.append_assoc] using hrec

private theorem computableInPolyTime_clauseIsTautology :
    ComputableInPolyTime clauseIsTautology (encClause encNat) encBool := by
  unfold clauseIsTautology
  fun_prop

private theorem computableInPolyTime_clauseConflicts :
    ComputableInPolyTime (fun p : Clause ℕ × Clause ℕ => clauseConflicts p.1 p.2)
      (encPair (encClause encNat) (encClause encNat)) encBool := by
  unfold clauseConflicts
  fun_prop

private theorem computableInPolyTime_greedyMatchStep :
    ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => greedyMatchStep p.1 p.2)
      (encPair (encList (encClause encNat)) (encClause encNat)) (encList (encClause encNat)) := by
  have hconf := computableInPolyTime_clauseConflicts
  have heq : (fun p : CNF ℕ × Clause ℕ => greedyMatchStep p.1 p.2) =
      fun p => ((List.range p.1.length).find? fun i =>
        clauseConflicts p.2 (p.1.getD i [])).elim
        (p.1 ++ [p.2]) (fun i => p.1.take i ++ p.1.drop (i + 1)) := by
    funext p
    unfold greedyMatchStep
    cases (List.range p.1.length).find? fun i => clauseConflicts p.2 (p.1.getD i []) <;> rfl
  rw [heq]
  fun_prop

private theorem computableInPolyTime_greedyUnmatched :
    ComputableInPolyTime greedyUnmatched (encList (encClause encNat))
      (encList (encClause encNat)) := by
  unfold greedyUnmatched
  exact foldl' (encA := encClause encNat) (encL := encList (encClause encNat))
    (encB := encList (encClause encNat))
    (list := id) (init := fun _ => []) (step := greedyMatchStep)
    id' (const []) computableInPolyTime_greedyMatchStep
    (B := fun l => (encList (encClause encNat) l).length) PolyBounded.self fun l i _ => by
      have hsub : ((l.take i).foldl greedyMatchStep []).Sublist l :=
        (foldl_greedyMatchStep_sublist (l.take i)).trans (List.take_sublist i l)
      exact length_encList_sublist (encClause encNat) hsub

/-- **Polynomial-time computability of Marathe–Ravi's 2-approximation**: `minSatTwoApprox` is
computable in deterministic polynomial time on `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_minSatTwoApprox :
    ComputableInPolyTime minSatTwoApprox encCNF (encList encNat) := by
  have htaut := computableInPolyTime_clauseIsTautology
  have hunm := computableInPolyTime_greedyUnmatched
  change ComputableInPolyTime minSatTwoApprox (encList (encClause encNat)) (encList encNat)
  unfold minSatTwoApprox
  fun_prop

end Papers.arxiv_2202_01660
