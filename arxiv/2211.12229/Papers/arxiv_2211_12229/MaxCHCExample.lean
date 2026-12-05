module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hossein Hojjat, Philipp Rümmer, "OptiRica: Towards an Efficient Optimizing Horn Solver",
arXiv:2211.12229 (EPTCS 373, 2022, pp. 35-43, DOI 10.4204/EPTCS.373.4),
https://arxiv.org/abs/2211.12229. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2211_12229.HornClauses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Parameterized Clause Set Example (`ClauseSatLattice` and `ClauseUnsatLattice`)

Formalization of Listing 2 and Section 3.2 of
Hossein Hojjat and Philipp Rümmer, *OptiRica: Towards an Efficient Optimizing Horn Solver*
(`arXiv:2211.12229`, EPTCS 373, 2022, pp. 35–43):

Consider the four parameterized constrained Horn clauses over integer variables `(x, y, n : ℤ)`,
relation symbol `Inv` of arity 3, and nullary flag parameters `Flag 0, Flag 1, Flag 2, Flag 3`:

- Clause `0`: `Inv(0, 0, n)         ← n > 0 ∧ Flag(0)`
- Clause `1`: `Inv(x + 1, y + 1, n) ← Inv(x, y, n) ∧ y < n ∧ Flag(1)`
- Clause `2`: `Inv(x + 2, y + 1, n) ← Inv(x, y, n) ∧ y < n ∧ Flag(2)`
- Clause `3`: `false                ← Inv(x, y, n) ∧ x ≥ 2 * n ∧ Flag(3)`

We construct the labeled powerset optimization lattice `l1 = PowerSetLattice(Flag).map(set2map)`
and the filtered optimization lattice `l2 = ClauseSatLattice(l1, clauses, Flag)` directly from the
general `Papers.arxiv_2211_12229.CHC.clauseSatLattice` framework, and prove:

1. **Exact satisfiability characterization** (`isSatisfiable_paramClauses_iff`):
   an instantiated subset `s ⊆ Fin 4` of flags yields a satisfiable clause system if and only if
   `¬ ((0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s)`. In particular, the full four-clause
   system (`Set.univ`) is unsatisfiable (`not_isSatisfiable_all_four_clauses`, line 315).
2. **Exact classification of maximal feasible elements** (`maximalFeasibleSet_l2_eq`,
   `ncard_maximalFeasibleSet_l2`):
   `l2` has precisely `3` maximal feasible elements, namely `{1, 2, 3}`, `{0, 1, 3}`, and
   `{0, 1, 2}`, corresponding to disabling the first (`0`), third (`2`), or fourth (`3`) clause
   (Section 3.2, lines 337–339).
3. **Exact optimal elements under unit weights** (`optimalSet_l2_eq`):
   all three maximal feasible subsets have cardinality `3` and are optimal.
4. **Dual MUS formulation via `ClauseUnsatLattice`** (`maximalFeasibleSet_l2Mus_eq`):
   on the inverted powerset lattice with `clauseUnsatLattice`, `{0, 2, 3}` is the unique minimal
   unsatisfiable subset (MUS) of the four clauses (Section 3.2, lines 341–346).

## Main declarations

- `Papers.arxiv_2211_12229.MaxCHCExample.clause0`,
  `Papers.arxiv_2211_12229.MaxCHCExample.clause1`,
  `Papers.arxiv_2211_12229.MaxCHCExample.clause2`,
  `Papers.arxiv_2211_12229.MaxCHCExample.clause3`,
  `Papers.arxiv_2211_12229.MaxCHCExample.paramClauses`
- `Papers.arxiv_2211_12229.MaxCHCExample.l1`, `Papers.arxiv_2211_12229.MaxCHCExample.l2`,
  `Papers.arxiv_2211_12229.MaxCHCExample.l2Mus`
- `Papers.arxiv_2211_12229.MaxCHCExample.isSatisfiable_paramClauses_iff`,
  `Papers.arxiv_2211_12229.MaxCHCExample.not_isSatisfiable_all_four_clauses`
- `Papers.arxiv_2211_12229.MaxCHCExample.maximalFeasibleSet_l2_eq`,
  `Papers.arxiv_2211_12229.MaxCHCExample.ncard_maximalFeasibleSet_l2`,
  `Papers.arxiv_2211_12229.MaxCHCExample.optimalSet_l2_eq`,
  `Papers.arxiv_2211_12229.MaxCHCExample.maximalFeasibleSet_l2Mus_eq`

## Source correspondence

- `main.tex` (arXiv:2211.12229 / EPTCS 373):
  - Section 3.2, Listing 2 (`\label{lst:paramClauses}`, lines 270–296) & prose
    (`\label{sec:maxCHC}`, lines 298–346): `paramClauses`, `l1`, `l2`, `l2Mus`,
    `isSatisfiable_paramClauses_iff`, `maximalFeasibleSet_l2_eq`, `ncard_maximalFeasibleSet_l2`,
    `maximalFeasibleSet_l2Mus_eq`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_12229.MaxCHCExample

open Papers.arxiv_2211_12229.CHC

/-- Environment carrying integer variables `(x, y, n) : ℤ × ℤ × ℤ`. -/
abbrev Env3 : Type := ℤ × ℤ × ℤ

/-- Arity signature for the single ternary relation symbol `Inv` (`Unit`). -/
abbrev invArity : Unit → ℕ := fun _ ↦ 3

/-- Arity signature for the four nullary flag parameters `Flag(0), …, Flag(3)` (`Fin 4`). -/
abbrev flagArity : Fin 4 → ℕ := fun _ ↦ 0

/-- Helper constructing an `Inv(t₀, t₁, t₂)` relational atom. -/
def invAtom (t₀ t₁ t₂ : Env3 → ℤ) : RelAtom Unit invArity Env3 ℤ where
  rel := ()
  args := fun ρ i ↦ match i with
    | ⟨0, _⟩ => t₀ ρ
    | ⟨1, _⟩ => t₁ ρ
    | ⟨2, _⟩ => t₂ ρ

/-- Helper constructing a nullary parameter atom `Flag(k)()`. -/
def flagAtom (k : Fin 4) : RelAtom (Fin 4) flagArity Env3 ℤ where
  rel := k
  args := fun _ i ↦ Fin.elim0 i

/-- Clause 0: `Inv(0, 0, n) ← n > 0 ∧ Flag(0)`. -/
def clause0 : ParamHornClause Unit (Fin 4) invArity flagArity Env3 ℤ where
  head := some (invAtom (fun _ ↦ 0) (fun _ ↦ 0) (fun ρ ↦ ρ.2.2))
  body := []
  params := [flagAtom 0]
  constraint := fun ρ ↦ ρ.2.2 > 0

/-- Clause 1: `Inv(x + 1, y + 1, n) ← Inv(x, y, n) ∧ y < n ∧ Flag(1)`. -/
def clause1 : ParamHornClause Unit (Fin 4) invArity flagArity Env3 ℤ where
  head := some (invAtom (fun ρ ↦ ρ.1 + 1) (fun ρ ↦ ρ.2.1 + 1) (fun ρ ↦ ρ.2.2))
  body := [invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2)]
  params := [flagAtom 1]
  constraint := fun ρ ↦ ρ.2.1 < ρ.2.2

/-- Clause 2: `Inv(x + 2, y + 1, n) ← Inv(x, y, n) ∧ y < n ∧ Flag(2)`. -/
def clause2 : ParamHornClause Unit (Fin 4) invArity flagArity Env3 ℤ where
  head := some (invAtom (fun ρ ↦ ρ.1 + 2) (fun ρ ↦ ρ.2.1 + 1) (fun ρ ↦ ρ.2.2))
  body := [invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2)]
  params := [flagAtom 2]
  constraint := fun ρ ↦ ρ.2.1 < ρ.2.2

/-- Clause 3: `false ← Inv(x, y, n) ∧ x ≥ 2 * n ∧ Flag(3)`. -/
def clause3 : ParamHornClause Unit (Fin 4) invArity flagArity Env3 ℤ where
  head := none
  body := [invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2)]
  params := [flagAtom 3]
  constraint := fun ρ ↦ ρ.1 ≥ 2 * ρ.2.2

/-- The four-element set of parameterized clauses over `Inv` and flags `0, 1, 2, 3`. -/
def paramClauses : Set (ParamHornClause Unit (Fin 4) invArity flagArity Env3 ℤ) :=
  {clause0, clause1, clause2, clause3}

/-- The labeled powerset lattice over `Fin 4` mapped to flag substitutions under unit cardinality
score. -/
noncomputable def l1 :
    LabeledOptLattice (Set (Fin 4)) ℕ (ParamSubst (Fin 4) flagArity ℤ) :=
  (LabeledOptLattice.powerset (α := Fin 4)).map (flagSubst (Par := Fin 4) (U := ℤ))

/-- The filtered MaxCHC optimization lattice over `l1` and `paramClauses`. -/
noncomputable def l2 :
    LabeledOptLattice (Set (Fin 4)) ℕ (ParamSubst (Fin 4) flagArity ℤ) :=
  clauseSatLattice l1 (monotone_flagSubst (Par := Fin 4) (U := ℤ)) paramClauses

/-- The dual MUS optimization lattice over the inverted powerset of `Fin 4` filtered by
unsatisfiability of `paramClauses`. -/
noncomputable def l2Mus :
    LabeledOptLattice (Set (Fin 4))ᵒᵈ ℕ (ParamSubst (Fin 4) flagArity ℤ) :=
  clauseUnsatLattice
    { toOptLattice := OptLattice.invertedPowerset (α := Fin 4)
      getLabel := fun s ↦ flagSubst (Par := Fin 4) (U := ℤ) (OrderDual.ofDual s) }
    (antitone_flagSubst_dual (Par := Fin 4) (U := ℤ))
    paramClauses

/-- The three-element subset `{0, 2, 3}` of flags corresponding to clauses 0, 2, and 3. -/
def unsatCore : Set (Fin 4) := {(0 : Fin 4), 2, 3}

/-- Maximal feasible flag set disabling Clause 0: `{1, 2, 3}`. -/
def disableClause0 : Set (Fin 4) := {(1 : Fin 4), 2, 3}

/-- Maximal feasible flag set disabling Clause 2: `{0, 1, 3}`. -/
def disableClause2 : Set (Fin 4) := {(0 : Fin 4), 1, 3}

/-- Maximal feasible flag set disabling Clause 3: `{0, 1, 2}`. -/
def disableClause3 : Set (Fin 4) := {(0 : Fin 4), 1, 2}

/-- When flags `0`, `2`, and `3` are all enabled, the instantiated clause set is unsatisfiable:
from `(0, 0, 1)` Clause 0 derives `Inv(0, 0, 1)`, Clause 2 derives `Inv(2, 1, 1)`, and Clause 3
derives `False` since `2 ≥ 2 * 1`. -/
theorem not_isSatisfiable_of_unsatCore_subset {s : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ s) (h2 : (2 : Fin 4) ∈ s) (h3 : (3 : Fin 4) ∈ s) :
    ¬ IsSatisfiable (instantiateSet paramClauses (flagSubst (U := ℤ) s)) := by
  rintro ⟨I, hI⟩
  have hc0 : (clause0.instantiate (flagSubst (U := ℤ) s)).Satisfies I :=
    hI _ ⟨clause0, by simp [paramClauses], rfl⟩
  have hc2 : (clause2.instantiate (flagSubst (U := ℤ) s)).Satisfies I :=
    hI _ ⟨clause2, by simp [paramClauses], rfl⟩
  have hc3 : (clause3.instantiate (flagSubst (U := ℤ) s)).Satisfies I :=
    hI _ ⟨clause3, by simp [paramClauses], rfl⟩
  have hInv0 : (invAtom (fun _ ↦ 0) (fun _ ↦ 0) (fun ρ ↦ ρ.2.2)).eval I (0, 0, 1) := by
    apply hc0 (0, 0, 1)
    · simp [ParamHornClause.instantiate_body, clause0]
    · refine ⟨by change (1 : ℤ) > 0; omega, ?_⟩
      intro a ha
      simp only [clause0, List.mem_singleton] at ha
      subst ha
      exact h0
  have hInv1 :
      (invAtom (fun ρ ↦ ρ.1 + 2) (fun ρ ↦ ρ.2.1 + 1) (fun ρ ↦ ρ.2.2)).eval I (0, 0, 1) := by
    apply hc2 (0, 0, 1)
    · intro a ha
      rw [ParamHornClause.instantiate_body] at ha
      simp only [clause2, List.mem_singleton] at ha
      subst ha
      exact hInv0
    · refine ⟨by change (0 : ℤ) < 1; omega, ?_⟩
      intro a ha
      simp only [clause2, List.mem_singleton] at ha
      subst ha
      exact h2
  have hInv2 : (invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2)).eval I (2, 1, 1) := by
    rw [RelAtom.eval_iff] at hInv1 ⊢
    simpa [invAtom] using hInv1
  apply hc3 (2, 1, 1)
  · intro a ha
    rw [ParamHornClause.instantiate_body] at ha
    simp only [clause3, List.mem_singleton] at ha
    subst ha
    exact hInv2
  · refine ⟨by change (2 : ℤ) ≥ 2 * 1; omega, ?_⟩
    intro a ha
    simp only [clause3, List.mem_singleton] at ha
    subst ha
    exact h3

/-- If Clause 0 is disabled (`0 ∉ s`), the empty interpretation `Inv ≡ False` satisfies all
instantiated clauses. -/
theorem isSatisfiable_of_zero_notMem {s : Set (Fin 4)} (h0 : (0 : Fin 4) ∉ s) :
    IsSatisfiable (instantiateSet paramClauses (flagSubst (U := ℤ) s)) := by
  refine ⟨fun _ _ ↦ False, ?_⟩
  rintro d ⟨c, hc, rfl⟩ ρ hbody ⟨hC, hP⟩
  simp only [paramClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact (h0 (hP (flagAtom 0) (by simp [clause0]))).elim
  · exact hbody (invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2))
      (by simp [ParamHornClause.instantiate_body, clause1])
  · exact hbody (invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2))
      (by simp [ParamHornClause.instantiate_body, clause2])
  · exact hbody (invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2))
      (by simp [ParamHornClause.instantiate_body, clause3])

/-- If Clause 3 is disabled (`3 ∉ s`), the universal interpretation `Inv ≡ True` satisfies all
instantiated clauses. -/
theorem isSatisfiable_of_three_notMem {s : Set (Fin 4)} (h3 : (3 : Fin 4) ∉ s) :
    IsSatisfiable (instantiateSet paramClauses (flagSubst (U := ℤ) s)) := by
  refine ⟨fun _ _ ↦ True, ?_⟩
  rintro d ⟨c, hc, rfl⟩ ρ _ ⟨_, hP⟩
  simp only [paramClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · exact h3 (hP (flagAtom 3) (by simp [clause3]))

/-- If Clause 2 is disabled (`2 ∉ s`), the invariant `Inv(x, y, n) := (x = y ∧ y ≤ n ∧ n > 0)`
satisfies Clauses 0, 1, and 3 (since `x = y ≤ n` and `n > 0` contradict `x ≥ 2 * n`). -/
theorem isSatisfiable_of_two_notMem {s : Set (Fin 4)} (h2 : (2 : Fin 4) ∉ s) :
    IsSatisfiable (instantiateSet paramClauses (flagSubst (U := ℤ) s)) := by
  let I : Interp Unit invArity ℤ := fun _ v ↦ v 0 = v 1 ∧ v 1 ≤ v 2 ∧ v 2 > 0
  refine ⟨I, ?_⟩
  rintro d ⟨c, hc, rfl⟩ ρ hbody ⟨hC, hP⟩
  simp only [paramClauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · change (0 : ℤ) = 0 ∧ (0 : ℤ) ≤ ρ.2.2 ∧ ρ.2.2 > 0
    change ρ.2.2 > 0 at hC
    exact ⟨rfl, le_of_lt hC, hC⟩
  · have hb : I () ((invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2)).args ρ) :=
      hbody (invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2))
        (by simp [ParamHornClause.instantiate_body, clause1])
    obtain ⟨hxy, _, hn⟩ := hb
    change ρ.1 = ρ.2.1 at hxy
    change ρ.2.2 > 0 at hn
    change ρ.2.1 < ρ.2.2 at hC
    change ρ.1 + 1 = ρ.2.1 + 1 ∧ ρ.2.1 + 1 ≤ ρ.2.2 ∧ ρ.2.2 > 0
    exact ⟨by linarith, by linarith, hn⟩
  · exact (h2 (hP (flagAtom 2) (by simp [clause2]))).elim
  · have hb : I () ((invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2)).args ρ) :=
      hbody (invAtom (fun ρ ↦ ρ.1) (fun ρ ↦ ρ.2.1) (fun ρ ↦ ρ.2.2))
        (by simp [ParamHornClause.instantiate_body, clause3])
    obtain ⟨hxy, hyn, hn⟩ := hb
    change ρ.1 = ρ.2.1 at hxy
    change ρ.2.1 ≤ ρ.2.2 at hyn
    change ρ.2.2 > 0 at hn
    change ρ.1 ≥ 2 * ρ.2.2 at hC
    linarith

/-- Exact satisfiability characterization: `paramClauses[flagSubst s]` is satisfiable if and only
if not all of `{0, 2, 3}` are enabled. -/
theorem isSatisfiable_paramClauses_iff (s : Set (Fin 4)) :
    IsSatisfiable (instantiateSet paramClauses (flagSubst (U := ℤ) s)) ↔
      ¬ ((0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := by
  constructor
  · rintro hsat ⟨h0, h2, h3⟩
    exact not_isSatisfiable_of_unsatCore_subset h0 h2 h3 hsat
  · intro hnot
    by_cases h0 : (0 : Fin 4) ∈ s
    · by_cases h2 : (2 : Fin 4) ∈ s
      · have h3 : (3 : Fin 4) ∉ s := fun h3 ↦ hnot ⟨h0, h2, h3⟩
        exact isSatisfiable_of_three_notMem h3
      · exact isSatisfiable_of_two_notMem h2
    · exact isSatisfiable_of_zero_notMem h0

/-- The system consisting of all four parameterized clauses is unsatisfiable. -/
theorem not_isSatisfiable_all_four_clauses :
    ¬ IsSatisfiable (instantiateSet paramClauses (flagSubst (U := ℤ) Set.univ)) := by
  rw [isSatisfiable_paramClauses_iff]
  simp

@[simp, grind =]
lemma mem_l2_feasible_iff (s : Set (Fin 4)) :
    s ∈ l2.toOptLattice.feasible ↔
      ¬ ((0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := by
  simp only [l2, l1, clauseSatLattice_feasible, LabeledOptLattice.map_toOptLattice,
    LabeledOptLattice.powerset_toOptLattice, OptLattice.powerset_feasible, Set.univ_inter,
    Set.mem_ofPred_eq, LabeledOptLattice.map_getLabel, LabeledOptLattice.powerset_getLabel]
  exact isSatisfiable_paramClauses_iff s

/-- Complete classification of maximal feasible elements of `l2`: there are precisely three
maximal feasible elements, corresponding to disabling the first (`0`), third (`2`), or fourth
(`3`) clause. -/
theorem maximalFeasibleSet_l2_eq :
    l2.toOptLattice.maximalFeasibleSet = {disableClause0, disableClause2, disableClause3} := by
  ext s
  simp only [OptLattice.mem_maximalFeasibleSet_iff, OptLattice.isMaximalFeasible_iff,
    mem_l2_feasible_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfeas, hmax⟩
    by_cases h0 : (0 : Fin 4) ∈ s
    · by_cases h2 : (2 : Fin 4) ∈ s
      · have h3 : (3 : Fin 4) ∉ s := fun h3 ↦ hfeas ⟨h0, h2, h3⟩
        right; right
        have hsub : s ⊆ disableClause3 := by
          intro x hx
          fin_cases x <;> simp_all [disableClause3]
        by_contra hne
        have hlt : s ⊂ disableClause3 := lt_of_le_of_ne hsub hne
        exact hmax disableClause3 hlt (by simp [disableClause3])
      · right; left
        have hsub : s ⊆ disableClause2 := by
          intro x hx
          fin_cases x <;> simp_all [disableClause2]
        by_contra hne
        have hlt : s ⊂ disableClause2 := lt_of_le_of_ne hsub hne
        exact hmax disableClause2 hlt (by simp [disableClause2])
    · left
      have hsub : s ⊆ disableClause0 := by
        intro x hx
        fin_cases x <;> simp_all [disableClause0]
      by_contra hne
      have hlt : s ⊂ disableClause0 := lt_of_le_of_ne hsub hne
      exact hmax disableClause0 hlt (by simp [disableClause0])
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp [disableClause0], fun t hlt ht ↦ ?_⟩
      obtain ⟨a, hat, ha⟩ := Set.exists_of_ssubset hlt
      have ha0 : a = 0 := by fin_cases a <;> simp_all [disableClause0]
      subst ha0
      exact ht ⟨hat, hlt.le (by simp [disableClause0]), hlt.le (by simp [disableClause0])⟩
    · refine ⟨by simp [disableClause2], fun t hlt ht ↦ ?_⟩
      obtain ⟨a, hat, ha⟩ := Set.exists_of_ssubset hlt
      have ha2 : a = 2 := by fin_cases a <;> simp_all [disableClause2]
      subst ha2
      exact ht ⟨hlt.le (by simp [disableClause2]), hat, hlt.le (by simp [disableClause2])⟩
    · refine ⟨by simp [disableClause3], fun t hlt ht ↦ ?_⟩
      obtain ⟨a, hat, ha⟩ := Set.exists_of_ssubset hlt
      have ha3 : a = 3 := by fin_cases a <;> simp_all [disableClause3]
      subst ha3
      exact ht ⟨hlt.le (by simp [disableClause3]), hlt.le (by simp [disableClause3]), hat⟩

/-- `l2` has exactly `3` maximal feasible elements. -/
theorem ncard_maximalFeasibleSet_l2 :
    l2.toOptLattice.maximalFeasibleSet.ncard = 3 := by
  rw [maximalFeasibleSet_l2_eq]
  have h02 : disableClause0 ≠ disableClause2 := fun h ↦ by
    have : (2 : Fin 4) ∈ disableClause2 := h ▸ by simp [disableClause0]
    simp [disableClause2] at this
  have h03 : disableClause0 ≠ disableClause3 := fun h ↦ by
    have : (3 : Fin 4) ∈ disableClause3 := h ▸ by simp [disableClause0]
    simp [disableClause3] at this
  have h23 : disableClause2 ≠ disableClause3 := fun h ↦ by
    have : (3 : Fin 4) ∈ disableClause3 := h ▸ by simp [disableClause2]
    simp [disableClause3] at this
  rw [Set.ncard_insert_of_notMem (by simp [h02, h03]),
      Set.ncard_insert_of_notMem (by simp [h23]),
      Set.ncard_singleton]

private lemma card_disableClause0 : Nat.card disableClause0 = 3 := by
  have heq : disableClause0 = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp [disableClause0]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

private lemma card_disableClause2 : Nat.card disableClause2 = 3 := by
  have heq : disableClause2 = (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp [disableClause2]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

private lemma card_disableClause3 : Nat.card disableClause3 = 3 := by
  have heq : disableClause3 = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; simp [disableClause3]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- Under unit weights (cardinality score), all three maximal feasible subsets have score `3` and
are optimal in `l2`. -/
theorem optimalSet_l2_eq :
    l2.toOptLattice.optimalSet = {disableClause0, disableClause2, disableClause3} := by
  ext s
  rw [OptLattice.mem_optimalSet_iff, l2.toOptLattice.isOptimal_iff_forall_maximalFeasible]
  simp only [maximalFeasibleSet_l2_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ⟨hmax, _⟩
    have hm : s ∈ l2.toOptLattice.maximalFeasibleSet := hmax
    rw [maximalFeasibleSet_l2_eq] at hm
    exact hm
  · intro hs
    have hmax : l2.toOptLattice.IsMaximalFeasible s := by
      rw [← OptLattice.mem_maximalFeasibleSet_iff, maximalFeasibleSet_l2_eq]
      exact hs
    refine ⟨hmax, fun m hm ↦ ?_⟩
    simp only [l2, l1, clauseSatLattice_obj, LabeledOptLattice.map_toOptLattice,
      LabeledOptLattice.powerset_toOptLattice, OptLattice.powerset_obj]
    rcases hs with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
      simp only [card_disableClause0, card_disableClause2, card_disableClause3, le_rfl]

/-- On the dual MUS optimization lattice `l2Mus`, `unsatCore = {0, 2, 3}` is the unique maximal
feasible element (i.e., the unique minimally unsatisfiable subset of the four clauses). -/
theorem maximalFeasibleSet_l2Mus_eq :
    l2Mus.toOptLattice.maximalFeasibleSet = {OrderDual.toDual unsatCore} := by
  have hfeas : ∀ t : (Set (Fin 4))ᵒᵈ,
      t ∈ l2Mus.toOptLattice.feasible ↔
        (0 : Fin 4) ∈ (OrderDual.ofDual t : Set (Fin 4)) ∧
        (2 : Fin 4) ∈ (OrderDual.ofDual t : Set (Fin 4)) ∧
        (3 : Fin 4) ∈ (OrderDual.ofDual t : Set (Fin 4)) := fun t ↦ by
    simp only [l2Mus, clauseUnsatLattice_feasible, OptLattice.invertedPowerset_feasible,
      Set.univ_inter, Set.mem_ofPred_eq]
    rw [isSatisfiable_paramClauses_iff, not_not]
  ext s'
  rw [OptLattice.mem_maximalFeasibleSet_iff, OptLattice.isMaximalFeasible_iff,
    Set.mem_singleton_iff]
  simp only [hfeas]
  constructor
  · rintro ⟨⟨h0, h2, h3⟩, hmax⟩
    have hsub : unsatCore ⊆ (OrderDual.ofDual s' : Set (Fin 4)) := by
      intro x hx
      simp only [unsatCore, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    by_contra hne
    have hlt : s' < OrderDual.toDual unsatCore := lt_of_le_of_ne hsub hne
    exact hmax (OrderDual.toDual unsatCore) hlt (by simp [unsatCore])
  · rintro rfl
    refine ⟨by simp [unsatCore], fun t' hlt ht' ↦ ?_⟩
    have hss : (OrderDual.ofDual t' : Set (Fin 4)) ⊂ unsatCore := hlt
    have hsub : unsatCore ⊆ (OrderDual.ofDual t' : Set (Fin 4)) := by
      intro x hx
      simp only [unsatCore, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht'.1
      · exact ht'.2.1
      · exact ht'.2.2
    exact hss.not_subset hsub

end Papers.arxiv_2211_12229.MaxCHCExample
