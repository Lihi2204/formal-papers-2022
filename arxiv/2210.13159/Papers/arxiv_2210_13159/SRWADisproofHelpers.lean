module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13159.SRWADecompositions

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexample Witnesses, Source RHS Definitions, and Transition Helpers

Concrete $2$-CNF witnesses (`exampleBaseFormula`, `unitElimFormula`, `witnessLy`, `witnessLxy`,
`witnessLempty`), standing-hypothesis non-vacuity (`standing_nonvacuity`), exact right-hand-side
definitions (`paperC1`–`paperC4`, `paperQ`, `paperR`, `paperP`, `lemmaCZwoRHS`,
`expressionEAnaDoneRHS`, `recapInfiniteCaseDoneRHS`, `recapFiniteRHS`, `finiteCaseLHS`,
`recapFiniteCaseDoneRHS`, `recapExpectationDistributionRHS`), and $2$-variable Markov transition
helpers supporting `SRWADisproofsInfinite` and `SRWADisproofsFinite`.

## Source correspondence

`main.tex`: `\label{lem:LemmaWithSimpleEquation}`,
`\label{lem:LemmaWithCZwoUndQ}`, `\label{cor:ExpressionEAnaDone}`,
`\label{recap:InfiniteCaseDone}`, `\label{recap:FiniteCaseDone}`,
`\label{recap:expectation_distribution}`, `\label{eq:FirstIntroQ}`,
`\label{sec:CaseSk0}`, `\label{recap:Finite}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section ConcreteWitnesses

/-- Two-variable 2-CNF formula `(x ∨ y) ∧ (¬x ∨ y)` entailing the unit clause `(y)`. -/
def unitElimFormula : CNFFormula 2 := { {⟨0, true⟩, ⟨1, true⟩}, {⟨0, false⟩, ⟨1, true⟩} }
lemma unitElimFormula_def :
    unitElimFormula = { {⟨0, true⟩, ⟨1, true⟩}, {⟨0, false⟩, ⟨1, true⟩} } := by
  rw [unitElimFormula]

/-- Single unit clause `{(y)}` used as a logically entailed auxiliary clause set. -/
def witnessLy : CNFFormula 2 := { {⟨1, true⟩} }
lemma witnessLy_def : witnessLy = { {⟨1, true⟩} } := by rw [witnessLy]

/-- Pair of unit clauses `{(x), (y)}` used as a logically entailed auxiliary clause set. -/
def witnessLxy : CNFFormula 2 := { {⟨0, true⟩}, {⟨1, true⟩} }
lemma witnessLxy_def : witnessLxy = { {⟨0, true⟩}, {⟨1, true⟩} } := by rw [witnessLxy]

/-- Empty auxiliary clause set `∅`. -/
def witnessLempty : CNFFormula 2 := ∅
lemma witnessLempty_def : witnessLempty = ∅ := by rw [witnessLempty]

/-- Complete Boolean assignment `(true, false)` on `Fin 2`. -/
def assignTF : Fin 2 → Bool := fun j ↦ decide (j = 0)
lemma assignTF_def : assignTF = fun j ↦ decide (j = 0) := by ext j; rw [assignTF]
@[simp] lemma assignTF_apply (j : Fin 2) : assignTF j = decide (j = 0) := by rw [assignTF_def]

/-- Complete Boolean assignment `(false, false)` on `Fin 2`. -/
def assignFF : Fin 2 → Bool := fun _ ↦ false
lemma assignFF_def : assignFF = fun _ ↦ false := by ext j; rw [assignFF]
@[simp] lemma assignFF_apply (j : Fin 2) : assignFF j = false := by rw [assignFF_def]

/-- Complete Boolean assignment `(true, true)` on `Fin 2`. -/
def assignTT : Fin 2 → Bool := fun _ ↦ true
lemma assignTT_def : assignTT = fun _ ↦ true := by ext j; rw [assignTT]
@[simp] lemma assignTT_apply (j : Fin 2) : assignTT j = true := by rw [assignTT_def]

/-- Complete Boolean assignment `(false, true)` on `Fin 2`. -/
def assignFT : Fin 2 → Bool := fun j ↦ decide (j = 1)
lemma assignFT_def : assignFT = fun j ↦ decide (j = 1) := by ext j; rw [assignFT]
@[simp] lemma assignFT_apply (j : Fin 2) : assignFT j = decide (j = 1) := by rw [assignFT_def]

/-- Joint non-vacuity of the standing $2$-CNF hypotheses on `exampleBaseFormula`,
`unitElimFormula`, and the auxiliary clause sets `witnessLy`, `witnessLxy`, `witnessLempty`. -/
theorem standing_nonvacuity :
    IsProperCNF exampleBaseFormula ∧ IsKCNF 2 exampleBaseFormula ∧
      SatisfiableCNF exampleBaseFormula ∧
      witnessLy ⊆ resClosure 2 exampleBaseFormula \ exampleBaseFormula ∧
      witnessLxy ⊆ resClosure 2 exampleBaseFormula \ exampleBaseFormula ∧
      witnessLempty ⊆ resClosure 2 exampleBaseFormula \ exampleBaseFormula ∧
      Disjoint exampleBaseFormula witnessLy ∧ Disjoint exampleBaseFormula witnessLxy ∧
      Disjoint exampleBaseFormula witnessLempty ∧ EntailsSet exampleBaseFormula witnessLy ∧
      EntailsSet exampleBaseFormula witnessLxy ∧ EntailsSet exampleBaseFormula witnessLempty ∧
    IsProperCNF unitElimFormula ∧ IsKCNF 2 unitElimFormula ∧ SatisfiableCNF unitElimFormula ∧
      witnessLy ⊆ resClosure 2 unitElimFormula \ unitElimFormula ∧
      witnessLempty ⊆ resClosure 2 unitElimFormula \ unitElimFormula ∧
      Disjoint unitElimFormula witnessLy ∧ Disjoint unitElimFormula witnessLempty ∧
      EntailsSet unitElimFormula witnessLy ∧ EntailsSet unitElimFormula witnessLempty := by
  have hB := exampleBaseFormula_nonvacuity
  have mkRC : ∀ {F : CNFFormula 2} {C : Clause 2},
      C ∈ resIter 2 1 F \ F → C ∈ resClosure 2 F \ F := fun h ↦ Finset.mem_sdiff.mpr
    ⟨resIter_subset_resClosure 2 1 _ (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
  have mkDE : ∀ {F L : CNFFormula 2},
      L ⊆ resClosure 2 F \ F → Disjoint F L ∧ EntailsSet F L := fun h ↦
    ⟨Finset.disjoint_right.mpr fun _ hC ↦ (Finset.mem_sdiff.mp (h hC)).2,
      entailsSet_subset (entailsSet_resClosure 2 _) (h.trans Finset.sdiff_subset)⟩
  have hLyB : witnessLy ⊆ resClosure 2 exampleBaseFormula \ exampleBaseFormula := by
    rw [witnessLy_def]; exact Finset.singleton_subset_iff.mpr (mkRC hB.2.2.2.2.1)
  have hLxyB : witnessLxy ⊆ resClosure 2 exampleBaseFormula \ exampleBaseFormula := by
    rw [witnessLxy_def]; intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC
    · exact mkRC hB.2.2.2.1
    · rw [Finset.mem_singleton.mp hC]; exact mkRC hB.2.2.2.2.1
  have hL0s : ∀ F : CNFFormula 2, witnessLempty ⊆ resClosure 2 F \ F := fun _ ↦ by
    rw [witnessLempty_def]; exact Finset.empty_subset _
  have hL0de : ∀ F : CNFFormula 2, Disjoint F witnessLempty ∧ EntailsSet F witnessLempty :=
    fun _ ↦ ⟨by rw [witnessLempty_def]; exact Finset.disjoint_empty_right _,
      by rw [witnessLempty_def, entailsSet_iff]; simp⟩
  have hPropU : IsProperCNF unitElimFormula := by
    rw [isProperCNF_iff, unitElimFormula_def]; decide
  have hKcnU : IsKCNF 2 unitElimFormula := (isKCNF_iff 2 unitElimFormula).mpr ⟨hPropU, fun C hC ↦ by
    rw [unitElimFormula_def] at hC; rw [clauseWidth_def, clauseVars_def]
    rcases Finset.mem_insert.mp hC with rfl | hC
    · decide
    · rw [Finset.mem_singleton.mp hC]; decide⟩
  have hSatU : SatisfiableCNF unitElimFormula := (satisfiableCNF_iff _).mpr
    ⟨assignTT, by rw [evalCNF_apply, unitElimFormula_def, assignTT_def]; decide⟩
  have hLyU : witnessLy ⊆ resClosure 2 unitElimFormula \ unitElimFormula := by
    have hy : ({⟨1, true⟩} : Clause 2) ∈ resStep 2 unitElimFormula := by
      rw [mem_resStep_iff]; exact Or.inr ⟨⟨{⟨0, true⟩, ⟨1, true⟩},
        by rw [unitElimFormula_def]; decide, {⟨0, false⟩, ⟨1, true⟩},
        by rw [unitElimFormula_def]; decide, (isResolvent_iff _ _ _).mpr ⟨0,
          (isResolventOn_iff _ _ _ _).mpr ⟨by decide, by decide, by decide, by decide⟩⟩⟩,
        by decide⟩
    rw [witnessLy_def]; exact Finset.singleton_subset_iff.mpr <| Finset.mem_sdiff.mpr
      ⟨resIter_subset_resClosure 2 1 _ (by rw [resIter_succ, resIter_zero]; exact hy),
        by rw [unitElimFormula_def]; decide⟩
  exact ⟨hB.1, hB.2.1, hB.2.2.1, hLyB, hLxyB, hL0s _, (mkDE hLyB).1, (mkDE hLxyB).1,
    (hL0de _).1, (mkDE hLyB).2, (mkDE hLxyB).2, (hL0de _).2, hPropU, hKcnU, hSatU, hLyU,
    hL0s _, (mkDE hLyU).1, (hL0de _).1, (mkDE hLyU).2, (hL0de _).2⟩

end ConcreteWitnesses

section PaperRHSDefinitions

variable {n : ℕ} (F : CNFFormula n) (hF : SatisfiableCNF F)

/-- Constant factor `C₁(α, i) = ℙ[#Flips(F) = i | A(α)]` on the base formula `F`. -/
def paperC1 (α : Fin n → Bool) (i : ℕ) : ℝ≥0∞ :=
  srwaPathLaw F hF α {p | srwaFlips F p = (i : ℕ∞)}
lemma paperC1_def (α : Fin n → Bool) (i : ℕ) :
    paperC1 F hF α i = srwaPathLaw F hF α {p | srwaFlips F p = (i : ℕ∞)} := by rw [paperC1]
@[simp] lemma paperC1_apply (α : Fin n → Bool) (i : ℕ) :
    paperC1 F hF α i = srwaPathLaw F hF α {p | srwaFlips F p = (i : ℕ∞)} := by rw [paperC1_def]

variable {Ω : Type*} (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
  (α : Fin n → Bool)

/-- Conditional walk-position factor `C₂(α, k, γ)` conditioned on `Sel(j) = 0` (`1 ≤ j ≤ k-1`). -/
def paperC2 (k : ℕ) (γ : Fin n → Bool) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent (k - 1) γ)
    (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω
lemma paperC2_def (k : ℕ) (γ : Fin n → Bool) : paperC2 F hF Lrv hEnt α k γ = fun ω ↦
    probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent (k - 1) γ)
      (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω := by
  ext ω; rw [paperC2]
@[simp] lemma paperC2_apply (k : ℕ) (γ : Fin n → Bool) (ω : Ω) : paperC2 F hF Lrv hEnt α k γ ω =
    probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent (k - 1) γ)
      (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 (k - 1), {p | selInd L j p = 0}) ω := by
  rw [paperC2_def]

/-- Conditional walk-position factor `C₃(α, c, β)` conditioned on `FirstSel(c + 1)` and `A(α)`. -/
def paperC3 (c : ℕ) (β : Fin n → Bool) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c β) (fun L ↦ initEvent α ∩ firstSelEvent L c) ω
lemma paperC3_def (c : ℕ) (β : Fin n → Bool) : paperC3 F hF Lrv hEnt α c β = fun ω ↦
    probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c β)
      (fun L ↦ initEvent α ∩ firstSelEvent L c) ω := by ext ω; rw [paperC3]
@[simp] lemma paperC3_apply (c : ℕ) (β : Fin n → Bool) (ω : Ω) : paperC3 F hF Lrv hEnt α c β ω =
    probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c β)
      (fun L ↦ initEvent α ∩ firstSelEvent L c) ω := by rw [paperC3_def]

/-- Conditional walk-position factor `C₄(α, c, γ)` conditioned on `Sel(j) = 0` (`1 ≤ j ≤ c`). -/
def paperC4 (c : ℕ) (γ : Fin n → Bool) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c γ)
    (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 c, {p | selInd L j p = 0}) ω
lemma paperC4_def (c : ℕ) (γ : Fin n → Bool) : paperC4 F hF Lrv hEnt α c γ = fun ω ↦
    probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c γ)
      (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 c, {p | selInd L j p = 0}) ω := by
  ext ω; rw [paperC4]
@[simp] lemma paperC4_apply (c : ℕ) (γ : Fin n → Bool) (ω : Ω) : paperC4 F hF Lrv hEnt α c γ ω =
    probLCond F hF Lrv hEnt (fun _ ↦ walkAtEvent c γ)
      (fun L ↦ initEvent α ∩ ⋂ j ∈ Finset.Icc 1 c, {p | selInd L j p = 0}) ω := by
  rw [paperC4_def]

/-- Random variable `Q(α, k, γ) = P_L(Sel(k) = 0 | From_α To_γ In_{k-1}, A(α))`. -/
def paperQ (k : ℕ) (γ : Fin n → Bool) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
    (fun _ ↦ initEvent α ∩ walkAtEvent (k - 1) γ) ω
lemma paperQ_def (k : ℕ) (γ : Fin n → Bool) : paperQ F hF Lrv hEnt α k γ = fun ω ↦
    probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
      (fun _ ↦ initEvent α ∩ walkAtEvent (k - 1) γ) ω := by ext ω; rw [paperQ]
@[simp] lemma paperQ_apply (k : ℕ) (γ : Fin n → Bool) (ω : Ω) : paperQ F hF Lrv hEnt α k γ ω =
    probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L k p = 0})
      (fun _ ↦ initEvent α ∩ walkAtEvent (k - 1) γ) ω := by rw [paperQ_def]

/-- Random variable `R(α, c, γ) = P_L(Sel(c + 1) = 1 | From_α To_γ In_c, A(α))`. -/
def paperR (c : ℕ) (γ : Fin n → Bool) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L (c + 1) p = 1})
    (fun _ ↦ initEvent α ∩ walkAtEvent c γ) ω
lemma paperR_def (c : ℕ) (γ : Fin n → Bool) : paperR F hF Lrv hEnt α c γ = fun ω ↦
    probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L (c + 1) p = 1})
      (fun _ ↦ initEvent α ∩ walkAtEvent c γ) ω := by ext ω; rw [paperR]
@[simp] lemma paperR_apply (c : ℕ) (γ : Fin n → Bool) (ω : Ω) : paperR F hF Lrv hEnt α c γ ω =
    probLCond F hF Lrv hEnt (fun L ↦ {p | selInd L (c + 1) p = 1})
      (fun _ ↦ initEvent α ∩ walkAtEvent c γ) ω := by rw [paperR_def]

/-- Random variable `P(α, c, β, x) = P_L(Flip_α(c, β, x) | From_α To_β In_c, FirstSel(c+1))`. -/
def paperP (c : ℕ) (β : Fin n → Bool) (x : Fin n) (ω : Ω) : ℝ≥0∞ :=
  probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
    (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω
lemma paperP_def (c : ℕ) (β : Fin n → Bool) (x : Fin n) : paperP F hF Lrv hEnt α c β x = fun ω ↦
    probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
      (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω := by ext ω; rw [paperP]
@[simp] lemma paperP_apply (c : ℕ) (β : Fin n → Bool) (x : Fin n) (ω : Ω) :
    paperP F hF Lrv hEnt α c β x ω = probLCond F hF Lrv hEnt (fun _ ↦ flipAtEvent c β x)
      (fun L ↦ initEvent α ∩ firstSelEvent L c ∩ walkAtEvent c β) ω := by rw [paperP_def]

/-- Right-hand side of `lem:LemmaWithCZwoUndQ`: `∑_{γ : F(γ) = 0} C₂(α, k, γ) · Q(α, k, γ)`. -/
def lemmaCZwoRHS (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
    paperC2 F hF Lrv hEnt α k γ ω * paperQ F hF Lrv hEnt α k γ ω
lemma lemmaCZwoRHS_def (k : ℕ) : lemmaCZwoRHS F hF Lrv hEnt α k = fun ω ↦
    ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
      paperC2 F hF Lrv hEnt α k γ ω * paperQ F hF Lrv hEnt α k γ ω := by
  ext ω; rw [lemmaCZwoRHS]
@[simp] lemma lemmaCZwoRHS_apply (k : ℕ) (ω : Ω) :
    lemmaCZwoRHS F hF Lrv hEnt α k ω = ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
      paperC2 F hF Lrv hEnt α k γ ω * paperQ F hF Lrv hEnt α k γ ω := by rw [lemmaCZwoRHS_def]

/-- Right-hand side of `cor:ExpressionEAnaDone`: `C₁(α, i) · ∏_{k=1}^i lemmaCZwoRHS(k)`. -/
def expressionEAnaDoneRHS (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  paperC1 F hF α i * ∏ k ∈ Finset.Icc 1 i, lemmaCZwoRHS F hF Lrv hEnt α k ω
lemma expressionEAnaDoneRHS_def (i : ℕ) : expressionEAnaDoneRHS F hF Lrv hEnt α i = fun ω ↦
    paperC1 F hF α i * ∏ k ∈ Finset.Icc 1 i, lemmaCZwoRHS F hF Lrv hEnt α k ω := by
  ext ω; rw [expressionEAnaDoneRHS]
@[simp] lemma expressionEAnaDoneRHS_apply (i : ℕ) (ω : Ω) :
    expressionEAnaDoneRHS F hF Lrv hEnt α i ω = paperC1 F hF α i *
      ∏ k ∈ Finset.Icc 1 i, lemmaCZwoRHS F hF Lrv hEnt α k ω := by rw [expressionEAnaDoneRHS_def]

/-- Right-hand side of `recap:InfiniteCaseDone`. -/
def recapInfiniteCaseDoneRHS (ω : Ω) : ℝ≥0∞ :=
  ∑' i : ℕ, expressionEAnaDoneRHS F hF Lrv hEnt α i ω * (i : ℝ≥0∞)
lemma recapInfiniteCaseDoneRHS_def : recapInfiniteCaseDoneRHS F hF Lrv hEnt α = fun ω ↦
    ∑' i : ℕ, expressionEAnaDoneRHS F hF Lrv hEnt α i ω * (i : ℝ≥0∞) := by
  ext ω; rw [recapInfiniteCaseDoneRHS]
@[simp] lemma recapInfiniteCaseDoneRHS_apply (ω : Ω) : recapInfiniteCaseDoneRHS F hF Lrv hEnt α ω =
    ∑' i : ℕ, expressionEAnaDoneRHS F hF Lrv hEnt α i ω * (i : ℝ≥0∞) := by
  rw [recapInfiniteCaseDoneRHS_def]

/-- Right-hand side of `recap:Finite` (Appendix A.3). -/
def recapFiniteRHS (ω : Ω) : ℝ≥0∞ :=
  (∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
    paperC3 F hF Lrv hEnt α c β ω *
      (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
        paperC4 F hF Lrv hEnt α c γ ω * paperR F hF Lrv hEnt α c γ ω) *
      (∏ k ∈ Finset.Icc 1 c, ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
        paperC4 F hF Lrv hEnt α c γ ω * paperQ F hF Lrv hEnt α k γ ω) *
      ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars, paperP F hF Lrv hEnt α c β x ω *
        ((c + 1 : ℝ≥0∞) + ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω)) +
    probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
      ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ neverSelEvent L) ω
lemma recapFiniteRHS_def : recapFiniteRHS F hF Lrv hEnt α = fun ω ↦
    (∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
      paperC3 F hF Lrv hEnt α c β ω *
        (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
          paperC4 F hF Lrv hEnt α c γ ω * paperR F hF Lrv hEnt α c γ ω) *
        (∏ k ∈ Finset.Icc 1 c, ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
          paperC4 F hF Lrv hEnt α c γ ω * paperQ F hF Lrv hEnt α k γ ω) *
        ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars, paperP F hF Lrv hEnt α c β x ω *
          ((c + 1 : ℝ≥0∞) + ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω)) +
      probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
        ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ neverSelEvent L) ω := by
  ext ω; rw [recapFiniteRHS]
@[simp] lemma recapFiniteRHS_apply (ω : Ω) : recapFiniteRHS F hF Lrv hEnt α ω =
    (∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
      paperC3 F hF Lrv hEnt α c β ω *
        (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
          paperC4 F hF Lrv hEnt α c γ ω * paperR F hF Lrv hEnt α c γ ω) *
        (∏ k ∈ Finset.Icc 1 c, ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
          paperC4 F hF Lrv hEnt α c γ ω * paperQ F hF Lrv hEnt α k γ ω) *
        ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars, paperP F hF Lrv hEnt α c β x ω *
          ((c + 1 : ℝ≥0∞) + ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω)) +
      probLCond F hF Lrv hEnt (fun L ↦ neverSelEvent L) (fun _ ↦ initEvent α) ω *
        ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ neverSelEvent L) ω := by
  rw [recapFiniteRHS_def]

/-- Exact finite-case expectation sum `ℱ` from `eq:SplittingERAlphaWithLTE`. -/
def finiteCaseLHS : Ω → ℝ≥0∞ := fun ω ↦ ∑' c : ℕ,
  probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
    ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ firstSelEvent L c) ω
lemma finiteCaseLHS_def : finiteCaseLHS F hF Lrv hEnt α = fun ω ↦ ∑' c : ℕ,
    probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
      ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ firstSelEvent L c) ω := by
  ext ω; rw [finiteCaseLHS]
@[simp] lemma finiteCaseLHS_apply (ω : Ω) : finiteCaseLHS F hF Lrv hEnt α ω = ∑' c : ℕ,
    probLCond F hF Lrv hEnt (fun L ↦ firstSelEvent L c) (fun _ ↦ initEvent α) ω *
      ERLCond F hF Lrv hEnt (fun L ↦ initEvent α ∩ firstSelEvent L c) ω := by
  rw [finiteCaseLHS_def]

/-- Right-hand side of `recap:FiniteCaseDone`. -/
def recapFiniteCaseDoneRHS (ω : Ω) : ℝ≥0∞ :=
  ∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
    (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false), paperR F hF Lrv hEnt α c γ ω) *
    (∏ k ∈ Finset.Icc 1 c, ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
      paperQ F hF Lrv hEnt α k γ ω) *
    ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars,
      paperP F hF Lrv hEnt α c β x ω * ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω
lemma recapFiniteCaseDoneRHS_def : recapFiniteCaseDoneRHS F hF Lrv hEnt α = fun ω ↦
    ∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
      (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false), paperR F hF Lrv hEnt α c γ ω) *
      (∏ k ∈ Finset.Icc 1 c, ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
        paperQ F hF Lrv hEnt α k γ ω) *
      ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars, paperP F hF Lrv hEnt α c β x ω *
        ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω := by
  ext ω; rw [recapFiniteCaseDoneRHS]
@[simp] lemma recapFiniteCaseDoneRHS_apply (ω : Ω) : recapFiniteCaseDoneRHS F hF Lrv hEnt α ω =
    ∑' c : ℕ, ∑ β ∈ Finset.univ.filter (fun β ↦ evalCNF (Lrv ω) β = false),
      (∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false), paperR F hF Lrv hEnt α c γ ω) *
      (∏ k ∈ Finset.Icc 1 c, ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false),
        paperQ F hF Lrv hEnt α k γ ω) *
      ∑ x ∈ (unsatClauses (Lrv ω) β).biUnion clauseVars, paperP F hF Lrv hEnt α c β x ω *
        ERLCond F hF Lrv hEnt (fun _ ↦ initEvent (flipVar β x)) ω := by
  rw [recapFiniteCaseDoneRHS_def]

/-- Right-hand side of `recap:expectation_distribution`. -/
def recapExpectationDistributionRHS (ω : Ω) : ℝ≥0∞ :=
  recapFiniteCaseDoneRHS F hF Lrv hEnt α ω + ∑' i : ℕ, ∏ k ∈ Finset.Icc 1 i,
    ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false), paperQ F hF Lrv hEnt α k γ ω
lemma recapExpectationDistributionRHS_def : recapExpectationDistributionRHS F hF Lrv hEnt α =
    fun ω ↦ recapFiniteCaseDoneRHS F hF Lrv hEnt α ω + ∑' i : ℕ, ∏ k ∈ Finset.Icc 1 i,
      ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false), paperQ F hF Lrv hEnt α k γ ω := by
  ext ω; rw [recapExpectationDistributionRHS]
@[simp] lemma recapExpectationDistributionRHS_apply (ω : Ω) :
    recapExpectationDistributionRHS F hF Lrv hEnt α ω =
      recapFiniteCaseDoneRHS F hF Lrv hEnt α ω + ∑' i : ℕ, ∏ k ∈ Finset.Icc 1 i,
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ evalCNF F γ = false), paperQ F hF Lrv hEnt α k γ ω := by
  rw [recapExpectationDistributionRHS_def]

end PaperRHSDefinitions

section SharedTransitionHelpers

lemma srwaUniformPathLaw_init_inter (G : CNFFormula 2) (hG : SatisfiableCNF G)
    (α : Fin 2 → Bool) (E : Set (ℕ → SRWAState 2)) :
    srwaUniformPathLaw G hG (initEvent α ∩ E) = 4⁻¹ * srwaPathLaw G hG α E := by
  rw [← cond_mul_eq_inter (measurableSet_initEvent α), srwaUniformPathLaw_cond_initEvent,
    srwaUniformPathLaw_initEvent, mul_comm]; norm_num

lemma cond_eq_zero_of_inter_eq_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E B : Set α} (hBm : MeasurableSet B) (h0 : μ (B ∩ E) = 0) : μ[E | B] = 0 := by
  rw [ProbabilityTheory.cond_apply hBm, h0, mul_zero]

lemma enn_eq {a b : ℝ≥0∞} (h : a.toReal = b.toReal)
    (ha : a ≠ ⊤ := by finiteness) (hb : b ≠ ⊤ := by finiteness) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

lemma enn_add {a b c : ℝ≥0∞} (h : a.toReal + b.toReal = c.toReal)
    (ha : a ≠ ⊤ := by finiteness) (hb : b ≠ ⊤ := by finiteness)
    (hc : c ≠ ⊤ := by finiteness) : a + b = c :=
  enn_eq (by rw [ENNReal.toReal_add ha hb]; exact h) (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) hc

private lemma inv2_mul_inv2 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

lemma hF0_sat : SatisfiableCNF exampleBaseFormula := standing_nonvacuity.2.2.1
lemma hEnt_F0_Ly : EntailsSet exampleBaseFormula witnessLy :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.2.1
lemma hEnt_F0_Lxy : EntailsSet exampleBaseFormula witnessLxy :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.1
lemma hEnt_F0_L0 : EntailsSet exampleBaseFormula witnessLempty :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.2.2.2.1
lemma hDisj_F0_Ly : Disjoint exampleBaseFormula witnessLy := standing_nonvacuity.2.2.2.2.2.2.1
lemma hDisj_F0_Lxy : Disjoint exampleBaseFormula witnessLxy := standing_nonvacuity.2.2.2.2.2.2.2.1
lemma hDisj_F0_L0 : Disjoint exampleBaseFormula witnessLempty :=
  standing_nonvacuity.2.2.2.2.2.2.2.2.1
lemma hG1_sat : SatisfiableCNF (exampleBaseFormula ∪ witnessLy) :=
  satisfiableCNF_union_of_entailsSet hF0_sat hEnt_F0_Ly
lemma hG2_sat : SatisfiableCNF (exampleBaseFormula ∪ witnessLxy) :=
  satisfiableCNF_union_of_entailsSet hF0_sat hEnt_F0_Lxy

lemma fin2_assign_cases (β : Fin 2 → Bool) :
    β = assignTT ∨ β = assignTF ∨ β = assignFT ∨ β = assignFF := by
  have mk : ∀ {γ : Fin 2 → Bool}, β 0 = γ 0 → β 1 = γ 1 → β = γ := fun h0 h1 ↦
    funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
  cases h0 : β 0 <;> cases h1 : β 1
  · exact Or.inr (Or.inr (Or.inr (mk (by simp [h0]) (by simp [h1]))))
  · exact Or.inr (Or.inr (Or.inl (mk (by simp [h0]) (by simp [h1]))))
  · exact Or.inr (Or.inl (mk (by simp [h0]) (by simp [h1])))
  · exact Or.inl (mk (by simp [h0]) (by simp [h1]))

private lemma ne_of_val {α β : Fin 2 → Bool} (i : Fin 2) (h : α i ≠ β i) : α ≠ β :=
  fun e ↦ h (congrFun e i)
lemma ne_TT_TF : assignTT ≠ assignTF := ne_of_val 1 (by simp)
lemma ne_TT_FT : assignTT ≠ assignFT := ne_of_val 0 (by simp)
lemma ne_TT_FF : assignTT ≠ assignFF := ne_of_val 0 (by simp)
lemma ne_TF_FT : assignTF ≠ assignFT := ne_of_val 0 (by simp)
lemma ne_TF_FF : assignTF ≠ assignFF := ne_of_val 0 (by simp)
lemma ne_FT_FF : assignFT ≠ assignFF := ne_of_val 1 (by simp)

lemma flipVar_TF_0 : flipVar assignTF 0 = assignFF := by ext i; fin_cases i <;> simp
lemma flipVar_TF_1 : flipVar assignTF 1 = assignTT := by ext i; fin_cases i <;> simp
lemma flipVar_FT_0 : flipVar assignFT 0 = assignTT := by ext i; fin_cases i <;> simp
lemma flipVar_FT_1 : flipVar assignFT 1 = assignFF := by ext i; fin_cases i <;> simp
lemma flipVar_FF_0 : flipVar assignFF 0 = assignTF := by ext i; fin_cases i <;> simp
lemma flipVar_FF_1 : flipVar assignFF 1 = assignFT := by ext i; fin_cases i <;> simp

lemma evalCNF_F0_TT : evalCNF exampleBaseFormula assignTT = true := by
  rw [evalCNF_apply, exampleBaseFormula_def, assignTT_def]; decide
lemma evalCNF_F0_TF : evalCNF exampleBaseFormula assignTF = false := by
  rw [evalCNF_apply, exampleBaseFormula_def, assignTF_def]; decide
lemma evalCNF_F0_FT : evalCNF exampleBaseFormula assignFT = false := by
  rw [evalCNF_apply, exampleBaseFormula_def, assignFT_def]; decide
lemma evalCNF_F0_FF : evalCNF exampleBaseFormula assignFF = false := by
  rw [evalCNF_apply, exampleBaseFormula_def, assignFF_def]; decide
lemma evalCNF_G1_TT : evalCNF (exampleBaseFormula ∪ witnessLy) assignTT = true := by
  rw [evalCNF_union, evalCNF_F0_TT, evalCNF_apply, witnessLy_def, assignTT_def]; decide
lemma evalCNF_G1_TF : evalCNF (exampleBaseFormula ∪ witnessLy) assignTF = false := by
  rw [evalCNF_union, evalCNF_F0_TF]; rfl
lemma evalCNF_G1_FT : evalCNF (exampleBaseFormula ∪ witnessLy) assignFT = false := by
  rw [evalCNF_union, evalCNF_F0_FT]; rfl
lemma evalCNF_G1_FF : evalCNF (exampleBaseFormula ∪ witnessLy) assignFF = false := by
  rw [evalCNF_union, evalCNF_F0_FF]; rfl

lemma unsatClauses_F0_TF :
    unsatClauses exampleBaseFormula assignTF = {({⟨0, false⟩, ⟨1, true⟩} : Clause 2)} := by
  rw [unsatClauses_def, exampleBaseFormula_def, assignTF_def]; decide
lemma unsatClauses_F0_FT :
    unsatClauses exampleBaseFormula assignFT = {({⟨0, true⟩, ⟨1, false⟩} : Clause 2)} := by
  rw [unsatClauses_def, exampleBaseFormula_def, assignFT_def]; decide
lemma unsatClauses_F0_FF :
    unsatClauses exampleBaseFormula assignFF = {({⟨0, true⟩, ⟨1, true⟩} : Clause 2)} := by
  rw [unsatClauses_def, exampleBaseFormula_def, assignFF_def]; decide
lemma unsatClauses_G1_TF :
    unsatClauses (exampleBaseFormula ∪ witnessLy) assignTF =
      {({⟨0, false⟩, ⟨1, true⟩} : Clause 2), ({⟨1, true⟩} : Clause 2)} := by
  rw [unsatClauses_def, exampleBaseFormula_def, witnessLy_def, assignTF_def]; decide
lemma unsatClauses_G1_FT :
    unsatClauses (exampleBaseFormula ∪ witnessLy) assignFT =
      {({⟨0, true⟩, ⟨1, false⟩} : Clause 2)} := by
  rw [unsatClauses_def, exampleBaseFormula_def, witnessLy_def, assignFT_def]; decide
lemma unsatClauses_G1_FF :
    unsatClauses (exampleBaseFormula ∪ witnessLy) assignFF =
      {({⟨0, true⟩, ⟨1, true⟩} : Clause 2), ({⟨1, true⟩} : Clause 2)} := by
  rw [unsatClauses_def, exampleBaseFormula_def, witnessLy_def, assignFF_def]; decide

lemma filter_evalCNF_F0_false :
    (Finset.univ.filter fun γ : Fin 2 → Bool ↦ evalCNF exampleBaseFormula γ = false) =
      {assignTF, assignFT, assignFF} := by
  ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rcases fin2_assign_cases γ with rfl | rfl | rfl | rfl
  · simp only [evalCNF_F0_TT, Bool.true_eq_false, false_iff, not_or]
    exact ⟨ne_TT_TF, ne_TT_FT, ne_TT_FF⟩
  · simp only [evalCNF_F0_TF, true_or]
  · simp only [evalCNF_F0_FT, or_true, true_or]
  · simp only [evalCNF_F0_FF, or_true]

lemma evalCNF_Ly_vals :
    evalCNF witnessLy assignTT = true ∧ evalCNF witnessLy assignTF = false ∧
      evalCNF witnessLy assignFT = true ∧ evalCNF witnessLy assignFF = false := by
  simp only [evalCNF_apply, witnessLy_def, assignTT_def, assignFT_def, assignTF_def, assignFF_def]
  decide

lemma filter_evalCNF_Ly_false :
    (Finset.univ.filter fun β : Fin 2 → Bool ↦ evalCNF witnessLy β = false) =
      {assignTF, assignFF} := by
  ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rcases fin2_assign_cases β with rfl | rfl | rfl | rfl
  · simp only [evalCNF_Ly_vals, Bool.true_eq_false, false_iff, not_or]; exact ⟨ne_TT_TF, ne_TT_FF⟩
  · simp only [evalCNF_Ly_vals, true_or]
  · simp only [evalCNF_Ly_vals, Bool.true_eq_false, false_iff, not_or]
    exact ⟨ne_TF_FT.symm, ne_FT_FF⟩
  · simp only [evalCNF_Ly_vals, or_true]

/-- Markov-chain trajectory law of `SRWA` started from a deterministic state `s`. -/
def mcLaw {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G) (s : SRWAState n) :
    Measure (ℕ → SRWAState n) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) (srwaKernel G hG)

lemma mcLaw_init {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) :
    srwaPathLaw G hG α = mcLaw G hG ⟨α, none⟩ := by rw [srwaPathLaw_def, srwaInitLaw_def, mcLaw]

lemma probLCond_init_eq {n : ℕ} (F : CNFFormula n) (hF : SatisfiableCNF F)
    {Ω : Type*} (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω)) (α : Fin n → Bool)
    (E B : CNFFormula n → Set (ℕ → SRWAState n)) (ω : Ω) (hBm : MeasurableSet (B (Lrv ω))) :
    probLCond F hF Lrv hEnt E (fun L ↦ initEvent α ∩ B L) ω =
      (mcLaw (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
        ⟨α, none⟩)[E (Lrv ω) | B (Lrv ω)] := by
  rw [probLCond_apply, ← cond_cond_eq_cond_inter (measurableSet_initEvent α) hBm,
    srwaUniformPathLaw_cond_initEvent, srwaPathLaw_def, srwaInitLaw_def, mcLaw]

lemma probLCond_le_one {n : ℕ} (F : CNFFormula n) (hF : SatisfiableCNF F)
    {Ω : Type*} (Lrv : Ω → CNFFormula n) (hEnt : ∀ ω, EntailsSet F (Lrv ω))
    (E B : CNFFormula n → Set (ℕ → SRWAState n)) (ω : Ω) (hBm : MeasurableSet (B (Lrv ω))) :
    probLCond F hF Lrv hEnt E B ω ≤ 1 := by
  rw [probLCond_apply]
  let μ := srwaUniformPathLaw (F ∪ Lrv ω) (satisfiableCNF_union_of_entailsSet hF (hEnt ω))
  change μ[E (Lrv ω) | B (Lrv ω)] ≤ 1
  rw [ProbabilityTheory.cond_apply hBm]
  by_cases hB : μ (B (Lrv ω)) = 0
  · rw [le_antisymm ((measure_mono Set.inter_subset_left).trans hB.le) zero_le, mul_zero]
    exact zero_le_one
  · by_cases hBt : μ (B (Lrv ω)) = ⊤
    · rw [hBt, ENNReal.inv_top, zero_mul]; exact zero_le_one
    · rw [← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_le_of_le_mul (by simpa using measure_mono Set.inter_subset_left)

lemma mcLaw_evalCNF_true {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G)
    {s₀ : SRWAState n} (hsat : evalCNF G s₀.assign = true) :
    mcLaw G hG s₀ = Measure.dirac (consPath s₀ fun _ ↦ ⟨s₀.assign, none⟩) := by
  ext E hE; rw [← setLIntegral_one, ← lintegral_indicator hE, mcLaw,
    markovChainLaw_dirac_lintegral_unfold (srwaKernel G hG) s₀
      (Measurable.indicator measurable_const hE),
    Finset.sum_eq_single ⟨s₀.assign, none⟩ _ (fun hno ↦ (hno (Finset.mem_univ _)).elim)]
  · rw [srwaKernel_apply_singleton, srwaStepPMF_apply_of_evalCNF_true hG hsat,
      ite_eq_left_iff.mpr fun nh ↦ (nh rfl).elim, one_mul, ← srwaInitLaw_def, ← srwaPathLaw_def,
      srwaPathLaw_of_evalCNF_true G hG hsat, lintegral_dirac, Measure.dirac_apply' _ hE]; rfl
  · intro s₁ _ hne; rw [srwaKernel_apply_singleton, srwaStepPMF_apply_of_evalCNF_true hG hsat,
      ite_eq_right_iff.mpr fun hh ↦ (hne hh).elim, zero_mul]

lemma mcLaw_unfold_evalCNF_false {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G)
    {s₀ : SRWAState n} (hunsat : evalCNF G s₀.assign = false)
    {E : Set (ℕ → SRWAState n)} (hE : MeasurableSet E) :
    mcLaw G hG s₀ E = ((unsatClauses G s₀.assign).card : ℝ≥0∞)⁻¹ *
      ∑ K ∈ unsatClauses G s₀.assign, (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K,
        mcLaw G hG ⟨flipVar s₀.assign u.var, some K⟩ (consPath s₀ ⁻¹' E) := by
  rw [← setLIntegral_one, ← lintegral_indicator hE, mcLaw,
    markovChainLaw_dirac_lintegral_unfold (srwaKernel G hG) s₀
      (Measurable.indicator measurable_const hE)]
  let g : SRWAState n → ℝ≥0∞ := fun s₁ ↦
    ∫⁻ ω', E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (consPath s₀ ω') ∂(mcLaw G hG s₁)
  have hsum : (∑ s₁ : SRWAState n, srwaKernel G hG s₀ {s₁} * g s₁) =
      ∫⁻ s₁, g s₁ ∂(srwaStepPMF G hG s₀).toMeasure := by
    rw [lintegral_countable']; simp_rw [srwaKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ (hx (Finset.mem_univ x)).elim)]
    exact Finset.sum_congr rfl fun s₁ _ ↦ mul_comm _ _
  change (∑ s₁ : SRWAState n, srwaKernel G hG s₀ {s₁} * g s₁) = _
  rw [hsum, lintegral_srwaStepPMF_of_evalCNF_false hG hunsat]
  refine congrArg _ (Finset.sum_congr rfl fun K _ ↦
    congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_))
  change ∫⁻ ω', (consPath s₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω' ∂(mcLaw G hG _) = _
  rw [lintegral_indicator (measurable_consPath s₀ hE), setLIntegral_one]

/-- Predicate on path events invariant under modifying `(p 0).chosen`. -/
def IndepChosenZero {n : ℕ} (E : Set (ℕ → SRWAState n)) : Prop :=
  ∀ p₁ p₂ : ℕ → SRWAState n,
    (p₁ 0).assign = (p₂ 0).assign → (∀ t ≥ 1, p₁ t = p₂ t) → (p₁ ∈ E ↔ p₂ ∈ E)
lemma indepChosenZero_univ {n : ℕ} : IndepChosenZero (Set.univ : Set (ℕ → SRWAState n)) :=
  fun _ _ _ _ ↦ Iff.rfl
lemma indepChosenZero_inter {n : ℕ} {A B : Set (ℕ → SRWAState n)}
    (hA : IndepChosenZero A) (hB : IndepChosenZero B) : IndepChosenZero (A ∩ B) :=
  fun p₁ p₂ h0 h1 ↦ and_congr (hA p₁ p₂ h0 h1) (hB p₁ p₂ h0 h1)
lemma indepChosenZero_walkAt {n : ℕ} (t : ℕ) (γ : Fin n → Bool) :
    IndepChosenZero (walkAtEvent t γ) := fun p₁ p₂ h0 h1 ↦ by
  cases t with | zero => simp [h0] | succ t => simp [h1 (t + 1) (Nat.succ_pos t)]
lemma indepChosenZero_srwaFlips {n : ℕ} (G : CNFFormula n) (i : ℕ∞) :
    IndepChosenZero {p : ℕ → SRWAState n | srwaFlips G p = i} := fun p₁ p₂ h0 h1 ↦ by
  have heq : ∀ k : ℕ, (p₁ k).assign = (p₂ k).assign := fun k ↦ by
    cases k with | zero => exact h0 | succ k => rw [h1 (k + 1) (Nat.succ_pos k)]
  simp only [Set.mem_ofPred_eq, srwaFlips_def]; simp_rw [heq]

/-- Event that no clause from `L` is selected in iterations `1..m`. -/
def noSelUpTo {n : ℕ} (L : CNFFormula n) (m : ℕ) : Set (ℕ → SRWAState n) :=
  ⋂ j ∈ Finset.Icc 1 m, {p | selInd L j p = 0}
lemma noSelUpTo_def {n : ℕ} (L : CNFFormula n) (m : ℕ) :
    noSelUpTo L m = ⋂ j ∈ Finset.Icc 1 m, {p | selInd L j p = 0} := by
  unfold noSelUpTo; rfl
lemma noSelUpTo_zero {n : ℕ} (L : CNFFormula n) : noSelUpTo L 0 = Set.univ := by
  ext p; simp [noSelUpTo]
lemma measurableSet_noSelUpTo {n : ℕ} (L : CNFFormula n) (m : ℕ) :
    MeasurableSet (noSelUpTo L m) :=
  Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_selInd_eq L j 0
lemma indepChosenZero_noSelUpTo {n : ℕ} (L : CNFFormula n) (m : ℕ) :
    IndepChosenZero (noSelUpTo L m) := fun p₁ p₂ _ h1 ↦ by
  simp only [noSelUpTo, Set.mem_iInter, Set.mem_ofPred_eq, selInd_apply]
  exact forall₂_congr fun j hj ↦ by rw [h1 j (Finset.mem_Icc.mp hj).1]

lemma mcLaw_chosen_congr {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G)
    (β : Fin n → Bool) (K : Clause n) {E : Set (ℕ → SRWAState n)}
    (hE : MeasurableSet E) (hInd : IndepChosenZero E) :
    mcLaw G hG ⟨β, some K⟩ E = mcLaw G hG ⟨β, none⟩ E := by
  by_cases hsat : evalCNF G β = true
  · rw [mcLaw_evalCNF_true G hG hsat, mcLaw_evalCNF_true G hG hsat,
      Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE]
    have hiff : consPath (⟨β, some K⟩ : SRWAState n) (fun _ ↦ ⟨β, none⟩) ∈ E ↔
        consPath (⟨β, none⟩ : SRWAState n) (fun _ ↦ ⟨β, none⟩) ∈ E :=
      hInd _ _ (by simp) fun t ht ↦ by cases t with | zero => omega | succ t => simp
    by_cases hmem : consPath (⟨β, some K⟩ : SRWAState n) (fun _ ↦ ⟨β, none⟩) ∈ E
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]; simp
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (hiff.not.mp hmem)]
  · have hunsat : evalCNF G β = false := Bool.eq_false_iff.mpr hsat
    rw [mcLaw_unfold_evalCNF_false G hG hunsat hE, mcLaw_unfold_evalCNF_false G hG hunsat hE]
    have hpre : consPath (⟨β, some K⟩ : SRWAState n) ⁻¹' E =
        consPath (⟨β, none⟩ : SRWAState n) ⁻¹' E := by
      ext p'; exact hInd _ _ (by simp) fun t ht ↦ by cases t with | zero => omega | succ t => simp
    rw [hpre]

lemma mcLaw_preimage_sel1_eq_zero {n : ℕ} (G L : CNFFormula n) (hG : SatisfiableCNF G)
    (s₀ : SRWAState n) (β : Fin n → Bool) {K : Clause n} (hK : K ∈ L)
    {S : Set (ℕ → SRWAState n)} (hsub : S ⊆ {p | selInd L 1 p = 0}) :
    mcLaw G hG ⟨β, some K⟩ (consPath s₀ ⁻¹' S) = 0 := by
  refine measure_mono_null ?_
    (ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (srwaKernel G hG) _))
  intro p' hp' h0; have h1 := hsub hp'
  rw [Set.mem_ofPred_eq, selInd_apply, consPath_succ, h0] at h1; simp [hK] at h1

lemma mcLaw_preimage_noSel_succ {n : ℕ} (G L : CNFFormula n) (hG : SatisfiableCNF G)
    (s₀ : SRWAState n) (β : Fin n → Bool) {K : Clause n} (hK : K ∉ L) (m : ℕ)
    (S : Set (ℕ → SRWAState n)) :
    (consPath s₀ ⁻¹' (noSelUpTo L (m + 1) ∩ S) : Set (ℕ → SRWAState n))
      =ᵐ[mcLaw G hG ⟨β, some K⟩] noSelUpTo L m ∩ (consPath s₀ ⁻¹' S) := by
  filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (srwaKernel G hG)
    ⟨β, some K⟩] with p' hp'
  simp only [Set.mem_preimage, Set.mem_inter_iff, noSelUpTo, Set.mem_iInter, Set.mem_ofPred_eq,
    selInd_apply]
  refine and_congr_left fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have h1 := h (j + 1) (Finset.mem_Icc.mpr ⟨by omega,
      by have := (Finset.mem_Icc.mp hj).2; omega⟩)
    rwa [consPath_succ] at h1
  · have hj' := Finset.mem_Icc.mp hj
    rcases Nat.eq_or_lt_of_le hj'.1 with rfl | _
    · rw [consPath_succ, hp']; simp [hK]
    · have hcon := h (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      conv_lhs => rw [← Nat.sub_add_cancel hj'.1, consPath_succ]; exact hcon

lemma preimage_srwaFlips_succ {n : ℕ} (G : CNFFormula n) {s₀ : SRWAState n}
    (hunsat : evalCNF G s₀.assign = false) (i : ℕ) :
    consPath s₀ ⁻¹' {p : ℕ → SRWAState n | srwaFlips G p = ((i + 1 : ℕ) : ℕ∞)} =
      {p : ℕ → SRWAState n | srwaFlips G p = (i : ℕ∞)} := by
  ext p'; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
    srwaFlips_consPath_of_evalCNF_false hunsat]
  cases srwaFlips G p' with
  | top => rw [add_top]; exact ⟨fun h ↦ absurd h (ENat.top_ne_natCast _),
      fun h ↦ absurd h (ENat.top_ne_natCast _)⟩
  | coe m => norm_cast; omega

lemma preimage_walkAt_succ {n : ℕ} (s₀ : SRWAState n) (t : ℕ) (γ : Fin n → Bool) :
    consPath s₀ ⁻¹' walkAtEvent (t + 1) γ = walkAtEvent t γ := by ext p'; simp

lemma srwaPathLaw_step_pair {G : CNFFormula 2} (hG : SatisfiableCNF G)
    {α β₀ β₁ : Fin 2 → Bool} {K : Clause 2} {u₀ u₁ : Literal 2}
    (hunsat : evalCNF G α = false) (hU : unsatClauses G α = {K}) (hK : K.card = 2)
    (hpair : K = {u₀, u₁}) (hne : u₀ ≠ u₁) (hf0 : flipVar α u₀.var = β₀)
    (hf1 : flipVar α u₁.var = β₁) {E E' : Set (ℕ → SRWAState 2)} (hE : MeasurableSet E)
    (hE' : MeasurableSet E') (hInd : IndepChosenZero E') (hpre : consPath ⟨α, none⟩ ⁻¹' E = E') :
    srwaPathLaw G hG α E = 2⁻¹ * srwaPathLaw G hG β₀ E' + 2⁻¹ * srwaPathLaw G hG β₁ E' := by
  rw [mcLaw_init, mcLaw_unfold_evalCNF_false G hG hunsat hE, hU, Finset.card_singleton,
    Finset.sum_singleton, hK, hpair, Finset.sum_pair hne]
  simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, hpre, hf0, hf1]
  rw [mcLaw_chosen_congr G hG β₀ _ hE' hInd, mcLaw_chosen_congr G hG β₁ _ hE' hInd,
    ← mcLaw_init, ← mcLaw_init, mul_add]

private lemma srwaPathLaw_step_G1_noSel_pair {α β₀ β₁ : Fin 2 → Bool} {K : Clause 2}
    {u₀ u₁ : Literal 2} (hunsat : evalCNF (exampleBaseFormula ∪ witnessLy) α = false)
    (hU : unsatClauses (exampleBaseFormula ∪ witnessLy) α = {K, ({⟨1, true⟩} : Clause 2)})
    (hneK : K ≠ {⟨1, true⟩}) (hK : K.card = 2) (hpair : K = {u₀, u₁}) (hne : u₀ ≠ u₁)
    (hf0 : flipVar α u₀.var = β₀) (hf1 : flipVar α u₁.var = β₁) (hKL : K ∉ witnessLy) (m : ℕ)
    {E E' : Set (ℕ → SRWAState 2)} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hInd : IndepChosenZero E') (hpre : consPath ⟨α, none⟩ ⁻¹' E = E') :
    srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat α (noSelUpTo witnessLy (m + 1) ∩ E) =
      4⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat β₀
        (noSelUpTo witnessLy m ∩ E') +
      4⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat β₁
        (noSelUpTo witnessLy m ∩ E') := by
  let cly : Clause 2 := {⟨1, true⟩}
  have hcly : cly ∈ witnessLy := by rw [witnessLy_def]; decide
  have hKL' : ({u₀, u₁} : Clause 2) ∉ witnessLy := hpair ▸ hKL
  rw [mcLaw_init, mcLaw_unfold_evalCNF_false _ hG1_sat hunsat
      ((measurableSet_noSelUpTo witnessLy (m + 1)).inter hE),
    hU, Finset.card_pair hneK, Finset.sum_pair hneK, hK, show cly.card = 1 from by decide,
    hpair, Finset.sum_pair hne, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, hf0, hf1]
  have h0 : mcLaw (exampleBaseFormula ∪ witnessLy) hG1_sat
      ⟨flipVar α (⟨1, true⟩ : Literal 2).var, some cly⟩
      (consPath ⟨α, none⟩ ⁻¹' (noSelUpTo witnessLy (m + 1) ∩ E)) = 0 :=
    mcLaw_preimage_sel1_eq_zero _ witnessLy hG1_sat _ _ hcly fun _ ⟨hp, _⟩ ↦
      Set.mem_iInter₂.mp hp 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩)
  rw [h0, add_zero, mul_add, mul_add, ← mul_assoc, ← mul_assoc, inv2_mul_inv2,
    measure_congr (mcLaw_preimage_noSel_succ _ witnessLy hG1_sat _ β₀ hKL' m E),
    measure_congr (mcLaw_preimage_noSel_succ _ witnessLy hG1_sat _ β₁ hKL' m E), hpre,
    mcLaw_chosen_congr _ hG1_sat β₀ _ ((measurableSet_noSelUpTo witnessLy m).inter hE')
      (indepChosenZero_inter (indepChosenZero_noSelUpTo witnessLy m) hInd),
    mcLaw_chosen_congr _ hG1_sat β₁ _ ((measurableSet_noSelUpTo witnessLy m).inter hE')
      (indepChosenZero_inter (indepChosenZero_noSelUpTo witnessLy m) hInd),
    ← mcLaw_init, ← mcLaw_init]

lemma srwaPathLaw_step_G1_noSel_TF (m : ℕ) {E E' : Set (ℕ → SRWAState 2)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (hInd : IndepChosenZero E')
    (hpre : consPath ⟨assignTF, none⟩ ⁻¹' E = E') :
    srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignTF
        (noSelUpTo witnessLy (m + 1) ∩ E) =
      4⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignFF
        (noSelUpTo witnessLy m ∩ E') +
      4⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignTT
        (noSelUpTo witnessLy m ∩ E') :=
  srwaPathLaw_step_G1_noSel_pair evalCNF_G1_TF unsatClauses_G1_TF (by decide) (by decide) rfl
    (by decide) flipVar_TF_0 flipVar_TF_1 (by rw [witnessLy_def]; decide) m hE hE' hInd hpre

lemma srwaPathLaw_step_G1_noSel_FT (m : ℕ) {E E' : Set (ℕ → SRWAState 2)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (hInd : IndepChosenZero E')
    (hpre : consPath ⟨assignFT, none⟩ ⁻¹' E = E') :
    srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignFT
        (noSelUpTo witnessLy (m + 1) ∩ E) =
      2⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignTT
        (noSelUpTo witnessLy m ∩ E') +
      2⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignFF
        (noSelUpTo witnessLy m ∩ E') := by
  let cl01 : Clause 2 := {⟨0, true⟩, ⟨1, false⟩}
  have hcl01 : cl01 ∉ witnessLy := by rw [witnessLy_def]; decide
  rw [mcLaw_init, mcLaw_unfold_evalCNF_false _ hG1_sat evalCNF_G1_FT
      ((measurableSet_noSelUpTo witnessLy (m + 1)).inter hE),
    unsatClauses_G1_FT, Finset.card_singleton, Finset.sum_singleton, show cl01.card = 2 by decide,
    Finset.sum_pair (by decide : (⟨0, true⟩ : Literal 2) ≠ ⟨1, false⟩)]
  simp only [Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, flipVar_FT_0, flipVar_FT_1, mul_add]
  rw [measure_congr (mcLaw_preimage_noSel_succ _ witnessLy hG1_sat _ assignTT hcl01 m E),
    measure_congr (mcLaw_preimage_noSel_succ _ witnessLy hG1_sat _ assignFF hcl01 m E), hpre,
    mcLaw_chosen_congr _ hG1_sat assignTT cl01 ((measurableSet_noSelUpTo witnessLy m).inter hE')
      (indepChosenZero_inter (indepChosenZero_noSelUpTo witnessLy m) hInd),
    mcLaw_chosen_congr _ hG1_sat assignFF cl01 ((measurableSet_noSelUpTo witnessLy m).inter hE')
      (indepChosenZero_inter (indepChosenZero_noSelUpTo witnessLy m) hInd),
    ← mcLaw_init, ← mcLaw_init]

lemma srwaPathLaw_step_G1_noSel_FF (m : ℕ) {E E' : Set (ℕ → SRWAState 2)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (hInd : IndepChosenZero E')
    (hpre : consPath ⟨assignFF, none⟩ ⁻¹' E = E') :
    srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignFF
        (noSelUpTo witnessLy (m + 1) ∩ E) =
      4⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignTF
        (noSelUpTo witnessLy m ∩ E') +
      4⁻¹ * srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignFT
        (noSelUpTo witnessLy m ∩ E') :=
  srwaPathLaw_step_G1_noSel_pair evalCNF_G1_FF unsatClauses_G1_FF (by decide) (by decide) rfl
    (by decide) flipVar_FF_0 flipVar_FF_1 (by rw [witnessLy_def]; decide) m hE hE' hInd hpre

lemma mcLaw_walkAt_next_eq {n : ℕ} (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α γ : Fin n → Bool) (t : ℕ) (S : Set (SRWAState n))
    (hpos : srwaPathLaw G hG α (walkAtEvent t γ) ≠ 0) :
    (mcLaw G hG ⟨α, none⟩)[{p | p (t + 1) ∈ S} | walkAtEvent t γ] =
      srwaKernel G hG ⟨γ, none⟩ S := by
  rw [ProbabilityTheory.cond_apply (measurableSet_walkAtEvent t γ)]
  have hpre : walkAtEvent t γ = TauCeti.Probability.prefixProj (SRWAState n) (t + 1) ⁻¹'
      {w | (w (Fin.last t)).assign = γ} := by ext p; simp [TauCeti.Probability.prefixProj_apply]
  rw [← mcLaw_init, hpre, srwaPathLaw_prefix_inter_next_eq_mul G hG α γ t (fun _ hw ↦ hw) S,
    ← hpre, ENNReal.inv_mul_cancel_left hpos (measure_ne_top _ _)]

lemma paperQ_eq_div {n : ℕ} (F L : CNFFormula n) (hF : SatisfiableCNF F)
    (hEnt : EntailsSet F L) (hdisj : Disjoint F L) (α γ : Fin n → Bool)
    (hγ : evalCNF (F ∪ L) γ = false) {k : ℕ} (hk : 1 ≤ k)
    (hpos : srwaPathLaw (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) α
      (walkAtEvent (k - 1) γ) ≠ 0) :
    paperQ F hF (fun _ : Unit ↦ L) (fun _ ↦ hEnt) α k γ () =
      ((unsatClauses F γ).card : ℝ≥0∞) / ((unsatClauses (F ∪ L) γ).card : ℝ≥0∞) := by
  let hFL := satisfiableCNF_union_of_entailsSet hF hEnt
  rw [paperQ_apply, probLCond_init_eq F hF (fun _ ↦ L) (fun _ ↦ hEnt) α _
      (fun _ ↦ walkAtEvent (k - 1) γ) () (measurableSet_walkAtEvent (k - 1) γ)]
  have hsel : {p : ℕ → SRWAState n | selInd L k p = 0} =
      {p | p ((k - 1) + 1) ∈ {s : SRWAState n | ¬∃ K ∈ L, s.chosen = some K}} := by
    ext p; rw [Nat.sub_add_cancel hk, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      selInd_apply, ite_eq_right_iff]; simp
  rw [hsel, mcLaw_walkAt_next_eq _ hFL α γ (k - 1) _ hpos,
    srwaKernel_chosen_notMem_union hFL hdisj (s := ⟨γ, none⟩) hγ]

lemma paperR_eq_div {n : ℕ} (F L : CNFFormula n) (hF : SatisfiableCNF F)
    (hEnt : EntailsSet F L) (hdisj : Disjoint F L) (α γ : Fin n → Bool)
    (hγ : evalCNF (F ∪ L) γ = false) (c : ℕ)
    (hpos : srwaPathLaw (F ∪ L) (satisfiableCNF_union_of_entailsSet hF hEnt) α
      (walkAtEvent c γ) ≠ 0) :
    paperR F hF (fun _ : Unit ↦ L) (fun _ ↦ hEnt) α c γ () =
      ((unsatClauses L γ).card : ℝ≥0∞) / ((unsatClauses (F ∪ L) γ).card : ℝ≥0∞) := by
  let hFL := satisfiableCNF_union_of_entailsSet hF hEnt
  rw [paperR_apply, probLCond_init_eq F hF (fun _ ↦ L) (fun _ ↦ hEnt) α _
      (fun _ ↦ walkAtEvent c γ) () (measurableSet_walkAtEvent c γ)]
  have hsel : {p : ℕ → SRWAState n | selInd L (c + 1) p = 1} =
      {p | p (c + 1) ∈ {s : SRWAState n | ∃ K ∈ L, s.chosen = some K}} := by
    ext p; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq, selInd_apply,
      ite_eq_left_iff]; simp
  rw [hsel, mcLaw_walkAt_next_eq _ hFL α γ c _ hpos,
    srwaKernel_chosen_mem_union hFL hdisj (s := ⟨γ, none⟩) hγ]

lemma srwaPathLaw_G1_TT_noSel (m : ℕ) :
    srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat assignTT (noSelUpTo witnessLy m) = 1 := by
  rw [srwaPathLaw_of_evalCNF_true _ hG1_sat evalCNF_G1_TT,
    Measure.dirac_apply' _ (measurableSet_noSelUpTo witnessLy m)]
  have hmem : (fun _ : ℕ ↦ (⟨assignTT, none⟩ : SRWAState 2)) ∈ noSelUpTo witnessLy m := by
    rw [noSelUpTo_def]; exact Set.mem_iInter₂.mpr fun _ _ ↦ by simp [selInd_apply]
  rw [Set.indicator_of_mem hmem]; rfl

lemma srwaPathLaw_TT_flips_aux {G : CNFFormula 2} (hG : SatisfiableCNF G)
    (ht : evalCNF G assignTT = true) (S : Set (ℕ → SRWAState 2)) (hSm : MeasurableSet S)
    (hS : (fun _ : ℕ ↦ (⟨assignTT, none⟩ : SRWAState 2)) ∈ S) (i : ℕ) :
    srwaPathLaw G hG assignTT (S ∩ {p | srwaFlips G p = (i : ℕ∞)}) = if i = 0 then 1 else 0 := by
  rw [srwaPathLaw_of_evalCNF_true G hG ht,
    Measure.dirac_apply' _ (hSm.inter (measurableSet_srwaFlips_eq_coe G i))]
  have hfl0 : srwaFlips G (fun _ ↦ ⟨assignTT, none⟩) = 0 := srwaFlips_eq_zero_of_evalCNF_true ht
  by_cases hi : i = 0
  · subst hi
    have hmem : (fun _ : ℕ ↦ (⟨assignTT, none⟩ : SRWAState 2)) ∈
        S ∩ {p | srwaFlips G p = ((0 : ℕ) : ℕ∞)} := ⟨hS, by simpa using hfl0⟩
    rw [Set.indicator_of_mem hmem]; simp
  · have hnot : (fun _ : ℕ ↦ (⟨assignTT, none⟩ : SRWAState 2)) ∉
        S ∩ {p | srwaFlips G p = (i : ℕ∞)} := fun ⟨_, h⟩ ↦
      hi (Nat.cast_injective (R := ℕ∞) ((h : srwaFlips G _ = (i : ℕ∞)).symm.trans hfl0))
    rw [Set.indicator_of_notMem hnot]; simp [hi]

lemma srwaPathLaw_flips_zero_of_unsat {G : CNFFormula 2} (hG : SatisfiableCNF G)
    {β : Fin 2 → Bool} (hunsat : evalCNF G β = false) (S : Set (ℕ → SRWAState 2)) :
    srwaPathLaw G hG β (S ∩ {p | srwaFlips G p = (0 : ℕ∞)}) = 0 := by
  rw [srwaPathLaw_def, srwaInitLaw_def]
  refine measure_mono_null ?_
    (ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ _))
  intro p ⟨_, hp⟩ h0; have h0' := (srwaFlips_eq_coe_iff.mp hp).1
  rw [h0] at h0'; simp [hunsat] at h0'

lemma G1_noSel_vals :
    let μ := srwaPathLaw (exampleBaseFormula ∪ witnessLy) hG1_sat
    μ assignTF (noSelUpTo witnessLy 1) = 2⁻¹ ∧ μ assignFF (noSelUpTo witnessLy 1) = 2⁻¹ ∧
    μ assignFT (noSelUpTo witnessLy 1) = 1 ∧ μ assignTF (noSelUpTo witnessLy 2) = 3 / 8 ∧
    μ assignFF (noSelUpTo witnessLy 2) = 3 / 8 ∧ μ assignTF (noSelUpTo witnessLy 3) = 11 / 32 := by
  intro μ
  have stTF : ∀ m, μ assignTF (noSelUpTo witnessLy (m + 1)) =
      4⁻¹ * μ assignFF (noSelUpTo witnessLy m) + 4⁻¹ := fun m ↦ by
    rw [← Set.inter_univ (noSelUpTo witnessLy (m + 1)), srwaPathLaw_step_G1_noSel_TF m
      MeasurableSet.univ MeasurableSet.univ indepChosenZero_univ Set.preimage_univ,
      Set.inter_univ, srwaPathLaw_G1_TT_noSel, mul_one]
  have stFT : ∀ m, μ assignFT (noSelUpTo witnessLy (m + 1)) =
      2⁻¹ + 2⁻¹ * μ assignFF (noSelUpTo witnessLy m) := fun m ↦ by
    rw [← Set.inter_univ (noSelUpTo witnessLy (m + 1)), srwaPathLaw_step_G1_noSel_FT m
      MeasurableSet.univ MeasurableSet.univ indepChosenZero_univ Set.preimage_univ,
      Set.inter_univ, srwaPathLaw_G1_TT_noSel, mul_one]
  have stFF : ∀ m, μ assignFF (noSelUpTo witnessLy (m + 1)) =
      4⁻¹ * μ assignTF (noSelUpTo witnessLy m) +
        4⁻¹ * μ assignFT (noSelUpTo witnessLy m) := fun m ↦ by
    rw [← Set.inter_univ (noSelUpTo witnessLy (m + 1)), srwaPathLaw_step_G1_noSel_FF m
      MeasurableSet.univ MeasurableSet.univ indepChosenZero_univ Set.preimage_univ,
      Set.inter_univ]
  have hu : ∀ β, μ β (noSelUpTo witnessLy 0) = 1 := fun _ ↦ by rw [noSelUpTo_zero, measure_univ]
  have hTF1 : μ assignTF (noSelUpTo witnessLy 1) = 2⁻¹ := by
    rw [stTF 0, hu, mul_one]; exact enn_add (by simp; norm_num)
  have hFF1 : μ assignFF (noSelUpTo witnessLy 1) = 2⁻¹ := by
    rw [stFF 0, hu, hu, mul_one]; exact enn_add (by simp; norm_num)
  have hFT1 : μ assignFT (noSelUpTo witnessLy 1) = 1 := by
    rw [stFT 0, hu, mul_one]; exact enn_add (by simp; norm_num)
  have hTF2 : μ assignTF (noSelUpTo witnessLy 2) = 3 / 8 := by
    rw [stTF 1, hFF1]; exact enn_add (by simp [ENNReal.toReal_div]; norm_num)
  have hFF2 : μ assignFF (noSelUpTo witnessLy 2) = 3 / 8 := by
    rw [stFF 1, hTF1, hFT1]; exact enn_add (by simp [ENNReal.toReal_div]; norm_num)
  have hTF3 : μ assignTF (noSelUpTo witnessLy 3) = 11 / 32 := by
    rw [stTF 2, hFF2]; exact enn_add (by simp [ENNReal.toReal_div]; norm_num)
  exact ⟨hTF1, hFF1, hFT1, hTF2, hFF2, hTF3⟩

lemma paperC1_F0_even_odd (m : ℕ) :
    paperC1 exampleBaseFormula hF0_sat assignTF (2 * m) = 0 ∧
    paperC1 exampleBaseFormula hF0_sat assignFT (2 * m) = 0 ∧
    paperC1 exampleBaseFormula hF0_sat assignFF (2 * m) =
      (if m = 0 then 0 else (2 : ℝ≥0∞)⁻¹ ^ m) ∧
    paperC1 exampleBaseFormula hF0_sat assignTF (2 * m + 1) = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) ∧
    paperC1 exampleBaseFormula hF0_sat assignFT (2 * m + 1) = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) ∧
    paperC1 exampleBaseFormula hF0_sat assignFF (2 * m + 1) = 0 := by
  have hm := measurableSet_srwaFlips_eq_coe exampleBaseFormula
  have hInd : ∀ k : ℕ,
      IndepChosenZero {p : ℕ → SRWAState 2 | srwaFlips exampleBaseFormula p = (k : ℕ∞)} :=
    fun k ↦ indepChosenZero_srwaFlips exampleBaseFormula (k : ℕ∞)
  have hTT : ∀ k, paperC1 exampleBaseFormula hF0_sat assignTT k = if k = 0 then 1 else 0 :=
    fun k ↦ by
      rw [paperC1_apply, ← Set.univ_inter {p | srwaFlips exampleBaseFormula p = (k : ℕ∞)}]
      exact srwaPathLaw_TT_flips_aux hF0_sat evalCNF_F0_TT Set.univ MeasurableSet.univ
        (Set.mem_univ _) k
  have step_TF : ∀ k, paperC1 exampleBaseFormula hF0_sat assignTF (k + 1) =
      2⁻¹ * paperC1 exampleBaseFormula hF0_sat assignFF k +
        2⁻¹ * (if k = 0 then 1 else 0) := fun k ↦ by
    simp only [paperC1_apply]
    rw [srwaPathLaw_step_pair hF0_sat evalCNF_F0_TF unsatClauses_F0_TF (by decide) rfl
      (by decide) flipVar_TF_0 flipVar_TF_1 (hm (k + 1)) (hm k) (hInd k)
      (preimage_srwaFlips_succ exampleBaseFormula evalCNF_F0_TF k),
      ← paperC1_apply, ← paperC1_apply, hTT]
  have step_FT : ∀ k, paperC1 exampleBaseFormula hF0_sat assignFT (k + 1) =
      2⁻¹ * (if k = 0 then 1 else 0) +
        2⁻¹ * paperC1 exampleBaseFormula hF0_sat assignFF k := fun k ↦ by
    simp only [paperC1_apply]
    rw [srwaPathLaw_step_pair hF0_sat evalCNF_F0_FT unsatClauses_F0_FT (by decide) rfl
      (by decide) flipVar_FT_0 flipVar_FT_1 (hm (k + 1)) (hm k) (hInd k)
      (preimage_srwaFlips_succ exampleBaseFormula evalCNF_F0_FT k),
      ← paperC1_apply, ← paperC1_apply, hTT]
  have step_FF : ∀ k, paperC1 exampleBaseFormula hF0_sat assignFF (k + 1) =
      2⁻¹ * paperC1 exampleBaseFormula hF0_sat assignTF k +
        2⁻¹ * paperC1 exampleBaseFormula hF0_sat assignFT k := fun k ↦ by
    simp only [paperC1_apply]
    rw [srwaPathLaw_step_pair hF0_sat evalCNF_F0_FF unsatClauses_F0_FF (by decide) rfl
      (by decide) flipVar_FF_0 flipVar_FF_1 (hm (k + 1)) (hm k) (hInd k)
      (preimage_srwaFlips_succ exampleBaseFormula evalCNF_F0_FF k),
      ← paperC1_apply, ← paperC1_apply]
  induction m with
  | zero =>
    have h0 : ∀ {β}, evalCNF exampleBaseFormula β = false →
        paperC1 exampleBaseFormula hF0_sat β 0 = 0 := fun h ↦ by
      rw [paperC1_apply, ← Set.univ_inter {p | srwaFlips exampleBaseFormula p = ((0 : ℕ) : ℕ∞)}]
      exact srwaPathLaw_flips_zero_of_unsat hF0_sat h Set.univ
    have hTF0 := h0 evalCNF_F0_TF; have hFT0 := h0 evalCNF_F0_FT; have hFF0 := h0 evalCNF_F0_FF
    exact ⟨hTF0, hFT0, by simp only [Nat.mul_zero, ↓reduceIte]; exact hFF0,
      by rw [step_TF 0, hFF0]; simp, by rw [step_FT 0, hFF0]; simp,
      by rw [step_FF 0, hTF0, hFT0]; simp⟩
  | succ m ih =>
    rcases ih with ⟨_, _, _, hTFo, hFTo, hFFo⟩
    have hTF2 : paperC1 exampleBaseFormula hF0_sat assignTF (2 * (m + 1)) = 0 := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, step_TF, hFFo]; simp
    have hFT2 : paperC1 exampleBaseFormula hF0_sat assignFT (2 * (m + 1)) = 0 := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, step_FT, hFFo]; simp
    have hFF2 : paperC1 exampleBaseFormula hF0_sat assignFF (2 * (m + 1)) =
        (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, step_FF, hTFo, hFTo, ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]
    have hTF3 : paperC1 exampleBaseFormula hF0_sat assignTF (2 * (m + 1) + 1) =
        (2 : ℝ≥0∞)⁻¹ ^ (m + 2) := by
      rw [step_TF, hFF2, ite_eq_right_iff.mpr (by omega), mul_zero, add_zero, ← pow_succ']
    have hFT3 : paperC1 exampleBaseFormula hF0_sat assignFT (2 * (m + 1) + 1) =
        (2 : ℝ≥0∞)⁻¹ ^ (m + 2) := by
      rw [step_FT, hFF2, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add, ← pow_succ']
    have hFF3 : paperC1 exampleBaseFormula hF0_sat assignFF (2 * (m + 1) + 1) = 0 := by
      rw [step_FF, hTF2, hFT2]; simp
    exact ⟨hTF2, hFT2, by rw [ite_eq_right_iff.mpr (by omega)]; exact hFF2, hTF3, hFT3, hFF3⟩

end SharedTransitionHelpers

end Papers.arxiv_2210_13159
