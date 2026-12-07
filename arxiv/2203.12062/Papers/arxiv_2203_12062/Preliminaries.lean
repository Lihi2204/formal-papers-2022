module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity

/-!
# Preliminaries: Value-at-Risk, CVaR, Total Variation Ambiguity, and LP Reformulation

This module formalizes the risk-measure and ambiguity-set preliminaries from Section 2
(`Preliminaries`, `Conditional Value-at-Risk`, `Total Variation Distance`) and Appendix D of
Dixit, Ahmadi, and Burdick (`arXiv:2203.12062v3`) on top of
`PaperLib.Probability.Decision.TotalVariationAmbiguity` and
`PaperLib.Probability.Decision.RiskMeasure`.

## Main declarations

* `Papers.arxiv_2203_12062.varAtLevel`, `Papers.arxiv_2203_12062.cvarAtLevel`,
  `Papers.arxiv_2203_12062.cvarTailRisk`, `Papers.arxiv_2203_12062.tvRiskAtLevel`,
  `Papers.arxiv_2203_12062.tvAmbiguityBall`, `Papers.arxiv_2203_12062.dualRiskEnvelope`,
  `Papers.arxiv_2203_12062.vectorRiskMeasure`, `Papers.arxiv_2203_12062.CVaRLPFeasible`,
  `Papers.arxiv_2203_12062.cvarLPObj`:
  finite-state Value-at-Risk, Conditional Value-at-Risk (in confidence-level and tail-risk
  parameterizations), total-variation risk functional, total-variation ambiguity ball, dual
  worst-case expectation envelope, componentwise vector risk evaluation, and the CVaR
  linear-programming feasibility predicate and objective.
* `Papers.arxiv_2203_12062.prob_le_zero_of_varAtLevel_nonpos`,
  `Papers.arxiv_2203_12062.prob_gt_zero_le_of_varAtLevel_nonpos`,
  `Papers.arxiv_2203_12062.varAtLevel_le_cvarAtLevel`,
  `Papers.arxiv_2203_12062.prob_le_zero_of_cvarAtLevel_nonpos`,
  `Papers.arxiv_2203_12062.prob_gt_zero_le_of_cvarTailRisk_nonpos`,
  `Papers.arxiv_2203_12062.prob_le_zero_of_cvarTailRisk_nonpos`:
  chance-constraint implications and quantile-to-CVaR upper bounds.
* `Papers.arxiv_2203_12062.isCoherentRiskMeasure_dualEnvelope`,
  `Papers.arxiv_2203_12062.isCoherentRiskMeasure_cvarAtLevel`,
  `Papers.arxiv_2203_12062.isCoherentRiskMeasure_cvarTailRisk`,
  `Papers.arxiv_2203_12062.cvarTailRisk_mono`,
  `Papers.arxiv_2203_12062.cvarTailRisk_const_add`,
  `Papers.arxiv_2203_12062.cvarTailRisk_const_mul`,
  `Papers.arxiv_2203_12062.cvarTailRisk_add_le`,
  `Papers.arxiv_2203_12062.cvarTailRisk_sum_le`:
  coherence and calculus of dual risk envelopes and Conditional Value-at-Risk.
* `Papers.arxiv_2203_12062.isCoherentRiskMeasure_tvRiskAtLevel`,
  `Papers.arxiv_2203_12062.convex_tvAmbiguityBall`,
  `Papers.arxiv_2203_12062.isClosed_tvAmbiguityBall`,
  `Papers.arxiv_2203_12062.tvRiskAtLevel_const_add`,
  `Papers.arxiv_2203_12062.tvRiskAtLevel_mono`,
  `Papers.arxiv_2203_12062.tvRiskAtLevel_const_mul`,
  `Papers.arxiv_2203_12062.tvRiskAtLevel_add_le`,
  `Papers.arxiv_2203_12062.tvRiskAtLevel_eq_sSup`,
  `Papers.arxiv_2203_12062.tvRiskAtLevel_eq_sup_add_cvar`:
  coherence, calculus, minimax ambiguity-ball representation, and CVaR-plus-supremum identity
  for total-variation risk.
* `Papers.arxiv_2203_12062.cvarAtLevel_eq_sInf_rockafellarUryasev`,
  `Papers.arxiv_2203_12062.isLeast_cvarLPObj`,
  `Papers.arxiv_2203_12062.isLeast_cvarTailRiskLPObj`,
  `Papers.arxiv_2203_12062.isLeast_supEpigraph`:
  Rockafellar-Uryasev variational formula, linear-programming representation and attainment for
  CVaR, and epigraph characterization of the worst-case scenario supremum.

## Source correspondence

* `arXiv:2203.12062v3`, Section 2 (`Preliminaries`, `Conditional Value-at-Risk`,
  `Total Variation Distance`) and Appendix D.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2203_12062

/-! ### Core definitions and `@[simp]` APIs -/

section Definitions

/-- Lower Value-at-Risk
$\mathrm{VaR}_{1-\alpha}(C) = \inf \{z \mid \mathbb{P}(C \le z) \ge \alpha\}$
of a cost random variable `C : Ω → ℝ` under `p : Ω → ℝ` at confidence level `α : ℝ`. -/
noncomputable def varAtLevel {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) : ℝ :=
  ProbabilityTheory.finVaR p α C

/-- Unfolding formula for `Papers.arxiv_2203_12062.varAtLevel`. -/
lemma varAtLevel_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    varAtLevel p α C = ProbabilityTheory.finVaR p α C := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.varAtLevel`. -/
@[simp, grind =]
lemma varAtLevel_apply {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    varAtLevel p α C = ProbabilityTheory.finVaR p α C := rfl

/-- Conditional Value-at-Risk $\mathrm{CVaR}_{1-\alpha}(C)$ of a cost random variable
`C : Ω → ℝ` under `p : Ω → ℝ` at confidence level `α : ℝ`. -/
noncomputable def cvarAtLevel {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) : ℝ :=
  ProbabilityTheory.finCVaR p α C

/-- Unfolding formula for `Papers.arxiv_2203_12062.cvarAtLevel`. -/
lemma cvarAtLevel_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    cvarAtLevel p α C = ProbabilityTheory.finCVaR p α C := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.cvarAtLevel`. -/
@[simp, grind =]
lemma cvarAtLevel_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    cvarAtLevel p α C = ProbabilityTheory.finCVaR p α C := rfl

/-- Tail-risk parameterized Conditional Value-at-Risk `cvarTailRisk p β C`, evaluating CVaR at
confidence level `1 - β` so that `cvarTailRisk p β C ≤ 0` bounds the exceedance probability
`∑ ω with 0 < C ω, p ω` by `β`. -/
noncomputable def cvarTailRisk {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (β : ℝ) (C : Ω → ℝ) : ℝ :=
  ProbabilityTheory.finCVaR p (1 - β) C

/-- Unfolding formula for `Papers.arxiv_2203_12062.cvarTailRisk`. -/
lemma cvarTailRisk_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (β : ℝ) (C : Ω → ℝ) :
    cvarTailRisk p β C = ProbabilityTheory.finCVaR p (1 - β) C := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.cvarTailRisk`. -/
@[simp, grind =]
lemma cvarTailRisk_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (β : ℝ) (C : Ω → ℝ) :
    cvarTailRisk p β C = ProbabilityTheory.finCVaR p (1 - β) C := rfl

/-- Total-variation distributionally robust risk functional `tvRiskAtLevel p α C` around nominal
distribution `p : Ω → ℝ` with total-variation radius `α : ℝ`. -/
noncomputable def tvRiskAtLevel {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) : ℝ :=
  ProbabilityTheory.tvRisk p α C

/-- Unfolding formula for `Papers.arxiv_2203_12062.tvRiskAtLevel`. -/
lemma tvRiskAtLevel_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    tvRiskAtLevel p α C = ProbabilityTheory.tvRisk p α C := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.tvRiskAtLevel`. -/
@[simp, grind =]
lemma tvRiskAtLevel_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    tvRiskAtLevel p α C = ProbabilityTheory.tvRisk p α C := rfl

/-- Total-variation ambiguity ball around nominal distribution `p : Ω → ℝ` of radius `α : ℝ`. -/
noncomputable def tvAmbiguityBall {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (α : ℝ) : Set (Ω → ℝ) :=
  ProbabilityTheory.tvAmbiguitySet p α

/-- Unfolding formula for `Papers.arxiv_2203_12062.tvAmbiguityBall`. -/
lemma tvAmbiguityBall_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) :
    tvAmbiguityBall p α = ProbabilityTheory.tvAmbiguitySet p α := rfl

/-- Membership characterization for `Papers.arxiv_2203_12062.tvAmbiguityBall`. -/
@[simp, grind =]
lemma mem_tvAmbiguityBall_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {α : ℝ} {q : Ω → ℝ} :
    q ∈ tvAmbiguityBall p α ↔
      ((∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1) ∧ ProbabilityTheory.finTvDist q p ≤ α :=
  Iff.rfl

/-- Dual worst-case expectation functional $\sup_{q \in \mathcal{Q}} \mathbb{E}_q[C]$ over a
finite-state ambiguity set `Q : Set (Ω → ℝ)`. -/
noncomputable def dualRiskEnvelope {Ω : Type*} [Fintype Ω]
    (Q : Set (Ω → ℝ)) (C : Ω → ℝ) : ℝ :=
  sSup ((fun q : Ω → ℝ ↦ ∑ ω : Ω, q ω * C ω) '' Q)

/-- Unfolding formula for `Papers.arxiv_2203_12062.dualRiskEnvelope`. -/
lemma dualRiskEnvelope_def {Ω : Type*} [Fintype Ω] (Q : Set (Ω → ℝ)) (C : Ω → ℝ) :
    dualRiskEnvelope Q C = sSup ((fun q : Ω → ℝ ↦ ∑ ω : Ω, q ω * C ω) '' Q) := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.dualRiskEnvelope`. -/
@[simp, grind =]
lemma dualRiskEnvelope_apply {Ω : Type*} [Fintype Ω] (Q : Set (Ω → ℝ)) (C : Ω → ℝ) :
    dualRiskEnvelope Q C = sSup ((fun q : Ω → ℝ ↦ ∑ ω : Ω, q ω * C ω) '' Q) := rfl

/-- Componentwise evaluation of a scalar risk functional `ρ : (Ω → ℝ) → ℝ` on a vector-valued
cost random variable `C : Ω → ι → ℝ`. -/
def vectorRiskMeasure {Ω ι : Type*} (ρ : (Ω → ℝ) → ℝ) (C : Ω → ι → ℝ) (i : ι) : ℝ :=
  ρ (fun ω ↦ C ω i)

/-- Unfolding formula for `Papers.arxiv_2203_12062.vectorRiskMeasure`. -/
lemma vectorRiskMeasure_def {Ω ι : Type*} (ρ : (Ω → ℝ) → ℝ) (C : Ω → ι → ℝ) (i : ι) :
    vectorRiskMeasure ρ C i = ρ (fun ω ↦ C ω i) := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.vectorRiskMeasure`. -/
@[simp, grind =]
lemma vectorRiskMeasure_apply {Ω ι : Type*} (ρ : (Ω → ℝ) → ℝ) (C : Ω → ι → ℝ) (i : ι) :
    vectorRiskMeasure ρ C i = ρ (fun ω ↦ C ω i) := rfl

/-- Linear-programming feasibility predicate for CVaR minimization: `s ω ≥ 0` and
`C ω ≤ s ω + z` for every scenario `ω : Ω`. -/
def CVaRLPFeasible {Ω : Type*} (C : Ω → ℝ) (z : ℝ) (s : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ s ω) ∧ (∀ ω, C ω ≤ s ω + z)

/-- Unfolding formula for `Papers.arxiv_2203_12062.CVaRLPFeasible`. -/
lemma cvarLPFeasible_def {Ω : Type*} (C : Ω → ℝ) (z : ℝ) (s : Ω → ℝ) :
    CVaRLPFeasible C z s = ((∀ ω, 0 ≤ s ω) ∧ (∀ ω, C ω ≤ s ω + z)) := rfl

/-- Equivalence characterization of `Papers.arxiv_2203_12062.CVaRLPFeasible`. -/
@[simp, grind =]
lemma cvarLPFeasible_iff {Ω : Type*} {C : Ω → ℝ} {z : ℝ} {s : Ω → ℝ} :
    CVaRLPFeasible C z s ↔ (∀ ω, 0 ≤ s ω) ∧ (∀ ω, C ω ≤ s ω + z) :=
  Iff.rfl

/-- Linear-programming objective `∑ ω, p ω * (z + s ω / (1 - α))` for computing CVaR at
confidence level `α : ℝ`. -/
noncomputable def cvarLPObj {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (α : ℝ) (z : ℝ) (s : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * (z + s ω / (1 - α))

/-- Unfolding formula for `Papers.arxiv_2203_12062.cvarLPObj`. -/
lemma cvarLPObj_def {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (α : ℝ) (z : ℝ) (s : Ω → ℝ) :
    cvarLPObj p α z s = ∑ ω : Ω, p ω * (z + s ω / (1 - α)) := rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.cvarLPObj`. -/
@[simp, grind =]
lemma cvarLPObj_apply {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (α : ℝ) (z : ℝ) (s : Ω → ℝ) :
    cvarLPObj p α z s = ∑ ω : Ω, p ω * (z + s ω / (1 - α)) := rfl

end Definitions

/-! ### Chance-constraint implications of Value-at-Risk and CVaR -/

section ChanceConstraintBounds

private lemma sum_indicator_le_zero_add_gt_zero {Ω : Type*} [Fintype Ω]
    (p C : Ω → ℝ) :
    (∑ ω : Ω, {ω | C ω ≤ 0}.indicator p ω) +
      (∑ ω : Ω, {ω | 0 < C ω}.indicator p ω) = ∑ ω : Ω, p ω := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases le_or_gt (C ω) 0 with hω | hω
  · simp [hω, not_lt.mpr hω]
  · simp [hω, not_le.mpr hω]

/-- If `varAtLevel p α C ≤ 0` for a probability distribution `p` and `α ≤ 1`, then the event
`{ω | C ω ≤ 0}` has nominal probability at least `α`. -/
theorem prob_le_zero_of_varAtLevel_nonpos {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ≤ 1) {C : Ω → ℝ}
    (hvar : varAtLevel p α C ≤ 0) :
    α ≤ ∑ ω : Ω, {ω | C ω ≤ 0}.indicator p ω := by
  rcases le_or_gt α 0 with hα0 | hα0
  · exact hα0.trans (Finset.sum_nonneg fun ω _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hp.nonneg _) ω)
  · rw [varAtLevel_apply] at hvar
    have hcdf := ProbabilityTheory.le_finCdf_finVaR hp ⟨hα0, hα⟩ C
    have hmono := ProbabilityTheory.finCdf_mono hp.nonneg C hvar
    rw [ProbabilityTheory.finCdf_apply] at hmono
    exact hcdf.trans hmono

/-- If `varAtLevel p α C ≤ 0` for a probability distribution `p` and `α ≤ 1`, then the exceedance
event `{ω | 0 < C ω}` has nominal probability at most `1 - α`. -/
theorem prob_gt_zero_le_of_varAtLevel_nonpos {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ≤ 1) {C : Ω → ℝ}
    (hvar : varAtLevel p α C ≤ 0) :
    (∑ ω : Ω, {ω | 0 < C ω}.indicator p ω) ≤ 1 - α := by
  have hle := prob_le_zero_of_varAtLevel_nonpos hp hα hvar
  have hsum := sum_indicator_le_zero_add_gt_zero p C
  rw [hp.sum_eq_one] at hsum
  linarith

/-- For `α ∈ (0, 1]` and a probability distribution `p` on a nonempty finite space `Ω`,
`varAtLevel p α C` is bounded above by `cvarAtLevel p α C`. -/
theorem varAtLevel_le_cvarAtLevel {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (C : Ω → ℝ) :
    varAtLevel p α C ≤ cvarAtLevel p α C := by
  rw [varAtLevel_apply, cvarAtLevel_apply]
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [ProbabilityTheory.finCVaR_of_one_le p le_rfl C]
    exact ProbabilityTheory.finVaR_le_sup' hp hα C
  · rw [ProbabilityTheory.finCVaR_of_mem_Ioo p ⟨hα.1, hα1⟩ C]
    have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα1).le
    have hsum : 0 ≤ ∑ ω : Ω, p ω * max (C ω - ProbabilityTheory.finVaR p α C) 0 :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp.nonneg ω) (le_max_right _ _)
    exact le_add_of_nonneg_right (mul_nonneg h1α hsum)

/-- If `cvarAtLevel p α C ≤ 0` for a probability distribution `p` and `α ≤ 1`, then the event
`{ω | C ω ≤ 0}` has nominal probability at least `α`. -/
theorem prob_le_zero_of_cvarAtLevel_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ≤ 1)
    {C : Ω → ℝ} (hcvar : cvarAtLevel p α C ≤ 0) :
    α ≤ ∑ ω : Ω, {ω | C ω ≤ 0}.indicator p ω := by
  rcases le_or_gt α 0 with hα0 | hα0
  · exact hα0.trans (Finset.sum_nonneg fun ω _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hp.nonneg _) ω)
  · exact prob_le_zero_of_varAtLevel_nonpos hp hα
      ((varAtLevel_le_cvarAtLevel hp ⟨hα0, hα⟩ C).trans hcvar)

/-- If `cvarTailRisk p β C ≤ 0` for a probability distribution `p` and `0 ≤ β`, then the event
`{ω | C ω ≤ 0}` has nominal probability at least `1 - β`. -/
theorem prob_le_zero_of_cvarTailRisk_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : 0 ≤ β)
    {C : Ω → ℝ} (hcvar : cvarTailRisk p β C ≤ 0) :
    1 - β ≤ ∑ ω : Ω, {ω | C ω ≤ 0}.indicator p ω := by
  rw [cvarTailRisk_apply, ← cvarAtLevel_apply] at hcvar
  exact prob_le_zero_of_cvarAtLevel_nonpos hp (sub_le_self 1 hβ) hcvar

/-- If `cvarTailRisk p β C ≤ 0` for a probability distribution `p` and `0 ≤ β`, then the
exceedance event `{ω | 0 < C ω}` has nominal probability at most `β`. -/
theorem prob_gt_zero_le_of_cvarTailRisk_nonpos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : 0 ≤ β)
    {C : Ω → ℝ} (hcvar : cvarTailRisk p β C ≤ 0) :
    (∑ ω : Ω, {ω | 0 < C ω}.indicator p ω) ≤ β := by
  have hle := prob_le_zero_of_cvarTailRisk_nonpos hp hβ hcvar
  have hsum := sum_indicator_le_zero_add_gt_zero p C
  rw [hp.sum_eq_one] at hsum
  linarith

end ChanceConstraintBounds

/-! ### Coherence and calculus of dual risk envelopes and Conditional Value-at-Risk -/

section CVaRCoherence

/-- For any nonempty set `Q : Set (Ω → ℝ)` of probability distributions on a finite space `Ω`,
the worst-case expectation `dualRiskEnvelope Q` is a coherent risk measure relative to `1`. -/
theorem isCoherentRiskMeasure_dualEnvelope {Ω : Type*} [Fintype Ω]
    {Q : Set (Ω → ℝ)} (hQ_ne : Q.Nonempty)
    (hQ_prob : ∀ q ∈ Q, ProbabilityTheory.IsProbDist q) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω → ℝ) (dualRiskEnvelope Q) := by
  have hbdd : ∀ C : Ω → ℝ, BddAbove ((fun q : Ω → ℝ ↦ ∑ ω : Ω, q ω * C ω) '' Q) := by
    intro C
    refine ⟨∑ ω : Ω, |C ω|, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hq_nn : 0 ≤ q ω := (hQ_prob q hq).nonneg ω
    have hq_le : q ω ≤ 1 := by
      have hsingle :=
        Finset.single_le_sum (fun ω' _ ↦ (hQ_prob q hq).nonneg ω') (Finset.mem_univ ω)
      exact hsingle.trans_eq (hQ_prob q hq).sum_eq_one
    calc q ω * C ω
        ≤ q ω * |C ω| := mul_le_mul_of_nonneg_left (le_abs_self (C ω)) hq_nn
      _ ≤ 1 * |C ω| := mul_le_mul_of_nonneg_right hq_le (abs_nonneg (C ω))
      _ = |C ω| := one_mul (|C ω|)
  have hne : ∀ C : Ω → ℝ, ((fun q : Ω → ℝ ↦ ∑ ω : Ω, q ω * C ω) '' Q).Nonempty :=
    fun C ↦ hQ_ne.image _
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun C₁ C₂ hC ↦ ?_, fun C c ↦ ?_⟩, fun a ha C ↦ ?_, fun C₁ C₂ ↦ ?_⟩
  · simp only [dualRiskEnvelope_apply]
    refine csSup_le (hne C₁) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (Finset.sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (hC ω) ((hQ_prob q hq).nonneg ω)).trans
      (le_csSup (hbdd C₂) ⟨q, hq, rfl⟩)
  · simp only [dualRiskEnvelope_apply]
    have hshift : ∀ q ∈ Q,
        ∑ ω : Ω, q ω * (C + c • (1 : Ω → ℝ)) ω = (∑ ω : Ω, q ω * C ω) + c := by
      intro q hq
      simp_rw [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, (hQ_prob q hq).sum_eq_one, one_mul]
    refine le_antisymm (csSup_le (hne _) ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      dsimp only
      rw [hshift q hq]
      exact add_le_add_left (le_csSup (hbdd C) ⟨q, hq, rfl⟩) c
    · rw [← le_sub_iff_add_le]
      refine csSup_le (hne C) ?_
      rintro _ ⟨q, hq, rfl⟩
      dsimp only
      rw [le_sub_iff_add_le, ← hshift q hq]
      exact le_csSup (hbdd _) ⟨q, hq, rfl⟩
  · simp only [dualRiskEnvelope_apply]
    have hmul : ∀ q ∈ Q, ∑ ω : Ω, q ω * (a • C) ω = a * ∑ ω : Ω, q ω * C ω := by
      intro q _
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    refine le_antisymm (csSup_le (hne _) ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      dsimp only
      rw [hmul q hq]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd C) ⟨q, hq, rfl⟩) ha
    · rcases ha.eq_or_lt with rfl | ha_pos
      · obtain ⟨q₀, hq₀⟩ := hQ_ne
        have hzero : (0 : ℝ) • C = 0 := zero_smul ℝ C
        rw [zero_mul, hzero]
        have h0 : (0 : ℝ) = ∑ ω : Ω, q₀ ω * (0 : Ω → ℝ) ω := by simp
        rw [h0]
        exact le_csSup (hbdd 0) ⟨q₀, hq₀, rfl⟩
      · rw [← le_div_iff₀' ha_pos]
        refine csSup_le (hne C) ?_
        rintro _ ⟨q, hq, rfl⟩
        dsimp only
        rw [le_div_iff₀' ha_pos, ← hmul q hq]
        exact le_csSup (hbdd _) ⟨q, hq, rfl⟩
  · simp only [dualRiskEnvelope_apply]
    refine csSup_le (hne _) ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    have hsplit : ∑ ω : Ω, q ω * (C₁ + C₂) ω =
        (∑ ω : Ω, q ω * C₁ ω) + ∑ ω : Ω, q ω * C₂ ω := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_le_add (le_csSup (hbdd C₁) ⟨q, hq, rfl⟩) (le_csSup (hbdd C₂) ⟨q, hq, rfl⟩)

/-- For any probability distribution `p` on a nonempty finite space `Ω` and confidence level
`α ∈ [0, 1]`, `cvarAtLevel p α` is a coherent risk measure on `Ω → ℝ` relative to `1`. -/
theorem isCoherentRiskMeasure_cvarAtLevel {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω → ℝ) (cvarAtLevel p α) := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · have heq : cvarAtLevel p 0 = ProbabilityTheory.tvRisk p 0 := by
      ext C; simp
    rw [heq]
    exact ProbabilityTheory.isCoherentRiskMeasure_tvRisk hp ⟨le_rfl, zero_le_one⟩
  rcases hα.2.eq_or_lt with rfl | hα1
  · have heq : cvarAtLevel p 1 = ProbabilityTheory.tvRisk p 1 := by
      ext C; simp
    rw [heq]
    exact ProbabilityTheory.isCoherentRiskMeasure_tvRisk hp ⟨zero_le_one, le_rfl⟩
  · have hαIoo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
    let mΩ : MeasurableSpace Ω := ⊤
    have hms : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
    have hprob : MeasureTheory.IsProbabilityMeasure hp.toPMF.toMeasure :=
      PMF.toMeasure.isProbabilityMeasure hp.toPMF
    rw [ProbabilityTheory.isCoherentRiskMeasure_iff,
      ProbabilityTheory.isMonetaryRiskMeasure_iff]
    refine ⟨⟨fun C₁ C₂ hC ↦ ?_, fun C c ↦ ?_⟩, fun a ha C ↦ ?_, fun C₁ C₂ ↦ ?_⟩
    · simp only [cvarAtLevel_apply,
        ProbabilityTheory.finCVaR_eq_rvExpectedShortfall hp hαIoo]
      exact ProbabilityTheory.rvExpectedShortfall_mono_ae hαIoo
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
        (Filter.Eventually.of_forall hC)
    · have hcoe : C + c • (1 : Ω → ℝ) = fun ω ↦ C ω + c := by ext ω; simp
      rw [cvarAtLevel_apply, cvarAtLevel_apply, hcoe,
        ProbabilityTheory.finCVaR_eq_rvExpectedShortfall hp hαIoo,
        ProbabilityTheory.finCVaR_eq_rvExpectedShortfall hp hαIoo]
      exact ProbabilityTheory.rvExpectedShortfall_add_const hαIoo
        MeasureTheory.Integrable.of_finite c
    · simp only [cvarAtLevel_apply,
        ProbabilityTheory.finCVaR_eq_rvExpectedShortfall hp hαIoo]
      exact ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg hαIoo
        MeasureTheory.Integrable.of_finite ha
    · simp only [cvarAtLevel_apply,
        ProbabilityTheory.finCVaR_eq_rvExpectedShortfall hp hαIoo]
      exact ProbabilityTheory.rvExpectedShortfall_add_le hαIoo
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite

/-- For any probability distribution `p` on a nonempty finite space `Ω` and tail risk level
`β ∈ [0, 1]`, `cvarTailRisk p β` is a coherent risk measure on `Ω → ℝ` relative to `1`. -/
theorem isCoherentRiskMeasure_cvarTailRisk {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω → ℝ) (cvarTailRisk p β) :=
  isCoherentRiskMeasure_cvarAtLevel hp ⟨sub_nonneg.mpr hβ.2, sub_le_self 1 hβ.1⟩

/-- Pointwise monotonicity of `cvarTailRisk p β` for `β ∈ [0, 1]`. -/
theorem cvarTailRisk_mono {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {C₁ C₂ : Ω → ℝ} (hC : ∀ ω, C₁ ω ≤ C₂ ω) :
    cvarTailRisk p β C₁ ≤ cvarTailRisk p β C₂ :=
  (isCoherentRiskMeasure_cvarTailRisk hp hβ).monotone hC

/-- Translation equivariance of `cvarTailRisk p β` under additive constants for `β ∈ [0, 1]`. -/
theorem cvarTailRisk_const_add {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (C : Ω → ℝ) :
    cvarTailRisk p β (fun ω ↦ c + C ω) = c + cvarTailRisk p β C := by
  have hrew : (fun ω ↦ c + C ω) = C + c • (1 : Ω → ℝ) := by
    ext ω; simp [add_comm]
  rw [hrew, (isCoherentRiskMeasure_cvarTailRisk hp hβ).map_add_smul C c, add_comm]

/-- Positive homogeneity of `cvarTailRisk p β` under nonnegative scaling for `β ∈ [0, 1]`. -/
theorem cvarTailRisk_const_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) (C : Ω → ℝ) :
    cvarTailRisk p β (fun ω ↦ a * C ω) = a * cvarTailRisk p β C :=
  (isCoherentRiskMeasure_cvarTailRisk hp hβ).map_smul_of_nonneg ha C

/-- Subadditivity of `cvarTailRisk p β` for `β ∈ [0, 1]`. -/
theorem cvarTailRisk_add_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (C₁ C₂ : Ω → ℝ) :
    cvarTailRisk p β (fun ω ↦ C₁ ω + C₂ ω) ≤
      cvarTailRisk p β C₁ + cvarTailRisk p β C₂ :=
  (isCoherentRiskMeasure_cvarTailRisk hp hβ).map_add_le C₁ C₂

/-- Finite-sum subadditivity of `cvarTailRisk p β` for `β ∈ [0, 1]`. -/
theorem cvarTailRisk_sum_le {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) (C : ι → Ω → ℝ) :
    cvarTailRisk p β (fun ω ↦ ∑ i ∈ s, C i ω) ≤ ∑ i ∈ s, cvarTailRisk p β (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun ω ↦ ∑ i ∈ (∅ : Finset ι), C i ω) = (0 : Ω → ℝ) := by ext ω; simp
    rw [hz, Finset.sum_empty, (isCoherentRiskMeasure_cvarTailRisk hp hβ).map_zero]
  | insert i t hi ih =>
    have hrew : (fun ω ↦ ∑ j ∈ insert i t, C j ω) =
        fun ω ↦ C i ω + ∑ j ∈ t, C j ω := by
      ext ω; exact Finset.sum_insert hi
    rw [hrew, Finset.sum_insert hi]
    exact (cvarTailRisk_add_le hp hβ (C i) (fun ω ↦ ∑ j ∈ t, C j ω)).trans
      (add_le_add le_rfl ih)

end CVaRCoherence

/-! ### Coherence, calculus, and dual representations of total-variation risk -/

section TVRisk

/-- Convexity of the total-variation ambiguity ball `tvAmbiguityBall p α`. -/
theorem convex_tvAmbiguityBall {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) :
    Convex ℝ (tvAmbiguityBall p α) :=
  ProbabilityTheory.convex_tvAmbiguitySet p α

/-- Topological closedness of the total-variation ambiguity ball `tvAmbiguityBall p α`. -/
theorem isClosed_tvAmbiguityBall {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) :
    IsClosed (tvAmbiguityBall p α) :=
  ProbabilityTheory.isClosed_tvAmbiguitySet p α

/-- For any probability distribution `p` on a nonempty finite space `Ω` and radius
`α ∈ [0, 1]`, `tvRiskAtLevel p α` is a coherent risk measure on `Ω → ℝ` relative to `1`. -/
theorem isCoherentRiskMeasure_tvRiskAtLevel {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω → ℝ) (tvRiskAtLevel p α) :=
  ProbabilityTheory.isCoherentRiskMeasure_tvRisk hp hα

/-- Translation equivariance of `tvRiskAtLevel p α` under additive constants for `α ∈ [0, 1]`. -/
theorem tvRiskAtLevel_const_add {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (C : Ω → ℝ) :
    tvRiskAtLevel p α (fun ω ↦ c + C ω) = c + tvRiskAtLevel p α C := by
  have hrew : (fun ω ↦ c + C ω) = C + c • (1 : Ω → ℝ) := by
    ext ω; simp [add_comm]
  rw [hrew, (isCoherentRiskMeasure_tvRiskAtLevel hp hα).map_add_smul C c, add_comm]

/-- Pointwise monotonicity of `tvRiskAtLevel p α` for `α ∈ [0, 1]`. -/
theorem tvRiskAtLevel_mono {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {C₁ C₂ : Ω → ℝ} (hC : ∀ ω, C₁ ω ≤ C₂ ω) :
    tvRiskAtLevel p α C₁ ≤ tvRiskAtLevel p α C₂ :=
  (isCoherentRiskMeasure_tvRiskAtLevel hp hα).monotone hC

/-- Positive homogeneity of `tvRiskAtLevel p α` under nonnegative scaling for `α ∈ [0, 1]`. -/
theorem tvRiskAtLevel_const_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) (C : Ω → ℝ) :
    tvRiskAtLevel p α (fun ω ↦ a * C ω) = a * tvRiskAtLevel p α C :=
  (isCoherentRiskMeasure_tvRiskAtLevel hp hα).map_smul_of_nonneg ha C

/-- Subadditivity of `tvRiskAtLevel p α` for `α ∈ [0, 1]`. -/
theorem tvRiskAtLevel_add_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (C₁ C₂ : Ω → ℝ) :
    tvRiskAtLevel p α (fun ω ↦ C₁ ω + C₂ ω) ≤
      tvRiskAtLevel p α C₁ + tvRiskAtLevel p α C₂ :=
  (isCoherentRiskMeasure_tvRiskAtLevel hp hα).map_add_le C₁ C₂

/-- Minimax representation of `tvRiskAtLevel p α C` as the supremum expected cost over the
total-variation ambiguity ball `tvAmbiguityBall p α` for `α ∈ [0, 1]`. -/
theorem tvRiskAtLevel_eq_sSup {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (C : Ω → ℝ) :
    tvRiskAtLevel p α C =
      sSup ((fun q : Ω → ℝ ↦ ∑ ω : Ω, q ω * C ω) '' tvAmbiguityBall p α) :=
  (ProbabilityTheory.sSup_sum_mul_tvAmbiguitySet_eq_tvRisk hp hα C).symm

/-- Decomposition of `tvRiskAtLevel p α C` as the convex combination
`α * sup' C + (1 - α) * cvarAtLevel p α C` of the worst-case scenario cost and CVaR. -/
theorem tvRiskAtLevel_eq_sup_add_cvar {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (α : ℝ) (C : Ω → ℝ) :
    tvRiskAtLevel p α C =
      α * Finset.univ.sup' Finset.univ_nonempty C + (1 - α) * cvarAtLevel p α C :=
  ProbabilityTheory.tvRisk_def p α C

end TVRisk

/-! ### Linear-programming representation of CVaR and worst-case epigraph -/

section LinearProgramming

private lemma sum_mul_add_mul {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (c z : ℝ) (f : Ω → ℝ) :
    ∑ ω : Ω, p ω * (z + c * f ω) = z + c * ∑ ω : Ω, p ω * f ω := by
  calc ∑ ω : Ω, p ω * (z + c * f ω)
      = (∑ ω : Ω, p ω * z) + ∑ ω : Ω, p ω * (c * f ω) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (∑ ω : Ω, p ω) * z + c * ∑ ω : Ω, p ω * f ω := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ mul_left_comm (p ω) c (f ω)
    _ = z + c * ∑ ω : Ω, p ω * f ω := by rw [hp.sum_eq_one, one_mul]

private lemma sum_mul_add_div {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (α z : ℝ) (f : Ω → ℝ) :
    ∑ ω : Ω, p ω * (z + f ω / (1 - α)) =
      z + (1 - α)⁻¹ * ∑ ω : Ω, p ω * f ω := by
  simp_rw [div_eq_mul_inv, mul_comm (f _) (1 - α)⁻¹]
  exact sum_mul_add_mul hp (1 - α)⁻¹ z f

/-- Rockafellar-Uryasev variational characterization of `cvarAtLevel p α C` for `α ∈ (0, 1)`. -/
theorem cvarAtLevel_eq_sInf_rockafellarUryasev {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (C : Ω → ℝ) :
    cvarAtLevel p α C =
      sInf (Set.range fun z : ℝ ↦ ∑ ω : Ω, p ω * (z + max (C ω - z) 0 / (1 - α))) := by
  rw [cvarAtLevel_apply, ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hp hα C]
  congr 1
  ext y
  simp [sum_mul_add_div hp α]

/-- Linear-programming representation and attainment for `cvarAtLevel p α C` when
`α ∈ (0, 1)`: `cvarAtLevel p α C` is the least objective value `cvarLPObj p α z s` over all
`(z, s)` satisfying `CVaRLPFeasible C z s`. -/
theorem isLeast_cvarLPObj {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (C : Ω → ℝ) :
    IsLeast
      {r : ℝ | ∃ (z : ℝ) (s : Ω → ℝ), CVaRLPFeasible C z s ∧ cvarLPObj p α z s = r}
      (cvarAtLevel p α C) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine ⟨⟨varAtLevel p α C, fun ω ↦ max (C ω - varAtLevel p α C) 0,
      ⟨fun ω ↦ le_max_right _ _, fun ω ↦ ?_⟩, ?_⟩, ?_⟩
  · linarith [le_max_left (C ω - varAtLevel p α C) 0]
  · rw [cvarLPObj_apply, cvarAtLevel_apply,
      ProbabilityTheory.finCVaR_of_mem_Ioo p hα C, varAtLevel_apply]
    exact sum_mul_add_div hp α (ProbabilityTheory.finVaR p α C) _
  · rintro r ⟨z, s, ⟨hs0, hsC⟩, rfl⟩
    rw [cvarAtLevel_apply, ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hp hα C]
    have hbdd : BddBelow
        (Set.range fun η : ℝ ↦ η + (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (C ω - η) 0) := by
      refine ⟨∑ ω : Ω, p ω * C ω, ?_⟩
      rintro y ⟨η, rfl⟩
      have hinv : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α).mpr (by linarith [hα.1])
      have hpt : ∀ ω : Ω, p ω * C ω ≤ p ω * (η + (1 - α)⁻¹ * max (C ω - η) 0) := fun ω ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg ω)
        have hm : max (C ω - η) 0 ≤ (1 - α)⁻¹ * max (C ω - η) 0 :=
          le_mul_of_one_le_left (le_max_right _ _) hinv
        linarith [le_max_left (C ω - η) 0]
      calc ∑ ω : Ω, p ω * C ω
          ≤ ∑ ω : Ω, p ω * (η + (1 - α)⁻¹ * max (C ω - η) 0) :=
            Finset.sum_le_sum fun ω _ ↦ hpt ω
        _ = η + (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (C ω - η) 0 :=
            sum_mul_add_mul hp (1 - α)⁻¹ η (fun ω ↦ max (C ω - η) 0)
    have hru_le : sInf (Set.range fun η : ℝ ↦ η + (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (C ω - η) 0) ≤
        z + (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (C ω - z) 0 :=
      csInf_le hbdd ⟨z, rfl⟩
    have hobj_le : z + (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (C ω - z) 0 ≤ cvarLPObj p α z s := by
      rw [cvarLPObj_apply, sum_mul_add_div hp α z s]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (max_le (by linarith [hsC ω]) (hs0 ω)) (hp.nonneg ω))
        (inv_nonneg.mpr h1α.le))
    exact hru_le.trans hobj_le

/-- Linear-programming representation and attainment for `cvarTailRisk p β C` when
`β ∈ (0, 1)`: `cvarTailRisk p β C` is the least objective value `cvarLPObj p (1 - β) z s` over all
`(z, s)` satisfying `CVaRLPFeasible C z s`. -/
theorem isLeast_cvarTailRiskLPObj {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (C : Ω → ℝ) :
    IsLeast
      {r : ℝ | ∃ (z : ℝ) (s : Ω → ℝ), CVaRLPFeasible C z s ∧ cvarLPObj p (1 - β) z s = r}
      (cvarTailRisk p β C) :=
  isLeast_cvarLPObj hp ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩ C

/-- Epigraph characterization of the worst-case scenario cost:
`Finset.univ.sup' Finset.univ_nonempty C` is the least upper bound `m : ℝ` satisfying
`∀ ω, C ω ≤ m`. -/
theorem isLeast_supEpigraph {Ω : Type*} [Fintype Ω] [Nonempty Ω] (C : Ω → ℝ) :
    IsLeast {m : ℝ | ∀ ω, C ω ≤ m} (Finset.univ.sup' Finset.univ_nonempty C) :=
  ⟨fun ω ↦ Finset.le_sup' C (Finset.mem_univ ω),
    fun _ hm ↦ Finset.sup'_le Finset.univ_nonempty C fun ω _ ↦ hm ω⟩

end LinearProgramming

end Papers.arxiv_2203_12062
