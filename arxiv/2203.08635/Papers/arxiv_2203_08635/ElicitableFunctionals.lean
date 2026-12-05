module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2203_08635.MomentsAndQuantiles

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Elicitable and Identifiable Functionals

Formalization of Section 4 (`\label{sec:elicitable}`, lines 596–693) of Tobias Fissler and Hajo
Holzmann, *Measurability of functionals and of ideal point forecasts* (`arXiv:2203.08635v1`,
`main.tex`), covering general elicitable functionals, Theorem
`\label{thm:main}`, expectiles and generalized $\tau$-quantiles, Variance and Expected Shortfall
(`\label{ex:varianceES}`), and identifiable functionals.

## Source correspondence

- Consistent losses, $T_{\min}$, $T_{\max}$, and Bayes risk $T_{\mathrm{ent}}$ (lines 599–634).
- Theorem `\label{thm:main}` (lines 635–657).
- Expectiles and generalized quantiles (lines 659–671).
- Example `\label{ex:varianceES}` (lines 674–682).
- Identifiable functionals (lines 686–688).
-/

@[expose] public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Section 1: Expected loss, minimizer set, consistency, and Bayes risk -/

section ElicitableDefs

/-- Expected loss $\bar{L}(a, \mathbb{P}) = \int_{\mathcal{O}} L(a, y)\,d\mathbb{P}(y)$
(line 610). -/
noncomputable def expectedLoss {O : Set ℝ} (L : ℝ → ↥O → ℝ) (a : ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := ∫ y, L a y ∂(P : Measure ↥O)
/-- Definitional unfolding of `expectedLoss`. -/
theorem expectedLoss_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (a : ℝ) :
    expectedLoss L a = fun P : ProbabilityMeasure ↥O ↦ ∫ y, L a y ∂(P : Measure ↥O) := rfl
/-- Evaluation formula for `expectedLoss`. -/
@[simp, grind =]
theorem expectedLoss_apply {O : Set ℝ} (L : ℝ → ↥O → ℝ) (a : ℝ) (P : ProbabilityMeasure ↥O) :
    expectedLoss L a P = ∫ y, L a y ∂(P : Measure ↥O) := rfl
/-- `expectedLoss L a` coincides with `momentFunctional (L a)`. -/
theorem expectedLoss_eq_momentFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (a : ℝ)
    (P : ProbabilityMeasure ↥O) : expectedLoss L a P = momentFunctional (L a) P := rfl

/-- Minimizer set $I_L(\mathbb{P}) = \arg\min_{a \in \mathcal{A}} \bar{L}(a, \mathbb{P})$
over `A` (line 617). -/
def minimizerSet {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) (P : ProbabilityMeasure ↥O) : Set ℝ :=
  {a ∈ A | ∀ b ∈ A, expectedLoss L a P ≤ expectedLoss L b P}
/-- Definitional unfolding of `minimizerSet`. -/
theorem minimizerSet_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) (P : ProbabilityMeasure ↥O) :
    minimizerSet L A P = {a ∈ A | ∀ b ∈ A, expectedLoss L a P ≤ expectedLoss L b P} := rfl
/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {P : ProbabilityMeasure ↥O} {a : ℝ} :
    a ∈ minimizerSet L A P ↔ a ∈ A ∧ ∀ b ∈ A, expectedLoss L a P ≤ expectedLoss L b P := Iff.rfl

/-- Consistency (and order-sensitivity) of `L` on `A` for `S` (lines 600–622). -/
def IsConsistentLoss {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : Prop :=
  A.OrdConnected ∧ (∀ a ∈ A, Measurable (L a)) ∧
    (∀ a ∈ A, ∀ P ∈ S, Integrable (L a) (P : Measure ↥O)) ∧
    (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss L a P) A) ∧
    (∀ P ∈ S, IsCompact (minimizerSet L A P) ∧ (minimizerSet L A P).Nonempty ∧
      (minimizerSet L A P).OrdConnected) ∧
    (∀ P ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≤ a₂ →
      (∀ m ∈ minimizerSet L A P, a₂ ≤ m) → expectedLoss L a₂ P ≤ expectedLoss L a₁ P) ∧
    (∀ P ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≤ a₂ →
      (∀ m ∈ minimizerSet L A P, m ≤ a₁) → expectedLoss L a₁ P ≤ expectedLoss L a₂ P)
/-- Definitional unfolding of `IsConsistentLoss`. -/
theorem isConsistentLoss_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : IsConsistentLoss L A S =
      (A.OrdConnected ∧ (∀ a ∈ A, Measurable (L a)) ∧
        (∀ a ∈ A, ∀ P ∈ S, Integrable (L a) (P : Measure ↥O)) ∧
        (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss L a P) A) ∧
        (∀ P ∈ S, IsCompact (minimizerSet L A P) ∧ (minimizerSet L A P).Nonempty ∧
          (minimizerSet L A P).OrdConnected) ∧
        (∀ P ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≤ a₂ →
          (∀ m ∈ minimizerSet L A P, a₂ ≤ m) → expectedLoss L a₂ P ≤ expectedLoss L a₁ P) ∧
        (∀ P ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≤ a₂ →
          (∀ m ∈ minimizerSet L A P, m ≤ a₁) → expectedLoss L a₁ P ≤ expectedLoss L a₂ P)) := rfl
/-- Characterization of `IsConsistentLoss`. -/
@[simp, grind =]
theorem isConsistentLoss_iff {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} : IsConsistentLoss L A S ↔
      A.OrdConnected ∧ (∀ a ∈ A, Measurable (L a)) ∧
        (∀ a ∈ A, ∀ P ∈ S, Integrable (L a) (P : Measure ↥O)) ∧
        (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss L a P) A) ∧
        (∀ P ∈ S, IsCompact (minimizerSet L A P) ∧ (minimizerSet L A P).Nonempty ∧
          (minimizerSet L A P).OrdConnected) ∧
        (∀ P ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≤ a₂ →
          (∀ m ∈ minimizerSet L A P, a₂ ≤ m) → expectedLoss L a₂ P ≤ expectedLoss L a₁ P) ∧
        (∀ P ∈ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≤ a₂ →
          (∀ m ∈ minimizerSet L A P, m ≤ a₁) → expectedLoss L a₁ P ≤ expectedLoss L a₂ P) := Iff.rfl

/-- Lower elicited functional $T_{\min}(\mathbb{P}) = \min I_L(\mathbb{P})$ (line 622). -/
noncomputable def lowerElicitedFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := sInf (minimizerSet L A P)
/-- Definitional unfolding of `lowerElicitedFunctional`. -/
theorem lowerElicitedFunctional_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) :
    lowerElicitedFunctional L A = fun P : ProbabilityMeasure ↥O ↦ sInf (minimizerSet L A P) := rfl
/-- Evaluation formula for `lowerElicitedFunctional`. -/
@[simp, grind =]
theorem lowerElicitedFunctional_apply {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : lowerElicitedFunctional L A P = sInf (minimizerSet L A P) := rfl

/-- Upper elicited functional $T_{\max}(\mathbb{P}) = \max I_L(\mathbb{P})$ (line 622). -/
noncomputable def upperElicitedFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := sSup (minimizerSet L A P)
/-- Definitional unfolding of `upperElicitedFunctional`. -/
theorem upperElicitedFunctional_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) :
    upperElicitedFunctional L A = fun P : ProbabilityMeasure ↥O ↦ sSup (minimizerSet L A P) := rfl
/-- Evaluation formula for `upperElicitedFunctional`. -/
@[simp, grind =]
theorem upperElicitedFunctional_apply {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : upperElicitedFunctional L A P = sSup (minimizerSet L A P) := rfl

/-- Strict consistency of `L` on `A` for `S` (line 623). -/
def IsStrictlyConsistentLoss {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : Prop :=
  IsConsistentLoss L A S ∧ ∀ P ∈ S, (minimizerSet L A P).Subsingleton
/-- Definitional unfolding of `IsStrictlyConsistentLoss`. -/
theorem isStrictlyConsistentLoss_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : IsStrictlyConsistentLoss L A S =
      (IsConsistentLoss L A S ∧ ∀ P ∈ S, (minimizerSet L A P).Subsingleton) := rfl
/-- Characterization of `IsStrictlyConsistentLoss`. -/
@[simp, grind =]
theorem isStrictlyConsistentLoss_iff {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} : IsStrictlyConsistentLoss L A S ↔
      IsConsistentLoss L A S ∧ ∀ P ∈ S, (minimizerSet L A P).Subsingleton := Iff.rfl

/-- Bayes risk (entropy / uncertainty) functional
$T_{\mathrm{ent}}(\mathbb{P}) = \bar{L}(T_{\min}(\mathbb{P}), \mathbb{P})$ (line 633). -/
noncomputable def bayesRiskFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := expectedLoss L (lowerElicitedFunctional L A P) P
/-- Definitional unfolding of `bayesRiskFunctional`. -/
theorem bayesRiskFunctional_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) :
    bayesRiskFunctional L A =
      fun P : ProbabilityMeasure ↥O ↦ expectedLoss L (lowerElicitedFunctional L A P) P := rfl
/-- Evaluation formula for `bayesRiskFunctional`. -/
@[simp, grind =]
theorem bayesRiskFunctional_apply {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) :
    bayesRiskFunctional L A P = expectedLoss L (lowerElicitedFunctional L A P) P := rfl

end ElicitableDefs

section ElicitableAPI

variable {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)}

/-- `lowerElicitedFunctional L A P` belongs to `minimizerSet L A P`. -/
theorem lowerElicitedFunctional_mem_minimizerSet (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) : lowerElicitedFunctional L A P ∈ minimizerSet L A P :=
  (hL.2.2.2.2.1 P hP).1.sInf_mem (hL.2.2.2.2.1 P hP).2.1

/-- `upperElicitedFunctional L A P` belongs to `minimizerSet L A P`. -/
theorem upperElicitedFunctional_mem_minimizerSet (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) : upperElicitedFunctional L A P ∈ minimizerSet L A P :=
  (hL.2.2.2.2.1 P hP).1.sSup_mem (hL.2.2.2.2.1 P hP).2.1

/-- Under consistency, `minimizerSet L A P` equals
`Set.Icc (lowerElicitedFunctional L A P) (upperElicitedFunctional L A P)`. -/
theorem minimizerSet_eq_Icc (hL : IsConsistentLoss L A S) {P : ProbabilityMeasure ↥O} (hP : P ∈ S) :
    minimizerSet L A P =
      Set.Icc (lowerElicitedFunctional L A P) (upperElicitedFunctional L A P) := by
  obtain ⟨hcomp, _, hord⟩ := hL.2.2.2.2.1 P hP
  exact Set.Subset.antisymm (fun _ hm ↦ ⟨csInf_le hcomp.bddBelow hm, le_csSup hcomp.bddAbove hm⟩)
    (hord.out (lowerElicitedFunctional_mem_minimizerSet hL hP)
      (upperElicitedFunctional_mem_minimizerSet hL hP))

/-- Under consistency, `lowerElicitedFunctional L A P ≤ upperElicitedFunctional L A P`. -/
theorem lowerElicitedFunctional_le_upperElicitedFunctional (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) :
    lowerElicitedFunctional L A P ≤ upperElicitedFunctional L A P :=
  csInf_le_csSup (hL.2.2.2.2.1 P hP).2.1 (hL.2.2.2.2.1 P hP).1.bddBelow
    (hL.2.2.2.2.1 P hP).1.bddAbove

/-- Under strict consistency, `lowerElicitedFunctional` and `upperElicitedFunctional` coincide. -/
theorem lowerElicitedFunctional_eq_upperElicitedFunctional (hL : IsStrictlyConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) :
    lowerElicitedFunctional L A P = upperElicitedFunctional L A P :=
  hL.2 P hP (lowerElicitedFunctional_mem_minimizerSet hL.1 hP)
    (upperElicitedFunctional_mem_minimizerSet hL.1 hP)

/-- Evaluating `expectedLoss` at `upperElicitedFunctional L A P` gives
`bayesRiskFunctional L A P`. -/
theorem expectedLoss_upperElicitedFunctional_eq_bayesRiskFunctional (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) :
    expectedLoss L (upperElicitedFunctional L A P) P = bayesRiskFunctional L A P :=
  le_antisymm ((upperElicitedFunctional_mem_minimizerSet hL hP).2 _
    (lowerElicitedFunctional_mem_minimizerSet hL hP).1)
    ((lowerElicitedFunctional_mem_minimizerSet hL hP).2 _
      (upperElicitedFunctional_mem_minimizerSet hL hP).1)

/-- `bayesRiskFunctional L A P ≤ expectedLoss L a P` for all `a ∈ A`. -/
theorem bayesRiskFunctional_le_expectedLoss (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) {a : ℝ} (ha : a ∈ A) :
    bayesRiskFunctional L A P ≤ expectedLoss L a P :=
  (lowerElicitedFunctional_mem_minimizerSet hL hP).2 a ha

/-- `bayesRiskFunctional L A P = ⨅ a : ↥A, expectedLoss L a.1 P`. -/
theorem bayesRiskFunctional_eq_iInf (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) :
    bayesRiskFunctional L A P = ⨅ a : ↥A, expectedLoss L a.1 P := by
  have hmin := lowerElicitedFunctional_mem_minimizerSet hL hP
  have : Nonempty ↥A := ⟨⟨lowerElicitedFunctional L A P, hmin.1⟩⟩
  have hleast : IsLeast (Set.range (fun a : ↥A ↦ expectedLoss L a.1 P))
      (bayesRiskFunctional L A P) :=
    ⟨⟨⟨lowerElicitedFunctional L A P, hmin.1⟩, rfl⟩, by rintro _ ⟨a, rfl⟩; exact hmin.2 a.1 a.2⟩
  exact hleast.isGLB.ciInf_eq.symm

end ElicitableAPI

/-! ### Section 2: Main measurability theorem (`\label{thm:main}`) and ideal forecasts -/

section MainTheorem

private lemma measurable_expectedLoss_subtype {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S) {a : ℝ} (ha : a ∈ A) :
    Measurable (fun P : ↥S ↦ expectedLoss L a P.1) :=
  measurable_momentFunctional (hL.2.1 a ha) fun P hP ↦ hL.2.2.1 a ha P hP

private lemma measurableSet_Ioi_outside {α : Type*} [MeasurableSpace α] (f : α → ℝ)
    {A : Set ℝ} (hA : A.OrdConnected) (hfA : ∀ ω, f ω ∈ A) {a : ℝ} (ha : a ∉ A) :
    MeasurableSet (f ⁻¹' Set.Ioi a) := by
  by_cases hleft : ∀ x ∈ A, a ≤ x
  · have : f ⁻¹' Set.Ioi a = Set.univ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_le_of_ne (hleft _ (hfA ω)) fun h ↦ ha (h ▸ hfA ω)
    rw [this]; exact MeasurableSet.univ
  · push Not at hleft; obtain ⟨x₀, hx₀A, hx₀a⟩ := hleft
    have : f ⁻¹' Set.Ioi a = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
      by_contra hlt; push Not at hlt; exact ha (hA.out hx₀A (hfA ω) ⟨hx₀a.le, hlt.le⟩)
    rw [this]; exact MeasurableSet.empty

private lemma lt_lowerElicitedFunctional_iff_exists_rat {O : Set ℝ} {L : ℝ → ↥O → ℝ}
    {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) {a : ℝ} (ha : a ∈ A) :
    a < lowerElicitedFunctional L A P ↔
      ∃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) ∈ A},
        0 < expectedLoss L a P - expectedLoss L q.1 P := by
  set tmin := lowerElicitedFunctional L A P
  have htmin : tmin ∈ minimizerSet L A P := lowerElicitedFunctional_mem_minimizerSet hL hP
  constructor
  · intro hat; have hstrict : expectedLoss L tmin P < expectedLoss L a P := by
      by_contra hle; push Not at hle
      exact hat.not_ge
        (csInf_le (hL.2.2.2.2.1 P hP).1.bddBelow ⟨ha, fun x hx ↦ hle.trans (htmin.2 x hx)⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hL.2.2.2.1 P hP) tmin htmin.1
      (expectedLoss L a P - expectedLoss L tmin P) (sub_pos.mpr hstrict)
    obtain ⟨q, hlo, hqt⟩ := exists_rat_btwn (max_lt hat (sub_lt_self tmin (half_pos hδ)))
    have haq : a < (q : ℝ) := (le_max_left _ _).trans_lt hlo
    have hqA : (q : ℝ) ∈ A := hL.1.out ha htmin.1 ⟨haq.le, hqt.le⟩
    have hdist : dist (q : ℝ) tmin < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqt)]
      have : tmin - δ / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hlo; linarith
    have hd := hball (q : ℝ) hqA hdist; rw [Real.dist_eq, abs_lt] at hd
    exact ⟨⟨q, haq, hqA⟩, by linarith [hd.2]⟩
  · rintro ⟨⟨q, haq, hqA⟩, hpos⟩; rw [sub_pos] at hpos; by_contra hle; push Not at hle
    by_cases ha_min : a ∈ minimizerSet L A P
    · exact hpos.not_ge (ha_min.2 (q : ℝ) hqA)
    · have hmin_le : ∀ m ∈ minimizerSet L A P, m ≤ a := fun m hm ↦ by
        by_contra hlt; push Not at hlt
        exact ha_min ((hL.2.2.2.2.1 P hP).2.2.out htmin hm ⟨hle, hlt.le⟩)
      exact hpos.not_ge (hL.2.2.2.2.2.2 P hP a ha (q : ℝ) hqA haq.le hmin_le)

/-- **Theorem (`\label{thm:main}`, lower elicited functional $T_{\min}$).** -/
theorem measurable_lowerElicitedFunctional {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S) :
    Measurable (fun P : ↥S ↦ lowerElicitedFunctional L A P.1) := by
  refine measurable_of_Ioi fun a ↦ ?_
  by_cases ha : a ∈ A
  · have heq : (fun P : ↥S ↦ lowerElicitedFunctional L A P.1) ⁻¹' Set.Ioi a =
        ⋃ q : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) ∈ A},
          {P : ↥S | 0 < expectedLoss L a P.1 - expectedLoss L q.1 P.1} := by
      ext P; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact lt_lowerElicitedFunctional_iff_exists_rat hL P.2 ha
    rw [heq]; exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
      ((measurable_expectedLoss_subtype hL ha).sub (measurable_expectedLoss_subtype hL q.2.2))
  · exact measurableSet_Ioi_outside (fun P : ↥S ↦ lowerElicitedFunctional L A P.1) hL.1
      (fun P ↦ (lowerElicitedFunctional_mem_minimizerSet hL P.2).1) ha

private lemma ordConnected_neg_of_ordConnected {A : Set ℝ} (hA : A.OrdConnected) :
    (-A).OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ by simpa using hA.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩

private lemma isConsistentLoss_neg_action {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S) :
    IsConsistentLoss (fun a y ↦ L (-a) y) (-A) S := by
  have hmin_neg : ∀ P, minimizerSet (fun a y ↦ L (-a) y) (-A) P = -(minimizerSet L A P) := by
    intro P; ext a; simp only [mem_minimizerSet_iff, Set.mem_neg, expectedLoss_apply]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun b hb ↦ by simpa using h (-b) (by simpa)⟩,
      fun ⟨ha, h⟩ ↦ ⟨ha, fun b hb ↦ h (-b) hb⟩⟩
  refine ⟨ordConnected_neg_of_ordConnected hL.1, fun a ha ↦ hL.2.1 (-a) ha,
    fun a ha P hP ↦ hL.2.2.1 (-a) ha P hP,
    fun P hP ↦ (hL.2.2.2.1 P hP).comp continuous_neg.continuousOn (fun _ ha ↦ ha),
    fun P hP ↦ ?_, fun P hP a₁ ha₁ a₂ ha₂ hle hleft ↦ ?_, fun P hP a₁ ha₁ a₂ ha₂ hle hright ↦ ?_⟩
  · obtain ⟨hc, hne, ho⟩ := hL.2.2.2.2.1 P hP
    rw [hmin_neg]; exact ⟨hc.neg, hne.neg, ordConnected_neg_of_ordConnected ho⟩
  · rw [hmin_neg] at hleft; exact hL.2.2.2.2.2.2 P hP (-a₂) ha₂ (-a₁) ha₁ (neg_le_neg hle)
      fun m hm ↦ by linarith [hleft (-m) (by simpa using hm)]
  · rw [hmin_neg] at hright; exact hL.2.2.2.2.2.1 P hP (-a₂) ha₂ (-a₁) ha₁ (neg_le_neg hle)
      fun m hm ↦ by linarith [hright (-m) (by simpa using hm)]

private lemma upperElicitedFunctional_eq_neg_lower {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S) {P : ProbabilityMeasure ↥O}
    (hP : P ∈ S) :
    upperElicitedFunctional L A P = -lowerElicitedFunctional (fun a y ↦ L (-a) y) (-A) P := by
  have hL' := isConsistentLoss_neg_action hL
  have hm1 := upperElicitedFunctional_mem_minimizerSet hL hP
  have hm2 := lowerElicitedFunctional_mem_minimizerSet hL' hP
  have h1 := le_csSup (hL.2.2.2.2.1 P hP).1.bddAbove
    (⟨hm2.1, fun b hb ↦ by simpa [expectedLoss_apply] using hm2.2 (-b) (by simpa using hb)⟩ :
      -lowerElicitedFunctional (fun a y ↦ L (-a) y) (-A) P ∈ minimizerSet L A P)
  have h2 := csInf_le (hL'.2.2.2.2.1 P hP).1.bddBelow
    (⟨by simpa using hm1.1, fun b hb ↦ by simpa [expectedLoss_apply] using hm1.2 (-b) hb⟩ :
      -upperElicitedFunctional L A P ∈ minimizerSet (fun a y ↦ L (-a) y) (-A) P)
  rw [upperElicitedFunctional_apply, lowerElicitedFunctional_apply] at *; linarith

/-- **Theorem (`\label{thm:main}`, upper elicited functional $T_{\max}$).** -/
theorem measurable_upperElicitedFunctional {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S) :
    Measurable (fun P : ↥S ↦ upperElicitedFunctional L A P.1) := by
  have heq : (fun P : ↥S ↦ upperElicitedFunctional L A P.1) =
      fun P : ↥S ↦ -lowerElicitedFunctional (fun a y ↦ L (-a) y) (-A) P.1 :=
    funext fun P ↦ upperElicitedFunctional_eq_neg_lower hL P.2
  rw [heq]; exact (measurable_lowerElicitedFunctional (isConsistentLoss_neg_action hL)).neg

private lemma bayesRiskFunctional_lt_iff_exists_rat {O : Set ℝ} {L : ℝ → ↥O → ℝ}
    {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S)
    (hA_nontriv : ¬ A.Subsingleton) {P : ProbabilityMeasure ↥O} (hP : P ∈ S) (x : ℝ) :
    bayesRiskFunctional L A P < x ↔ ∃ q : {q : ℚ // (q : ℝ) ∈ A}, expectedLoss L q.1 P < x := by
  constructor
  · intro hlt; set m := lowerElicitedFunctional L A P
    have hmA : m ∈ A := (lowerElicitedFunctional_mem_minimizerSet hL hP).1
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hL.2.2.2.1 P hP) m hmA
      (x - bayesRiskFunctional L A P) (sub_pos.mpr hlt)
    have hex_ne : ∃ w ∈ A, w ≠ m := by
      by_contra hall; push Not at hall
      exact hA_nontriv fun u hu v hv ↦ (hall u hu).trans (hall v hv).symm
    obtain ⟨w, hwA, hwm⟩ := hex_ne
    rcases lt_or_gt_of_ne hwm with hwm_lt | hwm_gt
    · obtain ⟨q, hrq, hqm⟩ := exists_rat_btwn (max_lt hwm_lt (sub_lt_self m (half_pos hδ)))
      have hqA : (q : ℝ) ∈ A := hL.1.out hwA hmA ⟨(le_max_left _ _).trans hrq.le, hqm.le⟩
      have hdist : dist (q : ℝ) m < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqm)]
        have : m - δ / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hrq; linarith
      have hd := hball (q : ℝ) hqA hdist; rw [Real.dist_eq, abs_lt, bayesRiskFunctional_apply] at hd
      exact ⟨⟨q, hqA⟩, by linarith [hd.2]⟩
    · obtain ⟨q, hmq, hqr⟩ := exists_rat_btwn (lt_min hwm_gt (lt_add_of_pos_right m (half_pos hδ)))
      have hqA : (q : ℝ) ∈ A := hL.1.out hmA hwA ⟨hmq.le, hqr.le.trans (min_le_left _ _)⟩
      have hdist : dist (q : ℝ) m < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmq)]
        have : (q : ℝ) < m + δ / 2 := hqr.trans_le (min_le_right _ _); linarith
      have hd := hball (q : ℝ) hqA hdist; rw [Real.dist_eq, abs_lt, bayesRiskFunctional_apply] at hd
      exact ⟨⟨q, hqA⟩, by linarith [hd.2]⟩
  · rintro ⟨⟨q, hqA⟩, hlt⟩; exact (bayesRiskFunctional_le_expectedLoss hL hP hqA).trans_lt hlt

/-- **Theorem (`\label{thm:main}`, Bayes risk / entropy functional $T_{\mathrm{ent}}$).** -/
theorem measurable_bayesRiskFunctional {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S) :
    Measurable (fun P : ↥S ↦ bayesRiskFunctional L A P.1) := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨P₀, hP₀⟩
  · intro U _; have : (fun P : ↥(∅ : Set (ProbabilityMeasure ↥O)) ↦
        bayesRiskFunctional L A P.1) ⁻¹' U = ∅ := Set.eq_empty_of_isEmpty _
    rw [this]; exact MeasurableSet.empty
  · have hA_ne : A.Nonempty := ⟨_, (lowerElicitedFunctional_mem_minimizerSet hL hP₀).1⟩
    by_cases hA_sub : A.Subsingleton
    · obtain ⟨a₀, ha₀⟩ := hA_ne; have hA_eq : A = {a₀} := hA_sub.eq_singleton_of_mem ha₀
      subst hA_eq
      have heq : (fun P : ↥S ↦ bayesRiskFunctional L {a₀} P.1) =
          fun P : ↥S ↦ expectedLoss L a₀ P.1 := by
        ext P; have hmem : lowerElicitedFunctional L {a₀} P.1 ∈ ({a₀} : Set ℝ) :=
          (lowerElicitedFunctional_mem_minimizerSet hL P.2).1
        rw [Set.mem_singleton_iff] at hmem; rw [bayesRiskFunctional_apply, hmem]
      rw [heq]; exact measurable_expectedLoss_subtype hL ha₀
    · refine measurable_of_Iio fun x ↦ ?_
      have heq : (fun P : ↥S ↦ bayesRiskFunctional L A P.1) ⁻¹' Set.Iio x =
          ⋃ q : {q : ℚ // (q : ℝ) ∈ A}, {P : ↥S | expectedLoss L q.1 P.1 < x} := by
        ext P; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact bayesRiskFunctional_lt_iff_exists_rat hL hA_sub P.2 x
      rw [heq]; exact MeasurableSet.iUnion fun q ↦
        measurableSet_lt (measurable_expectedLoss_subtype hL q.2) measurable_const

/-- Ideal point forecast measurability for `lowerElicitedFunctional`. -/
theorem idealForecast_lowerElicitedFunctional_measurable_of_regularCondProb
    {Ω : Type*} {O : Set ℝ} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ↥O} {κ : @Kernel Ω ↥O mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {L : ℝ → ↥O → ℝ} {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S)
    (hκS : ∀ ω, @Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω ∈ S) :
    Measurable[mF]
      (fun ω ↦ lowerElicitedFunctional L A (@Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω)) :=
  idealForecast_measurable_of_regularCondProb hκ hκS (measurable_lowerElicitedFunctional hL)

/-- Ideal point forecast measurability for `upperElicitedFunctional`. -/
theorem idealForecast_upperElicitedFunctional_measurable_of_regularCondProb
    {Ω : Type*} {O : Set ℝ} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ↥O} {κ : @Kernel Ω ↥O mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {L : ℝ → ↥O → ℝ} {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S)
    (hκS : ∀ ω, @Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω ∈ S) :
    Measurable[mF]
      (fun ω ↦ upperElicitedFunctional L A (@Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω)) :=
  idealForecast_measurable_of_regularCondProb hκ hκS (measurable_upperElicitedFunctional hL)

/-- Ideal point forecast measurability for `bayesRiskFunctional`. -/
theorem idealForecast_bayesRiskFunctional_measurable_of_regularCondProb
    {Ω : Type*} {O : Set ℝ} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ↥O} {κ : @Kernel Ω ↥O mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {L : ℝ → ↥O → ℝ} {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)} (hL : IsConsistentLoss L A S)
    (hκS : ∀ ω, @Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω ∈ S) :
    Measurable[mF]
      (fun ω ↦ bayesRiskFunctional L A (@Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω)) :=
  idealForecast_measurable_of_regularCondProb hκ hκS (measurable_bayesRiskFunctional hL)

end MainTheorem

/-! ### Private bridge and convexity-to-consistency helpers -/

section PrivateHelpers

private noncomputable def toUnivProba (P : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ↥(Set.univ : Set ℝ) := P.map (MeasurableEquiv.Set.univ ℝ).symm

private lemma toUnivProba_map_val (P : ProbabilityMeasure ℝ) :
    (toUnivProba P).map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [toUnivProba, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe (MeasurableEquiv.Set.univ ℝ).symm.measurable]
  have : (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∘ (MeasurableEquiv.Set.univ ℝ).symm = id := by
    ext x; rfl
  rw [this, Measure.map_id]

private lemma measurable_pullback_univ {S₀ : Set (ProbabilityMeasure ℝ)}
    {F : ProbabilityMeasure ↥(Set.univ : Set ℝ) → ℝ}
    (hF : Measurable (fun Q : ↥{Q : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        Q.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ S₀} ↦ F Q.1))
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ S₀) :
    Measurable (fun P : ↥S ↦ F (toUnivProba P.1)) := by
  have hmeas_map : Measurable (fun P : ProbabilityMeasure ℝ ↦ toUnivProba P) := by
    refine measurable_probabilityMeasure_iff_forall_evalProba.mpr fun B hB ↦ ?_
    have heq : (fun P : ProbabilityMeasure ℝ ↦ evalProba B (toUnivProba P)) =
        fun P : ProbabilityMeasure ℝ ↦ evalProba ((MeasurableEquiv.Set.univ ℝ).symm ⁻¹' B) P := by
      ext P; simp only [toUnivProba, evalProba_apply, ProbabilityMeasure.toMeasure_map,
        Measure.real, Measure.map_apply (MeasurableEquiv.Set.univ ℝ).symm.measurable hB]
    rw [heq]; exact measurable_evalProba ((MeasurableEquiv.Set.univ ℝ).symm.measurable hB)
  have hmap : Measurable (fun P : ↥S ↦
      (⟨toUnivProba P.1, by
        change (toUnivProba P.1).map Subtype.val ∈ S₀
        rw [toUnivProba_map_val]; exact hS P.2⟩ :
        ↥{Q : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
          Q.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ S₀})) :=
    Measurable.subtype_mk (hmeas_map.comp measurable_subtype_coe)
  exact hF.comp hmap

private lemma integrable_univ_iff (P : ProbabilityMeasure ↥(Set.univ : Set ℝ)) (f : ℝ → ℝ) :
    Integrable (fun y : ↥(Set.univ : Set ℝ) ↦ f y.1) (P : Measure ↥(Set.univ : Set ℝ)) ↔
      Integrable f ((P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : ProbabilityMeasure ℝ) :
        Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map,
    (MeasurableEmbedding.subtype_coe MeasurableSet.univ).integrable_map_iff]; rfl

private lemma integral_univ_eq (P : ProbabilityMeasure ↥(Set.univ : Set ℝ)) (f : ℝ → ℝ) :
    ∫ y : ↥(Set.univ : Set ℝ), f y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) =
      ∫ y : ℝ, f y ∂((P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : ProbabilityMeasure ℝ) :
        Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map,
    (MeasurableEmbedding.subtype_coe MeasurableSet.univ).integral_map]

private lemma integrable_id_of_sq {P : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun y : ℝ ↦ y ^ 2) (P : Measure ℝ)) :
    Integrable (fun y : ℝ ↦ y) (P : Measure ℝ) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h2.norm)
    measurable_id.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow]
  rcases le_total |y| 1 with hy | hy
  · exact hy.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have : |y| ≤ |y| ^ 2 := by nlinarith
    exact this.trans (le_add_of_nonneg_left zero_le_one)

private lemma convex_antitone_left {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : Set ℝ} (hM_ne : M.Nonempty) (hM_min : ∀ m ∈ M, ∀ b : ℝ, f m ≤ f b)
    {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) (hleft : ∀ m ∈ M, a₂ ≤ m) : f a₂ ≤ f a₁ := by
  rcases hle.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨m₀, hm₀⟩ := hM_ne
  rcases (hleft m₀ hm₀).eq_or_lt with rfl | ha₂m; · exact hM_min a₂ hm₀ a₁
  have hden : 0 < m₀ - a₁ := by linarith
  set t : ℝ := (a₂ - a₁) / (m₀ - a₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlt.le) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) * a₁ + t * m₀ = a₂ := by dsimp only [t]; field_simp [hden.ne']; ring
  have hconv := hf.2 (Set.mem_univ a₁) (Set.mem_univ m₀) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv; have := hM_min m₀ hm₀ a₁; nlinarith

private lemma convex_monotone_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : Set ℝ} (hM_ne : M.Nonempty) (hM_min : ∀ m ∈ M, ∀ b : ℝ, f m ≤ f b)
    {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) (hright : ∀ m ∈ M, m ≤ a₁) : f a₁ ≤ f a₂ := by
  rcases hle.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨m₀, hm₀⟩ := hM_ne
  rcases (hright m₀ hm₀).eq_or_lt with rfl | hma₁; · exact hM_min m₀ hm₀ a₂
  have hden : 0 < a₂ - m₀ := by linarith
  set t : ℝ := (a₁ - m₀) / (a₂ - m₀)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hma₁.le) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) * m₀ + t * a₂ = a₁ := by dsimp only [t]; field_simp [hden.ne']; ring
  have hconv := hf.2 (Set.mem_univ m₀) (Set.mem_univ a₂) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv; have := hM_min m₀ hm₀ a₂; nlinarith

private lemma consistent_of_convexOn_univ {L : ℝ → ↥(Set.univ : Set ℝ) → ℝ}
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))} (hmeas : ∀ a : ℝ, Measurable (L a))
    (hint : ∀ a : ℝ, ∀ P ∈ S, Integrable (L a) (P : Measure ↥(Set.univ : Set ℝ)))
    (hconv : ∀ P ∈ S, ConvexOn ℝ Set.univ (fun a ↦ expectedLoss L a P))
    (hmin_bdd : ∀ P ∈ S, (minimizerSet L Set.univ P).Nonempty ∧
      BddBelow (minimizerSet L Set.univ P) ∧ BddAbove (minimizerSet L Set.univ P)) :
    IsConsistentLoss L Set.univ S := by
  have hcont : ∀ P ∈ S, Continuous (fun a ↦ expectedLoss L a P) := fun P hP ↦
    continuousOn_univ.mp ((hconv P hP).continuousOn isOpen_univ)
  refine ⟨ordConnected_univ, fun a _ ↦ hmeas a, fun a _ P hP ↦ hint a P hP,
    fun P hP ↦ (hcont P hP).continuousOn, fun P hP ↦ ?_,
    fun P hP a₁ _ a₂ _ hle hleft ↦ convex_antitone_left (hconv P hP) (hmin_bdd P hP).1
      (fun m hm b ↦ hm.2 b (Set.mem_univ b)) hle hleft,
    fun P hP a₁ _ a₂ _ hle hright ↦ convex_monotone_right (hconv P hP) (hmin_bdd P hP).1
      (fun m hm b ↦ hm.2 b (Set.mem_univ b)) hle hright⟩
  obtain ⟨⟨m₀, hm₀⟩, hlo, hhi⟩ := hmin_bdd P hP
  have hsub : minimizerSet L Set.univ P ⊆ Set.Icc (sInf (minimizerSet L Set.univ P))
      (sSup (minimizerSet L Set.univ P)) := fun m hm ↦ ⟨csInf_le hlo hm, le_csSup hhi hm⟩
  have heq : minimizerSet L Set.univ P = {a : ℝ | expectedLoss L a P ≤ expectedLoss L m₀ P} := by
    ext a; simp only [mem_minimizerSet_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ha ↦ ha m₀ trivial, fun ha b _ ↦ ha.trans (hm₀.2 b (Set.mem_univ b))⟩
  have hclosed : IsClosed (minimizerSet L Set.univ P) := by
    rw [heq]; exact isClosed_le (hcont P hP) continuous_const
  have hord : (minimizerSet L Set.univ P).OrdConnected := by
    rw [heq]; simpa only [Set.mem_univ, true_and] using
      ((hconv P hP).convex_le (expectedLoss L m₀ P)).ordConnected
  exact ⟨isCompact_Icc.of_isClosed_subset hclosed hsub, ⟨m₀, hm₀⟩, hord⟩

private lemma isStrictlyConsistentLoss_mono_set {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S₁ S₂ : Set (ProbabilityMeasure ↥O)} (h : IsStrictlyConsistentLoss L A S₂) (hsub : S₁ ⊆ S₂) :
    IsStrictlyConsistentLoss L A S₁ :=
  ⟨⟨h.1.1, h.1.2.1, fun a ha P hP ↦ h.1.2.2.1 a ha P (hsub hP),
    fun P hP ↦ h.1.2.2.2.1 P (hsub hP), fun P hP ↦ h.1.2.2.2.2.1 P (hsub hP),
    fun P hP ↦ h.1.2.2.2.2.2.1 P (hsub hP), fun P hP ↦ h.1.2.2.2.2.2.2 P (hsub hP)⟩,
    fun P hP ↦ h.2 P (hsub hP)⟩

private lemma isStrictlyConsistentLoss_add_const
    {L₁ L₂ : ℝ → ↥(Set.univ : Set ℝ) → ℝ} {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (h1 : IsStrictlyConsistentLoss L₁ Set.univ S) (hmeas : ∀ a : ℝ, Measurable (L₂ a))
    (hint : ∀ a : ℝ, ∀ P ∈ S, Integrable (L₂ a) (P : Measure ↥(Set.univ : Set ℝ)))
    {C : ProbabilityMeasure ↥(Set.univ : Set ℝ) → ℝ}
    (hdiff : ∀ P ∈ S, ∀ a : ℝ, expectedLoss L₂ a P = expectedLoss L₁ a P + C P) :
    IsStrictlyConsistentLoss L₂ Set.univ S := by
  have hmin_eq : ∀ P ∈ S, minimizerSet L₂ Set.univ P = minimizerSet L₁ Set.univ P := by
    intro P hP; ext a; simp only [mem_minimizerSet_iff, Set.mem_univ, true_and, hdiff P hP]
    constructor <;> intro h b _ <;> linarith [h b trivial]
  refine ⟨⟨ordConnected_univ, fun a _ ↦ hmeas a, fun a _ P hP ↦ hint a P hP,
      fun P hP ↦ ?_, fun P hP ↦ ?_,
      fun P hP a₁ _ a₂ _ hle hleft ↦ ?_, fun P hP a₁ _ a₂ _ hle hright ↦ ?_⟩, fun P hP ↦ ?_⟩
  · have : (fun a ↦ expectedLoss L₂ a P) = fun a ↦ expectedLoss L₁ a P + C P := funext (hdiff P hP)
    rw [this]; exact (h1.1.2.2.2.1 P hP).add continuousOn_const
  · rw [hmin_eq P hP]; exact h1.1.2.2.2.2.1 P hP
  · rw [hmin_eq P hP] at hleft; rw [hdiff P hP a₁, hdiff P hP a₂]
    linarith [h1.1.2.2.2.2.2.1 P hP a₁ (Set.mem_univ a₁) a₂ (Set.mem_univ a₂) hle hleft]
  · rw [hmin_eq P hP] at hright; rw [hdiff P hP a₁, hdiff P hP a₂]
    linarith [h1.1.2.2.2.2.2.2 P hP a₁ (Set.mem_univ a₁) a₂ (Set.mem_univ a₂) hle hright]
  · rw [hmin_eq P hP]; exact h1.2 P hP

end PrivateHelpers

/-! ### Section 3: Variance and Expected Shortfall (`\label{ex:varianceES}`) -/

section VarianceAndExpectedShortfall

/-- The squared error loss function $L(a, y) = (a - y)^2$ (`\label{ex:varianceES}`, line 675). -/
def squaredLoss (a y : ℝ) : ℝ := (a - y) ^ 2
/-- Definitional unfolding of `squaredLoss`. -/
theorem squaredLoss_def : squaredLoss = fun a y : ℝ ↦ (a - y) ^ 2 := rfl
/-- Evaluation formula for `squaredLoss`. -/
@[simp, grind =]
theorem squaredLoss_apply (a y : ℝ) : squaredLoss a y = (a - y) ^ 2 := rfl

/-- Bias-variance decomposition of expected squared loss on
`momentProbaSet (fun y : ℝ ↦ y ^ 2)`. -/
theorem expectedLoss_squaredLoss_eq {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈
      momentProbaSet (fun y : ℝ ↦ y ^ 2)) (a : ℝ) :
    expectedLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ squaredLoss a y.1) a P =
      varianceFunctional (P.map Subtype.val) + (a - meanFunctional (P.map Subtype.val)) ^ 2 := by
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) ((P.map Subtype.val : ProbabilityMeasure ℝ) :
      Measure ℝ) := hP
  have h1 := integrable_id_of_sq h2; set μ := meanFunctional (P.map Subtype.val)
  rw [expectedLoss_apply, integral_univ_eq]
  have hexp : (fun y : ℝ ↦ squaredLoss a y) =
      fun y : ℝ ↦ (y - μ) ^ 2 + (2 * (μ - a) * y + (a ^ 2 - μ ^ 2)) := by
    ext y; simp only [squaredLoss_apply]; ring
  have hvar : Integrable (fun y : ℝ ↦ (y - μ) ^ 2) (P.map Subtype.val : Measure ℝ) := by
    have : (fun y : ℝ ↦ (y - μ) ^ 2) = fun y : ℝ ↦ y ^ 2 - 2 * μ * y + μ ^ 2 := by ext y; ring
    rw [this]; exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  have hlin : Integrable (fun y : ℝ ↦ 2 * (μ - a) * y + (a ^ 2 - μ ^ 2))
      (P.map Subtype.val : Measure ℝ) := (h1.const_mul _).add (integrable_const _)
  rw [hexp, integral_add hvar hlin, integral_add (h1.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  change varianceFunctional (P.map Subtype.val) + (2 * (μ - a) * μ + (a ^ 2 - μ ^ 2)) = _
  ring

/-- **Strict consistency of squared loss (`\label{ex:varianceES}`).** -/
theorem isStrictlyConsistentLoss_squaredLoss :
    IsStrictlyConsistentLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ squaredLoss a y.1) Set.univ
      {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈
          momentProbaSet (fun y : ℝ ↦ y ^ 2)} := by
  let L : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦ squaredLoss a y.1
  let S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ)) :=
    {P | P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ y ^ 2)}
  have hmin_eq : ∀ P ∈ S, minimizerSet L Set.univ P = {meanFunctional (P.map Subtype.val)} := by
    intro P hP; ext a
    simp only [mem_minimizerSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · intro hmin; have h0 := hmin (meanFunctional (P.map Subtype.val)) trivial
      rw [expectedLoss_squaredLoss_eq hP, expectedLoss_squaredLoss_eq hP, sub_self] at h0
      have hsq : (a - meanFunctional (P.map Subtype.val)) ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    · rintro rfl b _; rw [expectedLoss_squaredLoss_eq hP, expectedLoss_squaredLoss_eq hP, sub_self]
      linarith [sq_nonneg (b - meanFunctional (P.map Subtype.val))]
  refine ⟨⟨ordConnected_univ,
      fun a _ ↦ (measurable_const.sub measurable_subtype_coe).pow_const 2,
      fun a _ P hP ↦ ?_, fun P hP ↦ ?_, fun P hP ↦ ?_,
      fun P hP a₁ _ a₂ _ hle hleft ↦ ?_, fun P hP a₁ _ a₂ _ hle hright ↦ ?_⟩, fun P hP ↦ ?_⟩
  · rw [integrable_univ_iff]
    have h2 : Integrable (fun y : ℝ ↦ y ^ 2) ((P.map Subtype.val : ProbabilityMeasure ℝ) :
        Measure ℝ) := hP
    have hexp : squaredLoss a = fun y : ℝ ↦ a ^ 2 - 2 * a * y + y ^ 2 := by
      ext y; simp only [squaredLoss_apply]; ring
    rw [hexp]; exact ((integrable_const _).sub ((integrable_id_of_sq h2).const_mul _)).add h2
  · have : (fun a ↦ expectedLoss L a P) = fun a ↦
        varianceFunctional (P.map Subtype.val) + (a - meanFunctional (P.map Subtype.val)) ^ 2 :=
      funext (expectedLoss_squaredLoss_eq hP)
    rw [this]; fun_prop
  · rw [hmin_eq P hP]; exact ⟨isCompact_singleton, Set.singleton_nonempty _, ordConnected_singleton⟩
  · rw [hmin_eq P hP] at hleft
    have ha₂ : a₂ ≤ meanFunctional (P.map Subtype.val) := hleft _ (Set.mem_singleton _)
    rw [expectedLoss_squaredLoss_eq hP a₁, expectedLoss_squaredLoss_eq hP a₂]; nlinarith
  · rw [hmin_eq P hP] at hright
    have ha₁ : meanFunctional (P.map Subtype.val) ≤ a₁ := hright _ (Set.mem_singleton _)
    rw [expectedLoss_squaredLoss_eq hP a₁, expectedLoss_squaredLoss_eq hP a₂]; nlinarith
  · rw [hmin_eq P hP]; exact Set.subsingleton_singleton

/-- On `momentProbaSet (fun y : ℝ ↦ y ^ 2)`, `bayesRiskFunctional` of `squaredLoss` coincides with
`varianceFunctional`. -/
theorem bayesRiskFunctional_squaredLoss_eq_varianceFunctional
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈
      momentProbaSet (fun y : ℝ ↦ y ^ 2)) :
    bayesRiskFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ squaredLoss a y.1) Set.univ P =
      varianceFunctional (P.map Subtype.val) := by
  let L : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦ squaredLoss a y.1
  have hmem := lowerElicitedFunctional_mem_minimizerSet isStrictlyConsistentLoss_squaredLoss.1 hP
  have hmean : lowerElicitedFunctional L Set.univ P = meanFunctional (P.map Subtype.val) := by
    have h0 := hmem.2 (meanFunctional (P.map Subtype.val)) (Set.mem_univ _)
    rw [expectedLoss_squaredLoss_eq hP, expectedLoss_squaredLoss_eq hP, sub_self] at h0
    have hsq : (lowerElicitedFunctional L Set.univ P -
        meanFunctional (P.map Subtype.val)) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  rw [bayesRiskFunctional_apply, expectedLoss_squaredLoss_eq hP, hmean, sub_self]; ring

/-- **Measurability of variance via elicitability (`\label{ex:varianceES}`, line 677).** -/
theorem measurable_varianceFunctional_via_elicitability {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ momentProbaSet (fun y : ℝ ↦ y ^ 2)) :
    Measurable (fun P : ↥S ↦ varianceFunctional P.1) := by
  have hm := measurable_pullback_univ
    (measurable_bayesRiskFunctional isStrictlyConsistentLoss_squaredLoss.1) hS
  have heq : (fun P : ↥S ↦ varianceFunctional P.1) = fun P : ↥S ↦ bayesRiskFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ squaredLoss a y.1) Set.univ (toUnivProba P.1) := by
    ext P; have hmem : (toUnivProba P.1).map Subtype.val ∈ momentProbaSet (fun y : ℝ ↦ y ^ 2) := by
      rw [toUnivProba_map_val]; exact hS P.2
    rw [bayesRiskFunctional_squaredLoss_eq_varianceFunctional hmem, toUnivProba_map_val]
  rw [heq]; exact hm

/-- Rockafellar–Uryasev excess-loss scoring function
$L_\alpha(a, y) = a + (1 - \alpha)^{-1} \max(y - a, 0)$ (`\label{ex:varianceES}`, line 680). -/
noncomputable def ruLoss (α a y : ℝ) : ℝ := a + (1 - α)⁻¹ * max (y - a) 0
/-- Definitional unfolding of `ruLoss`. -/
theorem ruLoss_def (α : ℝ) : ruLoss α = fun a y : ℝ ↦ a + (1 - α)⁻¹ * max (y - a) 0 := rfl
/-- Evaluation formula for `ruLoss`. -/
@[simp, grind =]
theorem ruLoss_apply (α a y : ℝ) : ruLoss α a y = a + (1 - α)⁻¹ * max (y - a) 0 := rfl

/-- Expected Rockafellar–Uryasev loss coincides with `ProbabilityTheory.rockafellarUryasevObj`. -/
theorem expectedLoss_ruLoss_eq_rockafellarUryasevObj (α a : ℝ)
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) :
    expectedLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ ruLoss α a y.1) a P =
      rockafellarUryasevObj (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : Measure ℝ) α a := by
  have h1 : Integrable (fun y : ℝ ↦ y)
      ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
  have hmax : Integrable (fun y : ℝ ↦ max (y - a) 0)
      ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) :=
    (h1.sub (integrable_const a)).sup (integrable_zero _ _ _)
  rw [expectedLoss_apply, integral_univ_eq, rockafellarUryasevObj_apply]
  simp only [ruLoss_apply]
  rw [integral_add (integrable_const a) (hmax.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]

/-- **Consistency of Rockafellar–Uryasev loss (`\label{ex:varianceES}`, line 680).** -/
theorem isConsistentLoss_ruLoss {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsConsistentLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ ruLoss α a y.1) Set.univ
      {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ} := by
  refine consistent_of_convexOn_univ (fun _ ↦ measurable_const.add
      (((measurable_subtype_coe.sub measurable_const).max measurable_const).const_mul _))
    (fun a P hP ↦ ?_) (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · rw [integrable_univ_iff]
    have h1 : Integrable (fun y : ℝ ↦ y)
        ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    exact (integrable_const a).add
      (((h1.sub (integrable_const a)).sup (integrable_zero _ _ _)).const_mul _)
  · have : (fun a ↦ expectedLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ ruLoss α a y.1) a P) =
        rockafellarUryasevObj (P.map Subtype.val : Measure ℝ) α :=
      funext (expectedLoss_ruLoss_eq_rockafellarUryasevObj α · hP)
    rw [this]; exact convexOn_rockafellarUryasevObj hP hα
  · have h1 : Integrable (fun y : ℝ ↦ y)
        ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have hinv_gt : 1 < (1 - α)⁻¹ := (one_lt_inv₀ h1α).mpr (by linarith [hα.1])
    set mStar := expectedShortfall ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) α
    have ha_le : ∀ a ∈ minimizerSet (fun a (y : ↥(Set.univ : Set ℝ)) ↦ ruLoss α a y.1) Set.univ P,
        a + (1 - α)⁻¹ * ∫ y, max (y - a) 0 ∂(P.map Subtype.val : Measure ℝ) ≤ mStar := by
      intro a ha; have h0 := ha.2 (valueAtRisk (P.map Subtype.val : Measure ℝ) α) (Set.mem_univ _)
      rwa [expectedLoss_ruLoss_eq_rockafellarUryasevObj α _ hP,
        expectedLoss_ruLoss_eq_rockafellarUryasevObj α _ hP,
        rockafellarUryasevObj_valueAtRisk h1 hα, rockafellarUryasevObj_apply] at h0
    refine ⟨⟨valueAtRiskFunctional α (P.map Subtype.val), ?_⟩,
      ⟨((1 - α)⁻¹ * (∫ y, y ∂(P.map Subtype.val : Measure ℝ)) - mStar) / ((1 - α)⁻¹ - 1),
        fun a ha ↦ ?_⟩, ⟨mStar, fun a ha ↦ ?_⟩⟩
    · simp only [mem_minimizerSet_iff, Set.mem_univ, true_and,
        expectedLoss_ruLoss_eq_rockafellarUryasevObj α _ hP, valueAtRiskFunctional_apply]
      rw [rockafellarUryasevObj_valueAtRisk h1 hα]
      exact fun b _ ↦ expectedShortfall_le_rockafellarUryasevObj h1 hα b
    · have hle := ha_le a ha
      have hlin : ∫ y, (y - a) ∂(P.map Subtype.val : Measure ℝ) =
          (∫ y, y ∂(P.map Subtype.val : Measure ℝ)) - a := by
        rw [integral_sub h1 (integrable_const a), integral_const, probReal_univ, one_smul]
      have hint_le : (∫ y, y ∂(P.map Subtype.val : Measure ℝ)) - a ≤
          ∫ y, max (y - a) 0 ∂(P.map Subtype.val : Measure ℝ) := by
        rw [← hlin]; exact integral_mono (h1.sub (integrable_const a))
          ((h1.sub (integrable_const a)).sup (integrable_zero _ _ _)) fun y ↦ le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h1α.le)
      rw [div_le_iff₀ (sub_pos.mpr hinv_gt)]; nlinarith
    · have hle := ha_le a ha
      have hnonneg : 0 ≤ (1 - α)⁻¹ * ∫ y, max (y - a) 0 ∂(P.map Subtype.val : Measure ℝ) :=
        mul_nonneg (inv_nonneg.mpr h1α.le) (integral_nonneg fun _ ↦ le_max_right _ _)
      linarith

/-- `bayesRiskFunctional` of `ruLoss α` coincides with `ProbabilityTheory.expectedShortfall`. -/
theorem bayesRiskFunctional_ruLoss_eq_expectedShortfall {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) :
    bayesRiskFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ ruLoss α a y.1) Set.univ P =
      expectedShortfall (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : Measure ℝ) α := by
  have hmem := lowerElicitedFunctional_mem_minimizerSet (isConsistentLoss_ruLoss hα) hP
  have hle₁ := hmem.2 (valueAtRisk (P.map Subtype.val : Measure ℝ) α) (Set.mem_univ _)
  rw [expectedLoss_ruLoss_eq_rockafellarUryasevObj α _ hP,
    expectedLoss_ruLoss_eq_rockafellarUryasevObj α _ hP,
    rockafellarUryasevObj_valueAtRisk hP hα] at hle₁
  rw [bayesRiskFunctional_apply, expectedLoss_ruLoss_eq_rockafellarUryasevObj α _ hP]
  exact le_antisymm hle₁ (expectedShortfall_le_rockafellarUryasevObj hP hα _)

/-- **Measurability of Expected Shortfall via elicitability (`\label{ex:varianceES}`).** -/
theorem measurable_expectedShortfall_via_elicitability {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S ↦ expectedShortfall (P.1 : Measure ℝ) α) := by
  have hm := measurable_pullback_univ
    (measurable_bayesRiskFunctional (isConsistentLoss_ruLoss hα)) hS
  have heq : (fun P : ↥S ↦ expectedShortfall (P.1 : Measure ℝ) α) = fun P : ↥S ↦
      bayesRiskFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ ruLoss α a y.1) Set.univ
        (toUnivProba P.1) := by
    ext P; have hmem : (toUnivProba P.1).map Subtype.val ∈ integrableProbaSet ℝ := by
      rw [toUnivProba_map_val]; exact hS P.2
    rw [bayesRiskFunctional_ruLoss_eq_expectedShortfall hα hmem, toUnivProba_map_val]
  rw [heq]; exact hm

end VarianceAndExpectedShortfall

/-! ### Section 4: Expectiles and generalized $\tau$-quantiles -/

section ExpectilesAndGeneralizedQuantiles

/-- Asymmetric piecewise quadratic expectile loss $L_\tau(a, y) = |\mathbf{1}\{y \le a\} - \tau|
(a - y)^2$ (line 665). -/
noncomputable def expectileLoss (τ a y : ℝ) : ℝ :=
  |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2
/-- Definitional unfolding of `expectileLoss`. -/
theorem expectileLoss_def (τ : ℝ) :
    expectileLoss τ = fun a y : ℝ ↦ |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2 := rfl
/-- Evaluation formula for `expectileLoss`. -/
@[simp, grind =]
theorem expectileLoss_apply (τ a y : ℝ) :
    expectileLoss τ a y = |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2 := rfl

/-- Modified expectile loss $\widetilde{L}_\tau(a, y) = L_\tau(a, y) - L_\tau(0, y)$ (line 666). -/
noncomputable def modifiedExpectileLoss (τ a y : ℝ) : ℝ :=
  expectileLoss τ a y - expectileLoss τ 0 y
/-- Definitional unfolding of `modifiedExpectileLoss`. -/
theorem modifiedExpectileLoss_def (τ : ℝ) :
    modifiedExpectileLoss τ = fun a y : ℝ ↦ expectileLoss τ a y - expectileLoss τ 0 y := rfl
/-- Evaluation formula for `modifiedExpectileLoss`. -/
@[simp, grind =]
theorem modifiedExpectileLoss_apply (τ a y : ℝ) :
    modifiedExpectileLoss τ a y = expectileLoss τ a y - expectileLoss τ 0 y := rfl

private lemma abs_ind_Iic_sub_le {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a y : ℝ) :
    |Set.indicator (Set.Iic a) 1 y - τ| ≤ 1 := by
  by_cases hya : y ∈ Set.Iic a
  · simp only [Set.indicator_of_mem hya, Pi.one_apply, abs_of_pos (sub_pos.mpr hτ.2)]
    linarith [hτ.1]
  · simp only [Set.indicator_of_notMem hya, zero_sub, abs_neg, abs_of_pos hτ.1]; exact hτ.2.le

private lemma expectileLoss_of_le {τ a y : ℝ} (hτ : τ < 1) (hy : y ≤ a) :
    expectileLoss τ a y = (1 - τ) * (a - y) ^ 2 := by
  simp only [expectileLoss_apply, Set.indicator_of_mem (Set.mem_Iic.mpr hy), Pi.one_apply,
    abs_of_pos (sub_pos.mpr hτ)]

private lemma expectileLoss_of_gt {τ a y : ℝ} (hτ : 0 < τ) (hy : a < y) :
    expectileLoss τ a y = τ * (a - y) ^ 2 := by
  simp only [expectileLoss_apply, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy),
    zero_sub, abs_neg, abs_of_pos hτ]

private lemma measurable_expectileLoss (τ a : ℝ) : Measurable (fun y : ℝ ↦ expectileLoss τ a y) :=
  (continuous_abs.measurable.comp
    ((measurable_const.indicator measurableSet_Iic).sub measurable_const)).mul
    ((measurable_const.sub measurable_id).pow_const 2)

private lemma abs_modifiedExpectileLoss_le {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a y : ℝ) :
    |modifiedExpectileLoss τ a y| ≤ 2 * a ^ 2 + 2 * |a| * |y| := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h_le_abs : -(|a| * |y|) ≤ a * y ∧ a * y ≤ |a| * |y| := by
    rw [← abs_mul a y]; exact ⟨neg_abs_le _, le_abs_self _⟩
  have habs_quad : |a ^ 2 - 2 * a * y| ≤ 2 * a ^ 2 + 2 * |a| * |y| := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, abs_nonneg a, abs_nonneg y]
  rcases le_or_gt y a with hya | hya <;> rcases le_or_gt y 0 with hy0 | hy0
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_le hτ.2 hy0,
      show (1 - τ) * (a - y) ^ 2 - (1 - τ) * (0 - y) ^ 2 = (1 - τ) * (a ^ 2 - 2 * a * y) by ring,
      abs_mul, abs_of_pos h1τ]
    nlinarith [hτ.1, abs_nonneg (a ^ 2 - 2 * a * y)]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_gt hτ.1 hy0,
      show (1 - τ) * (a - y) ^ 2 - τ * (0 - y) ^ 2 =
        (1 - τ) * (a ^ 2 - 2 * a * y) + (1 - 2 * τ) * y ^ 2 by ring, abs_le]
    have hy_sq : y ^ 2 ≤ a ^ 2 := by nlinarith
    constructor <;> nlinarith [hτ.1, sq_nonneg a, sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_le hτ.2 hy0,
      show τ * (a - y) ^ 2 - (1 - τ) * (0 - y) ^ 2 =
        τ * (a ^ 2 - 2 * a * y) - (1 - 2 * τ) * y ^ 2 by ring, abs_le]
    have hy_sq : y ^ 2 ≤ a ^ 2 := by nlinarith
    constructor <;> nlinarith [hτ.1, sq_nonneg a, sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_gt hτ.1 hy0,
      show τ * (a - y) ^ 2 - τ * (0 - y) ^ 2 = τ * (a ^ 2 - 2 * a * y) by ring,
      abs_mul, abs_of_pos hτ.1]
    nlinarith [hτ.2, abs_nonneg (a ^ 2 - 2 * a * y)]

private lemma modifiedExpectileLoss_ge {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a y : ℝ) :
    min (1 - τ) τ * a ^ 2 - 3 * |a| * |y| ≤ modifiedExpectileLoss τ a y := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h1τ_le : 1 - τ ≤ 1 := by linarith [hτ.1]
  have hca1 : min (1 - τ) τ * a ^ 2 ≤ (1 - τ) * a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg a)
  have hca2 : min (1 - τ) τ * a ^ 2 ≤ τ * a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg a)
  have h_le_abs : a * y ≤ |a| * |y| := abs_mul a y ▸ le_abs_self _
  have hay1 : (1 - τ) * (a * y) ≤ |a| * |y| := by
    rcases le_or_gt (a * y) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos h1τ.le h).trans
        (mul_nonneg (abs_nonneg a) (abs_nonneg y))
    · exact (mul_le_mul_of_nonneg_right h1τ_le h.le).trans (by linarith)
  have hay2 : τ * (a * y) ≤ |a| * |y| := by
    rcases le_or_gt (a * y) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hτ.1.le h).trans
        (mul_nonneg (abs_nonneg a) (abs_nonneg y))
    · exact (mul_le_mul_of_nonneg_right hτ.2.le h.le).trans (by linarith)
  rcases le_or_gt y a with hya | hya <;> rcases le_or_gt y 0 with hy0 | hy0
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_le hτ.2 hy0]
    nlinarith [abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_gt hτ.1 hy0]
    have hy_sq : y ^ 2 ≤ |a| * |y| := by
      rw [abs_of_pos (hy0.trans_le hya), abs_of_pos hy0]; nlinarith
    nlinarith [sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_le hτ.2 hy0]
    have hy_sq : y ^ 2 ≤ |a| * |y| := by
      rw [abs_of_neg (hya.trans_le hy0), abs_of_nonpos hy0]; nlinarith
    nlinarith [sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_gt hτ.1 hy0]
    nlinarith [abs_nonneg a, abs_nonneg y]

private lemma convexOn_sq_max_linear (k b : ℝ) :
    ConvexOn ℝ Set.univ (fun a : ℝ ↦ (max (k * a + b) 0) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : k * (α * u + β * v) + b = α * (k * u + b) + β * (k * v + b) := by
    calc k * (α * u + β * v) + b = k * (α * u + β * v) + (α + β) * b := by rw [hαβ, one_mul]
      _ = α * (k * u + b) + β * (k * v + b) := by ring
  have hmax : max (k * (α * u + β * v) + b) 0 ≤ α * max (k * u + b) 0 + β * max (k * v + b) 0 := by
    rw [hlin]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
      (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
  have h1 : (max (k * (α * u + β * v) + b) 0) ^ 2 ≤
      (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hdiff : (α * (max (k * u + b) 0) ^ 2 + β * (max (k * v + b) 0) ^ 2) -
      (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2 =
      α * β * (max (k * u + b) 0 - max (k * v + b) 0) ^ 2 := by
    calc (α * (max (k * u + b) 0) ^ 2 + β * (max (k * v + b) 0) ^ 2) -
          (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2
        = (α + β) * (α * (max (k * u + b) 0) ^ 2 + β * (max (k * v + b) 0) ^ 2) -
            (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2 := by rw [hαβ, one_mul]
      _ = α * β * (max (k * u + b) 0 - max (k * v + b) 0) ^ 2 := by ring
  have hnn : 0 ≤ α * β * (max (k * u + b) 0 - max (k * v + b) 0) ^ 2 :=
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
  linarith

private lemma modifiedExpectileLoss_strong_convex {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (a₁ a₂ y : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    modifiedExpectileLoss τ ((1 - t) * a₁ + t * a₂) y ≤
      (1 - t) * modifiedExpectileLoss τ a₁ y + t * modifiedExpectileLoss τ a₂ y -
        min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 := by
  set c := min (1 - τ) τ
  have hc1 : 0 ≤ (1 - τ) - c := sub_nonneg.mpr (min_le_left _ _)
  have hc2 : 0 ≤ τ - c := sub_nonneg.mpr (min_le_right _ _)
  let h : ℝ → ℝ := fun a ↦ modifiedExpectileLoss τ a y - c * (a - y) ^ 2
  have hh_eq : ∀ a : ℝ, h a + expectileLoss τ 0 y =
      max (((1 - τ) - c) * (max (1 * a + (-y)) 0) ^ 2)
        ((τ - c) * (max ((-1) * a + y) 0) ^ 2) := by
    intro a; dsimp only [h]; rw [modifiedExpectileLoss_apply]
    rw [show 1 * a + (-y) = a - y by ring, show (-1) * a + y = y - a by ring]
    rcases le_or_gt y a with hya | hya
    · rw [expectileLoss_of_le hτ.2 hya, max_eq_left (sub_nonneg.mpr hya),
        max_eq_right (sub_nonpos.mpr hya)]
      have hnn : 0 ≤ ((1 - τ) - c) * (a - y) ^ 2 := mul_nonneg hc1 (sq_nonneg _)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      rw [max_eq_left hnn]; ring
    · rw [expectileLoss_of_gt hτ.1 hya, max_eq_right (sub_nonpos.mpr hya.le),
        max_eq_left (sub_nonneg.mpr hya.le)]
      have hnn : 0 ≤ (τ - c) * (y - a) ^ 2 := mul_nonneg hc2 (sq_nonneg _)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      rw [max_eq_right hnn]; ring
  have hh_conv := (((convexOn_sq_max_linear 1 (-y)).smul hc1).sup
    ((convexOn_sq_max_linear (-1) y).smul hc2)).2
      (Set.mem_univ a₁) (Set.mem_univ a₂) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [Pi.sup_apply, smul_eq_mul] at hh_conv
  rw [← hh_eq, ← hh_eq, ← hh_eq] at hh_conv; dsimp only [h] at hh_conv
  have hquad : c * ((1 - t) * a₁ + t * a₂ - y) ^ 2 =
      (1 - t) * (c * (a₁ - y) ^ 2) + t * (c * (a₂ - y) ^ 2) - c * t * (1 - t) * (a₁ - a₂) ^ 2 := by
    ring
  linarith

private lemma integrable_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ)
    {P : ProbabilityMeasure ℝ} (hP : P ∈ integrableProbaSet ℝ) :
    Integrable (modifiedExpectileLoss τ a) (P : Measure ℝ) := by
  have h1 : Integrable id (P : Measure ℝ) := hP
  refine Integrable.mono' ((integrable_const (2 * a ^ 2)).add (h1.norm.const_mul (2 * |a|)))
    ((measurable_expectileLoss τ a).sub (measurable_expectileLoss τ 0)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  simpa only [Pi.add_apply, Real.norm_eq_abs, id_eq] using abs_modifiedExpectileLoss_le hτ a y

/-- **Strict consistency of modified expectile loss (`Section \ref{sec:elicitable}`, line 666).** -/
theorem isStrictlyConsistentLoss_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictlyConsistentLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ modifiedExpectileLoss τ a y.1)
      Set.univ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ} := by
  let L : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦ modifiedExpectileLoss τ a y.1
  let S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ)) :=
    {P | P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ}
  have hint : ∀ a : ℝ, ∀ P ∈ S, Integrable (L a) (P : Measure ↥(Set.univ : Set ℝ)) :=
    fun a P hP ↦ (integrable_univ_iff P _).mpr (integrable_modifiedExpectileLoss hτ a hP)
  have hstrong : ∀ P ∈ S, ∀ a₁ a₂ t : ℝ, 0 ≤ t → t ≤ 1 →
      expectedLoss L ((1 - t) * a₁ + t * a₂) P ≤
        (1 - t) * expectedLoss L a₁ P + t * expectedLoss L a₂ P -
          min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 := by
    intro P hP a₁ a₂ t ht0 ht1
    rw [expectedLoss_apply, expectedLoss_apply, expectedLoss_apply, integral_univ_eq,
      integral_univ_eq, integral_univ_eq]
    have ha1 := (integrable_modifiedExpectileLoss hτ a₁ hP).const_mul (1 - t)
    have ha2 := (integrable_modifiedExpectileLoss hτ a₂ hP).const_mul t
    have hrhs : ((1 - t) * ∫ y, modifiedExpectileLoss τ a₁ y ∂(P.map Subtype.val : Measure ℝ)) +
        (t * ∫ y, modifiedExpectileLoss τ a₂ y ∂(P.map Subtype.val : Measure ℝ)) -
        min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 =
        ∫ y, ((1 - t) * modifiedExpectileLoss τ a₁ y + t * modifiedExpectileLoss τ a₂ y -
          min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2) ∂(P.map Subtype.val : Measure ℝ) := by
      rw [integral_sub (f := fun y ↦ (1 - t) * modifiedExpectileLoss τ a₁ y +
            t * modifiedExpectileLoss τ a₂ y)
          (g := fun _ ↦ min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2)
          (ha1.add ha2) (integrable_const _),
        integral_add ha1 ha2, integral_const_mul, integral_const_mul, integral_const,
        probReal_univ, one_smul]
    rw [hrhs]
    exact integral_mono (integrable_modifiedExpectileLoss hτ _ hP)
      ((ha1.add ha2).sub (integrable_const _))
      fun y ↦ modifiedExpectileLoss_strong_convex hτ a₁ a₂ y ht0 ht1
  have hconv : ∀ P ∈ S, ConvexOn ℝ Set.univ (fun a ↦ expectedLoss L a P) := by
    intro P hP; refine ⟨convex_univ, fun a₁ _ a₂ _ α β hα hβ hαβ ↦ ?_⟩
    have hα_eq : α = 1 - β := by linarith
    have hβ1 : β ≤ 1 := by linarith
    subst hα_eq; simp only [smul_eq_mul]
    have hnn : 0 ≤ min (1 - τ) τ * β * (1 - β) * (a₁ - a₂) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_min (sub_pos.mpr hτ.2).le hτ.1.le) hβ)
        (sub_nonneg.mpr hβ1)) (sq_nonneg _)
    linarith [hstrong P hP a₁ a₂ β hβ hβ1]
  refine ⟨consistent_of_convexOn_univ
      (fun a ↦ ((measurable_expectileLoss τ a).sub (measurable_expectileLoss τ 0)).comp
        measurable_subtype_coe) hint hconv (fun P hP ↦ ?_), fun P hP m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  · have h1 : Integrable id ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    set c := min (1 - τ) τ; have hc_pos : 0 < c := lt_min (sub_pos.mpr hτ.2) hτ.1
    set M₁ := ∫ y : ℝ, |y| ∂(P.map Subtype.val : Measure ℝ)
    have hM₁ : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
    set R := (3 * M₁ + 1) / c; have hR : 0 < R := div_pos (by linarith) hc_pos
    have hcont : Continuous (fun a ↦ expectedLoss L a P) :=
      continuousOn_univ.mp ((hconv P hP).continuousOn isOpen_univ)
    obtain ⟨m₀, _, hm₀⟩ := isCompact_Icc (a := -R) (b := R).exists_isMinOn
      (Set.nonempty_Icc.mpr (by linarith)) hcont.continuousOn
    have hg0 : expectedLoss L 0 P = 0 := by
      simp [L, expectedLoss_apply, modifiedExpectileLoss_apply]
    have hcoercive : ∀ a : ℝ, R < |a| → expectedLoss L 0 P < expectedLoss L a P := by
      intro a haR; rw [hg0, expectedLoss_apply, integral_univ_eq]
      have hy_abs : Integrable (fun y : ℝ ↦ |y|) (P.map Subtype.val : Measure ℝ) := h1.norm
      have hlin : ∫ y, (c * a ^ 2 - 3 * |a| * |y|) ∂(P.map Subtype.val : Measure ℝ) =
          c * a ^ 2 - 3 * |a| * M₁ := by
        rw [integral_sub (integrable_const _) (hy_abs.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
      have hlow : c * a ^ 2 - 3 * |a| * M₁ ≤
          ∫ y, modifiedExpectileLoss τ a y ∂(P.map Subtype.val : Measure ℝ) := by
        rw [← hlin]; exact integral_mono ((integrable_const _).sub (hy_abs.const_mul _))
          (integrable_modifiedExpectileLoss hτ a hP) (modifiedExpectileLoss_ge hτ a)
      have ha_pos : 0 < |a| := hR.trans haR
      have hmul : 3 * M₁ + 1 < |a| * c := (div_lt_iff₀ hc_pos).mp haR
      have hsq_abs : a ^ 2 = |a| ^ 2 := (_root_.sq_abs a).symm
      nlinarith
    refine ⟨⟨m₀, Set.mem_univ m₀, fun b _ ↦ ?_⟩, ⟨-R, fun m hm ↦ ?_⟩, ⟨R, fun m hm ↦ ?_⟩⟩
    · by_cases hbR : b ∈ Set.Icc (-R) R
      · exact hm₀ hbR
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hbR
        have hb_abs : R < |b| := by
          rcases hbR with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact hgt
        exact (hm₀ ⟨by linarith, by linarith⟩).trans (hcoercive b hb_abs).le
    · by_contra hlt; push Not at hlt
      exact (hcoercive m (by rw [abs_of_neg (by linarith)]; linarith)).not_ge
        (hm.2 0 (Set.mem_univ 0))
    · by_contra hgt; push Not at hgt
      exact (hcoercive m (by rw [abs_of_pos (by linarith)]; exact hgt)).not_ge
        (hm.2 0 (Set.mem_univ 0))
  · have hc_pos : 0 < min (1 - τ) τ := lt_min (sub_pos.mpr hτ.2) hτ.1
    have hmid := hstrong P hP m₁ m₂ (1 / 2) (by norm_num) (by norm_num)
    have hm_le := hm₁.2 ((1 - 1 / 2) * m₁ + 1 / 2 * m₂) (Set.mem_univ _)
    have hm12 := hm₂.2 m₁ (Set.mem_univ _)
    have hsq_le : min (1 - τ) τ * (1 / 2) * (1 - 1 / 2) * (m₁ - m₂) ^ 2 ≤ 0 := by linarith
    have hsq0 : (m₁ - m₂) ^ 2 = 0 := by have := sq_nonneg (m₁ - m₂); nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- The $\tau$-expectile functional $e_\tau(\mathbb{P})$ on `ProbabilityMeasure ℝ` (line 661). -/
noncomputable def expectileFunctional (τ : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  lowerElicitedFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ modifiedExpectileLoss τ a y.1)
    Set.univ (P.map (MeasurableEquiv.Set.univ ℝ).symm)
/-- Definitional unfolding of `expectileFunctional`. -/
theorem expectileFunctional_def (τ : ℝ) :
    expectileFunctional τ = fun P : ProbabilityMeasure ℝ ↦
      lowerElicitedFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ modifiedExpectileLoss τ a y.1)
        Set.univ (P.map (MeasurableEquiv.Set.univ ℝ).symm) := rfl
/-- Evaluation formula for `expectileFunctional`. -/
@[simp, grind =]
theorem expectileFunctional_apply (τ : ℝ) (P : ProbabilityMeasure ℝ) :
    expectileFunctional τ P =
      lowerElicitedFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ modifiedExpectileLoss τ a y.1)
        Set.univ (P.map (MeasurableEquiv.Set.univ ℝ).symm) := rfl

/-- **Measurability of $\tau$-expectiles (`Section \ref{sec:elicitable}`, line 666).** -/
theorem measurable_expectileFunctional {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S ↦ expectileFunctional τ P.1) :=
  measurable_pullback_univ
    (measurable_lowerElicitedFunctional (isStrictlyConsistentLoss_modifiedExpectileLoss hτ).1) hS

private lemma hasDerivAt_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (y x : ℝ) :
    HasDerivAt (fun a ↦ modifiedExpectileLoss τ a y)
      (2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y)) x := by
  have hsq_d : HasDerivAt (fun a : ℝ ↦ (a - y) ^ 2) (2 * (x - y)) x := by
    have h1 : HasDerivAt (fun a : ℝ ↦ a - y) 1 x := (hasDerivAt_id x).sub_const y
    change HasDerivAt ((fun a : ℝ ↦ a - y) ^ 2) (2 * (x - y)) x
    exact (h1.pow 2).congr_deriv (by simp [two_mul])
  rcases lt_trichotomy y x with hyx | hyx | hxy
  · have h_ev : (fun a ↦ modifiedExpectileLoss τ a y) =ᶠ[𝓝 x]
        fun a ↦ (1 - τ) * (a - y) ^ 2 - expectileLoss τ 0 y := by
      filter_upwards [eventually_gt_nhds hyx] with a ha
      rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 ha.le]
    have hd : HasDerivAt (fun a ↦ (1 - τ) * (a - y) ^ 2 - expectileLoss τ 0 y)
        (2 * (1 - τ) * (x - y)) x :=
      ((hsq_d.const_mul (1 - τ)).sub_const _).congr_deriv (by ring)
    have hval : 2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y) = 2 * (1 - τ) * (x - y) := by
      simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hyx.le), Pi.one_apply,
        abs_of_pos (sub_pos.mpr hτ.2)]
    rw [hval]; exact hd.congr_of_eventuallyEq h_ev
  · subst hyx
    rw [hasDerivAt_iff_tendsto_slope_zero,
      show 2 * |Set.indicator (Set.Iic y) 1 y - τ| * (y - y) = 0 by simp]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hsub : modifiedExpectileLoss τ (y + t) y - modifiedExpectileLoss τ y y =
        |Set.indicator (Set.Iic (y + t)) 1 y - τ| * t ^ 2 := by
      simp [modifiedExpectileLoss_apply, expectileLoss_apply]
    rw [hsub, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (sq_nonneg t)]
    calc |t|⁻¹ * (|Set.indicator (Set.Iic (y + t)) 1 y - τ| * t ^ 2)
        ≤ |t|⁻¹ * (1 * t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_ind_Iic_sub_le hτ (y + t) y) (sq_nonneg _))
            (inv_nonneg.mpr (abs_nonneg _))
      _ = |t| := by rw [← _root_.sq_abs]; field_simp [abs_ne_zero.mpr ht]
  · have h_ev : (fun a ↦ modifiedExpectileLoss τ a y) =ᶠ[𝓝 x]
        fun a ↦ τ * (a - y) ^ 2 - expectileLoss τ 0 y := by
      filter_upwards [eventually_lt_nhds hxy] with a ha
      rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 ha]
    have hd : HasDerivAt (fun a ↦ τ * (a - y) ^ 2 - expectileLoss τ 0 y)
        (2 * τ * (x - y)) x :=
      ((hsq_d.const_mul τ).sub_const _).congr_deriv (by ring)
    have hval : 2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y) = 2 * τ * (x - y) := by
      simp only [Set.indicator_of_notMem (Set.notMem_Iic.mpr hxy), zero_sub, abs_neg,
        abs_of_pos hτ.1]
    rw [hval]; exact hd.congr_of_eventuallyEq h_ev

private lemma diffQuot_modifiedExpectileLoss_bound {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {x h y : ℝ} (hh0 : h ≠ 0) (hh1 : |h| ≤ 1) :
    |(modifiedExpectileLoss τ (x + h) y - modifiedExpectileLoss τ x y) / h| ≤
      2 * (|x| + 1 + |y|) := by
  have hbd : ∀ z ∈ Set.Icc (min x (x + h)) (max x (x + h)),
      ‖deriv (fun a ↦ modifiedExpectileLoss τ a y) z‖ ≤ 2 * (|x| + 1 + |y|) := by
    intro z hz
    rw [(hasDerivAt_modifiedExpectileLoss hτ y z).deriv, Real.norm_eq_abs, abs_mul, abs_mul,
      Nat.abs_ofNat, abs_of_nonneg (abs_nonneg _)]
    have h_abs_h := abs_le.mp hh1; have hx_abs := abs_le.mp (le_rfl : |x| ≤ |x|)
    have hz_abs : |z| ≤ |x| + 1 := by
      rw [abs_le]; have := hz.1; have := hz.2
      have : x - 1 ≤ min x (x + h) := le_min (by linarith) (by linarith)
      have : max x (x + h) ≤ x + 1 := max_le (by linarith) (by linarith)
      constructor <;> linarith
    calc 2 * |Set.indicator (Set.Iic z) 1 y - τ| * |z - y|
        ≤ 2 * 1 * (|x| + 1 + |y|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_ind_Iic_sub_le hτ z y) zero_le_two)
            ((abs_sub z y).trans (add_le_add hz_abs le_rfl)) (abs_nonneg _) (by positivity)
      _ = 2 * (|x| + 1 + |y|) := by ring
  have hmvt := (convex_Icc (min x (x + h)) (max x (x + h))).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_modifiedExpectileLoss hτ y z).differentiableAt) hbd
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  rwa [abs_div, div_le_iff₀ (abs_pos.mpr hh0)]

/-- **Newey–Powell first-order characterization of $\tau$-expectiles (`line 663`).** -/
theorem expectileFunctional_firstOrder_eq {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {P : ProbabilityMeasure ℝ} (hP : P ∈ integrableProbaSet ℝ) :
    τ * ∫ y in Set.Ioi (expectileFunctional τ P), (y - expectileFunctional τ P) ∂(P : Measure ℝ) =
      (1 - τ) * ∫ y in Set.Iic (expectileFunctional τ P),
        (expectileFunctional τ P - y) ∂(P : Measure ℝ) := by
  have h1 : Integrable id (P : Measure ℝ) := hP; set x := expectileFunctional τ P
  have hQ : (toUnivProba P).map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ := by
    rw [toUnivProba_map_val]; exact hP
  have hmin := lowerElicitedFunctional_mem_minimizerSet
    (isStrictlyConsistentLoss_modifiedExpectileLoss hτ).1 hQ
  let g : ℝ → ℝ := fun a ↦ ∫ y : ℝ, modifiedExpectileLoss τ a y ∂(P : Measure ℝ)
  have hx_min : ∀ b : ℝ, g x ≤ g b := fun b ↦ by
    have hb := hmin.2 b (Set.mem_univ b)
    rwa [expectedLoss_apply, integral_univ_eq, toUnivProba_map_val,
      expectedLoss_apply, integral_univ_eq, toUnivProba_map_val] at hb
  let d : ℝ → ℝ := fun y ↦ 2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y)
  have hd_int : Integrable d (P : Measure ℝ) := by
    have hd_meas : Measurable d :=
      (Measurable.const_mul (continuous_abs.measurable.comp
        ((measurable_const.indicator measurableSet_Iic).sub measurable_const)) 2).mul
        (measurable_const.sub measurable_id)
    refine Integrable.mono' ((integrable_const (2 * |x|)).add (h1.norm.const_mul 2))
      hd_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp only [d, Pi.add_apply, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat,
      abs_of_nonneg (abs_nonneg _), id_eq]
    calc 2 * |Set.indicator (Set.Iic x) 1 y - τ| * |x - y|
        ≤ 2 * 1 * (|x| + |y|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_ind_Iic_sub_le hτ x y) zero_le_two)
            (abs_sub x y) (abs_nonneg _) (by positivity)
      _ = 2 * |x| + 2 * |y| := by ring
  have hlim_seq : ∀ u : ℕ → ℝ, (∀ n, u n ≠ 0) → (∀ n, |u n| ≤ 1) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun n ↦ (g (x + u n) - g x) / u n) atTop (𝓝 (∫ y : ℝ, d y ∂(P : Measure ℝ))) := by
    intro u hu_ne hu_le1 hu_tend
    have heq : (fun n ↦ (g (x + u n) - g x) / u n) = fun n ↦
        ∫ y : ℝ, (modifiedExpectileLoss τ (x + u n) y - modifiedExpectileLoss τ x y) / u n
          ∂(P : Measure ℝ) := by
      ext n; dsimp only [g]
      rw [← integral_sub (integrable_modifiedExpectileLoss hτ _ hP)
        (integrable_modifiedExpectileLoss hτ _ hP), integral_div]
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ 2 * (|x| + 1 + |y|))
      (fun n ↦ (((measurable_expectileLoss τ (x + u n)).sub (measurable_expectileLoss τ 0)).sub
        ((measurable_expectileLoss τ x).sub (measurable_expectileLoss τ 0))).div_const
          (u n) |>.aestronglyMeasurable)
      (((integrable_const (|x| + 1)).add h1.norm).const_mul 2)
      (fun n ↦ ae_of_all _ fun y ↦ by
        simpa only [Real.norm_eq_abs] using
          diffQuot_modifiedExpectileLoss_bound hτ (hu_ne n) (hu_le1 n))
      (ae_of_all _ fun y ↦ ?_)
    have hslope := (hasDerivAt_modifiedExpectileLoss hτ y x).tendsto_slope_zero
    simpa only [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_tend (Eventually.of_forall hu_ne))
  let uPos : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have huPos_pos : ∀ n : ℕ, 0 < uPos n := fun _ ↦ by positivity
  have huPos_le1 : ∀ n : ℕ, |uPos n| ≤ 1 := fun n ↦ by
    rw [abs_of_pos (huPos_pos n)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have huPos_tend : Tendsto uPos atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hge0 : 0 ≤ ∫ y : ℝ, d y ∂(P : Measure ℝ) :=
    ge_of_tendsto (hlim_seq uPos (fun n ↦ (huPos_pos n).ne') huPos_le1 huPos_tend)
      (Eventually.of_forall fun n ↦ div_nonneg (sub_nonneg.mpr (hx_min _)) (huPos_pos n).le)
  have hle0 : ∫ y : ℝ, d y ∂(P : Measure ℝ) ≤ 0 :=
    le_of_tendsto (hlim_seq (fun n ↦ -uPos n) (fun n ↦ neg_ne_zero.mpr (huPos_pos n).ne')
        (fun n ↦ by simpa only [abs_neg] using huPos_le1 n)
        (by simpa only [neg_zero] using huPos_tend.neg))
      (Eventually.of_forall fun n ↦ div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx_min _))
        (neg_nonpos.mpr (huPos_pos n).le))
  have hd_zero : ∫ y : ℝ, d y ∂(P : Measure ℝ) = 0 := le_antisymm hle0 hge0
  have hsplit : d = fun y : ℝ ↦ Set.indicator (Set.Iic x) d y + Set.indicator (Set.Ioi x) d y := by
    ext y; by_cases hy : y ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hy), add_zero]
    · push Not at hy; rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hy),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hy), zero_add]
  rw [hsplit, integral_add (hd_int.indicator measurableSet_Iic)
      (hd_int.indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi] at hd_zero
  have hIic : ∫ y in Set.Iic x, d y ∂(P : Measure ℝ) =
      2 * (1 - τ) * ∫ y in Set.Iic x, (x - y) ∂(P : Measure ℝ) := by
    rw [setIntegral_congr_fun (g := fun y ↦ 2 * (1 - τ) * (x - y)) measurableSet_Iic
      (fun y hy ↦ by
        simp only [d, Set.indicator_of_mem hy, Pi.one_apply, abs_of_pos (sub_pos.mpr hτ.2)]),
      integral_const_mul]
  have hIoi : ∫ y in Set.Ioi x, d y ∂(P : Measure ℝ) =
      -(2 * τ * ∫ y in Set.Ioi x, (y - x) ∂(P : Measure ℝ)) := by
    rw [setIntegral_congr_fun (g := fun y ↦ -(2 * τ * (y - x))) measurableSet_Ioi
      (fun y hy ↦ by
        simp only [d, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy), zero_sub, abs_neg,
          abs_of_pos hτ.1]; ring), integral_neg, integral_const_mul]
  rw [hIic, hIoi] at hd_zero; linarith

/-- Generalized $\tau$-quantile loss $L_{\tau, \phi_1, \phi_2}(a, y) = \mathbf{1}\{y \le a\}
(1 - \tau) \phi_1(|a - y|) + \mathbf{1}\{y > a\} \tau \phi_2(|a - y|)$ (line 669). -/
noncomputable def generalizedQuantileLoss (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a y : ℝ) : ℝ :=
  Set.indicator (Set.Iic a) 1 y * (1 - τ) * φ₁ |a - y| +
    Set.indicator (Set.Ioi a) 1 y * τ * φ₂ |a - y|
/-- Definitional unfolding of `generalizedQuantileLoss`. -/
theorem generalizedQuantileLoss_def (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    generalizedQuantileLoss τ φ₁ φ₂ = fun a y : ℝ ↦
      Set.indicator (Set.Iic a) 1 y * (1 - τ) * φ₁ |a - y| +
        Set.indicator (Set.Ioi a) 1 y * τ * φ₂ |a - y| := rfl
/-- Evaluation formula for `generalizedQuantileLoss`. -/
@[simp, grind =]
theorem generalizedQuantileLoss_apply (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a y : ℝ) :
    generalizedQuantileLoss τ φ₁ φ₂ a y =
      Set.indicator (Set.Iic a) 1 y * (1 - τ) * φ₁ |a - y| +
        Set.indicator (Set.Ioi a) 1 y * τ * φ₂ |a - y| := rfl

/-- Measurability of the lower generalized $\tau$-quantile functional via `\label{thm:main}`. -/
theorem measurable_generalizedQuantile_lower {τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hL : IsConsistentLoss
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ S) :
    Measurable (fun P : ↥S ↦ lowerElicitedFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ P.1) :=
  measurable_lowerElicitedFunctional hL

/-- Measurability of the upper generalized $\tau$-quantile functional via `\label{thm:main}`. -/
theorem measurable_generalizedQuantile_upper {τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hL : IsConsistentLoss
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ S) :
    Measurable (fun P : ↥S ↦ upperElicitedFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ P.1) :=
  measurable_upperElicitedFunctional hL

/-- Measurability of the Bayes risk of a generalized $\tau$-quantile loss via `\label{thm:main}`. -/
theorem measurable_generalizedQuantile_bayesRisk {τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hL : IsConsistentLoss
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ S) :
    Measurable (fun P : ↥S ↦ bayesRiskFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ P.1) :=
  measurable_bayesRiskFunctional hL

/-- With $\phi_1(u) = \phi_2(u) = u^2$ and $\tau \in (0, 1)$,
`generalizedQuantileLoss τ (· ^ 2) (· ^ 2)` equals `expectileLoss τ`. -/
theorem generalizedQuantileLoss_sq_eq_expectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (a y : ℝ) :
    generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ 2) (fun u : ℝ ↦ u ^ 2) a y =
      expectileLoss τ a y := by
  rw [generalizedQuantileLoss_apply, _root_.sq_abs]
  rcases le_or_gt y a with hya | hya
  · rw [expectileLoss_of_le hτ.2 hya, Set.indicator_of_mem (Set.mem_Iic.mpr hya),
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr hya)]; simp
  · rw [expectileLoss_of_gt hτ.1 hya, Set.indicator_of_notMem (Set.notMem_Iic.mpr hya),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hya)]; simp

/-- Strict consistency of `generalizedQuantileLoss τ (· ^ 2) (· ^ 2)` on square-integrable
probability measures (line 670). -/
theorem isStrictlyConsistentLoss_generalizedQuantileLoss_sq {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictlyConsistentLoss
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦
        generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ 2) (fun u : ℝ ↦ u ^ 2) a y.1)
      Set.univ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈
          momentProbaSet (fun y : ℝ ↦ y ^ 2)} := by
  have hLeq : (fun a (y : ↥(Set.univ : Set ℝ)) ↦
      generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ 2) (fun u : ℝ ↦ u ^ 2) a y.1) =
      fun a (y : ↥(Set.univ : Set ℝ)) ↦ expectileLoss τ a y.1 := by
    ext a y; exact generalizedQuantileLoss_sq_eq_expectileLoss hτ a y.1
  rw [hLeq]
  have hint_exp : ∀ a : ℝ, ∀ {P : ProbabilityMeasure ℝ},
      P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 2) → Integrable (expectileLoss τ a) (P : Measure ℝ) := by
    intro a P h2
    refine Integrable.mono' ((integrable_const (2 * a ^ 2)).add (h2.norm.const_mul 2))
      (measurable_expectileLoss τ a).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp only [expectileLoss_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (abs_nonneg _), abs_sq]
    have hsq_le : (a - y) ^ 2 ≤ 2 * a ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (a + y)]
    calc |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2
        ≤ 1 * (2 * a ^ 2 + 2 * y ^ 2) :=
          mul_le_mul (abs_ind_Iic_sub_le hτ a y) hsq_le (sq_nonneg _) zero_le_one
      _ = 2 * a ^ 2 + 2 * y ^ 2 := one_mul _
  refine isStrictlyConsistentLoss_add_const
    (isStrictlyConsistentLoss_mono_set (isStrictlyConsistentLoss_modifiedExpectileLoss hτ)
      fun _ hP ↦ integrable_id_of_sq hP)
    (fun a ↦ (measurable_expectileLoss τ a).comp measurable_subtype_coe)
    (fun a _ hP ↦ (integrable_univ_iff _ _).mpr (hint_exp a hP))
    (C := fun P ↦ ∫ y : ℝ, expectileLoss τ 0 y ∂(P.map Subtype.val : Measure ℝ)) fun P hP a ↦ ?_
  rw [expectedLoss_apply, integral_univ_eq, expectedLoss_apply, integral_univ_eq,
    ← integral_add (integrable_modifiedExpectileLoss hτ a (integrable_id_of_sq hP)) (hint_exp 0 hP)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [modifiedExpectileLoss_apply])

end ExpectilesAndGeneralizedQuantiles

/-! ### Section 5: Identifiable functionals (lines 686–688) -/

section IdentifiableFunctionals

/-- Identification (moment) function `V : ℝ → ↥O → ℝ` on `A : Set ℝ` for `S` (lines 686–688). -/
def IsIdentificationFunction {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : Prop :=
  A.OrdConnected ∧ (∀ a ∈ A, Measurable (V a)) ∧
    (∀ a ∈ A, ∀ P ∈ S, Integrable (V a) (P : Measure ↥O)) ∧
    (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss V a P) A) ∧
    (∀ P ∈ S, StrictMonoOn (fun a ↦ expectedLoss V a P) A) ∧
    (∀ P ∈ S, ∃! t ∈ A, expectedLoss V t P = 0)
/-- Definitional unfolding of `IsIdentificationFunction`. -/
theorem isIdentificationFunction_def {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : IsIdentificationFunction V A S =
      (A.OrdConnected ∧ (∀ a ∈ A, Measurable (V a)) ∧
        (∀ a ∈ A, ∀ P ∈ S, Integrable (V a) (P : Measure ↥O)) ∧
        (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss V a P) A) ∧
        (∀ P ∈ S, StrictMonoOn (fun a ↦ expectedLoss V a P) A) ∧
        (∀ P ∈ S, ∃! t ∈ A, expectedLoss V t P = 0)) := rfl
/-- Characterization of `IsIdentificationFunction`. -/
@[simp, grind =]
theorem isIdentificationFunction_iff {O : Set ℝ} {V : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} : IsIdentificationFunction V A S ↔
      A.OrdConnected ∧ (∀ a ∈ A, Measurable (V a)) ∧
        (∀ a ∈ A, ∀ P ∈ S, Integrable (V a) (P : Measure ↥O)) ∧
        (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss V a P) A) ∧
        (∀ P ∈ S, StrictMonoOn (fun a ↦ expectedLoss V a P) A) ∧
        (∀ P ∈ S, ∃! t ∈ A, expectedLoss V t P = 0) := Iff.rfl

/-- Canonical functional identified by `V` on `A`: $T(\mathbb{P}) = \inf \{t \in \mathcal{A} \mid
\bar{V}(t, \mathbb{P}) = 0\}$. -/
noncomputable def identifiedFunctional {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := sInf {t ∈ A | expectedLoss V t P = 0}
/-- Definitional unfolding of `identifiedFunctional`. -/
theorem identifiedFunctional_def {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ) :
    identifiedFunctional V A =
      fun P : ProbabilityMeasure ↥O ↦ sInf {t ∈ A | expectedLoss V t P = 0} := rfl
/-- Evaluation formula for `identifiedFunctional`. -/
@[simp, grind =]
theorem identifiedFunctional_apply {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) :
    identifiedFunctional V A P = sInf {t ∈ A | expectedLoss V t P = 0} := rfl

/-- Under `IsIdentificationFunction V A S`, `identifiedFunctional V A P ∈ A` and
`expectedLoss V (identifiedFunctional V A P) P = 0`. -/
theorem identifiedFunctional_mem_and_eq_zero {O : Set ℝ} {V : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hV : IsIdentificationFunction V A S)
    {P : ProbabilityMeasure ↥O} (hP : P ∈ S) :
    identifiedFunctional V A P ∈ A ∧ expectedLoss V (identifiedFunctional V A P) P = 0 := by
  obtain ⟨t₀, ⟨ht₀A, ht₀_zero⟩, ht₀_uniq⟩ := hV.2.2.2.2.2 P hP
  have hset : {t ∈ A | expectedLoss V t P = 0} = {t₀} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ht ↦ ht₀_uniq t ht, fun h ↦ h ▸ ⟨ht₀A, ht₀_zero⟩⟩
  rw [identifiedFunctional_apply, hset, csInf_singleton]; exact ⟨ht₀A, ht₀_zero⟩

/-- Any functional `T` solving `T P ∈ A` and `expectedLoss V (T P) P = 0` on `S` is trace-Giry
measurable (lines 686–688). -/
theorem measurable_identifiedFunctional_of_eq_zero {O : Set ℝ} {V : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hV : IsIdentificationFunction V A S)
    {T : ProbabilityMeasure ↥O → ℝ}
    (hT : ∀ P ∈ S, T P ∈ A ∧ expectedLoss V (T P) P = 0) :
    Measurable (fun P : ↥S ↦ T P.1) := by
  refine measurable_of_Ioi fun a ↦ ?_
  by_cases ha : a ∈ A
  · have heq : (fun P : ↥S ↦ T P.1) ⁻¹' Set.Ioi a = {P : ↥S | expectedLoss V a P.1 < 0} := by
      ext P; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      obtain ⟨hTPA, hTP0⟩ := hT P.1 P.2
      rw [← hTP0]; exact ((hV.2.2.2.2.1 P.1 P.2).lt_iff_lt ha hTPA).symm
    rw [heq]; exact measurableSet_lt
      (measurable_momentFunctional (hV.2.1 a ha) fun P hP ↦ hV.2.2.1 a ha P hP) measurable_const
  · exact measurableSet_Ioi_outside (fun P : ↥S ↦ T P.1) hV.1 (fun P ↦ (hT P.1 P.2).1) ha

/-- Trace-Giry measurability of `identifiedFunctional V A` under
`IsIdentificationFunction V A S`. -/
theorem measurable_identifiedFunctional {O : Set ℝ} {V : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} (hV : IsIdentificationFunction V A S) :
    Measurable (fun P : ↥S ↦ identifiedFunctional V A P.1) :=
  measurable_identifiedFunctional_of_eq_zero hV fun _ hP ↦
    identifiedFunctional_mem_and_eq_zero hV hP

/-- Ideal point forecast measurability for `identifiedFunctional`. -/
theorem idealForecast_identifiedFunctional_measurable_of_regularCondProb
    {Ω : Type*} {O : Set ℝ} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ↥O} {κ : @Kernel Ω ↥O mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {V : ℝ → ↥O → ℝ} {A : Set ℝ} {S : Set (ProbabilityMeasure ↥O)}
    (hV : IsIdentificationFunction V A S)
    (hκS : ∀ ω, @Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω ∈ S) :
    Measurable[mF]
      (fun ω ↦ identifiedFunctional V A (@Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω)) :=
  idealForecast_measurable_of_regularCondProb hκ hκS (measurable_identifiedFunctional hV)

/-- Concrete witness for `IsIdentificationFunction`: $V(a, y) = a - y$ identifies the mean
functional on `integrableProbaSet ℝ`. -/
theorem isIdentificationFunction_mean :
    IsIdentificationFunction (fun a (y : ↥(Set.univ : Set ℝ)) ↦ a - y.1) Set.univ
      {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ} := by
  let V : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦ a - y.1
  let S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ)) :=
    {P | P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ}
  have hexp : ∀ P ∈ S, ∀ a : ℝ, expectedLoss V a P = a - meanFunctional (P.map Subtype.val) := by
    intro P hP a
    have h1 : Integrable (fun y : ℝ ↦ y)
        ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    rw [expectedLoss_apply, integral_univ_eq]
    change ∫ y : ℝ, (a - y) ∂(P.map Subtype.val : Measure ℝ) = _
    rw [integral_sub (integrable_const a) h1, integral_const, probReal_univ, one_smul]; rfl
  refine ⟨ordConnected_univ, fun _ _ ↦ measurable_const.sub measurable_subtype_coe,
    fun a _ P hP ↦ ?_, fun P hP ↦ ?_, fun P hP a₁ _ a₂ _ hlt ↦ ?_, fun P hP ↦ ?_⟩
  · rw [integrable_univ_iff]
    have h1 : Integrable (fun y : ℝ ↦ y)
        ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    exact (integrable_const a).sub h1
  · have : (fun a ↦ expectedLoss V a P) = fun a ↦ a - meanFunctional (P.map Subtype.val) :=
      funext (hexp P hP)
    rw [this]; fun_prop
  · change expectedLoss V a₁ P < expectedLoss V a₂ P
    rw [hexp P hP a₁, hexp P hP a₂]; linarith
  · refine ⟨meanFunctional (P.map Subtype.val), ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · change expectedLoss V _ P = 0; rw [hexp P hP, sub_self]
    · rintro t ⟨_, ht⟩; change expectedLoss V t P = 0 at ht
      rw [hexp P hP, sub_eq_zero] at ht; exact ht

end IdentifiableFunctionals

end Papers.arxiv_2203_08635
