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
public import Papers.arxiv_2203_08635.SpectralAndSystemicRisk
public import Papers.arxiv_2203_08635.GeneralizedQuantiles

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Elicitable and Identifiable Functionals

Formalization of Section 4 (lines 596–693) of Tobias Fissler and Hajo
Holzmann, *Measurability of functionals and of ideal point forecasts* (`arXiv:2203.08635v1`,
`main.tex`), covering general elicitable functionals, Theorem 4.1, expectiles and generalized
$\tau$-quantiles, Variance and upper/lower Expected Shortfall (Example 4.3), and identifiable
functionals.

## Source correspondence

- Consistent losses, $T_{\min}$, $T_{\max}$, and Bayes risk $T_{\mathrm{ent}}$ (lines 599–634).
- Theorem 4.1 (lines 635–657).
- Expectiles and generalized quantiles (Example 4.2, lines 659–671).
- Example 4.3 (lines 674–682).
- Identifiable functionals (lines 686–688).
-/

public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Section 1: Expected loss, minimizer set, consistency, and Bayes risk -/

section ElicitableDefs

/-- Expected loss $\bar{L}(a, \mathbb{P}) = \int_{\mathcal{O}} L(a, y)\,d\mathbb{P}(y)$
(line 610). -/
@[expose] noncomputable def expectedLoss {O : Set ℝ} (L : ℝ → ↥O → ℝ) (a : ℝ)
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
@[expose] def minimizerSet {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : Set ℝ :=
  {a ∈ A | ∀ b ∈ A, expectedLoss L a P ≤ expectedLoss L b P}
/-- Definitional unfolding of `minimizerSet`. -/
theorem minimizerSet_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) (P : ProbabilityMeasure ↥O) :
    minimizerSet L A P = {a ∈ A | ∀ b ∈ A, expectedLoss L a P ≤ expectedLoss L b P} := rfl
/-- Membership characterization for `minimizerSet`. -/
theorem mem_minimizerSet_iff {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {P : ProbabilityMeasure ↥O} {a : ℝ} :
    a ∈ minimizerSet L A P ↔ a ∈ A ∧ ∀ b ∈ A, expectedLoss L a P ≤ expectedLoss L b P := Iff.rfl

/-- Consistency (and order-sensitivity) of `L` on `A` for `S` (lines 600–622). -/
@[expose] def IsConsistentLoss {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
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
@[expose] noncomputable def lowerElicitedFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := sInf (minimizerSet L A P)
/-- Definitional unfolding of `lowerElicitedFunctional`. -/
theorem lowerElicitedFunctional_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) :
    lowerElicitedFunctional L A = fun P : ProbabilityMeasure ↥O ↦ sInf (minimizerSet L A P) := rfl
/-- Evaluation formula for `lowerElicitedFunctional`. -/
@[simp, grind =]
theorem lowerElicitedFunctional_apply {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : lowerElicitedFunctional L A P = sInf (minimizerSet L A P) := rfl

/-- Upper elicited functional $T_{\max}(\mathbb{P}) = \max I_L(\mathbb{P})$ (line 622). -/
@[expose] noncomputable def upperElicitedFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : ℝ := sSup (minimizerSet L A P)
/-- Definitional unfolding of `upperElicitedFunctional`. -/
theorem upperElicitedFunctional_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ) :
    upperElicitedFunctional L A = fun P : ProbabilityMeasure ↥O ↦ sSup (minimizerSet L A P) := rfl
/-- Evaluation formula for `upperElicitedFunctional`. -/
@[simp, grind =]
theorem upperElicitedFunctional_apply {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (P : ProbabilityMeasure ↥O) : upperElicitedFunctional L A P = sSup (minimizerSet L A P) := rfl

/-- Strict consistency of `L` on `A` for `S` (line 623). -/
@[expose] def IsStrictlyConsistentLoss {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : Prop :=
  IsConsistentLoss L A S ∧ ∀ P ∈ S, (minimizerSet L A P).Subsingleton
/-- Definitional unfolding of `IsStrictlyConsistentLoss`. -/
theorem isStrictlyConsistentLoss_def {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
    (S : Set (ProbabilityMeasure ↥O)) : IsStrictlyConsistentLoss L A S =
      (IsConsistentLoss L A S ∧ ∀ P ∈ S, (minimizerSet L A P).Subsingleton) := rfl
/-- Characterization of `IsStrictlyConsistentLoss`. -/
theorem isStrictlyConsistentLoss_iff {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} : IsStrictlyConsistentLoss L A S ↔
      IsConsistentLoss L A S ∧ ∀ P ∈ S, (minimizerSet L A P).Subsingleton := Iff.rfl

/-- Bayes risk (entropy / uncertainty) functional
$T_{\mathrm{ent}}(\mathbb{P}) = \bar{L}(T_{\min}(\mathbb{P}), \mathbb{P})$ (line 633). -/
@[expose] noncomputable def bayesRiskFunctional {O : Set ℝ} (L : ℝ → ↥O → ℝ) (A : Set ℝ)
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

/-! ### Section 2: Main measurability theorem (Theorem 4.1) and ideal forecasts -/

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

/-- **Theorem (Theorem 4.1, lower elicited functional $T_{\min}$).** -/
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

/-- **Theorem (Theorem 4.1, upper elicited functional $T_{\max}$).** -/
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

/-- **Theorem (Theorem 4.1, Bayes risk / entropy functional $T_{\mathrm{ent}}$).** -/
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

/-! ### Section 3: Variance and Expected Shortfall (Example 4.3) -/

section VarianceAndExpectedShortfall

/-- The squared error loss function $L(a, y) = (a - y)^2$ (Example 4.3, line 675). -/
@[expose] def squaredLoss (a y : ℝ) : ℝ := (a - y) ^ 2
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

/-- **Strict consistency of squared loss (Example 4.3).** -/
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

/-- **Measurability of variance via elicitability (Example 4.3, line 677).** -/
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
$L_\alpha(a, y) = a + (1 - \alpha)^{-1} \max(y - a, 0)$ (Example 4.3, line 680). -/
@[expose] noncomputable def ruLoss (α a y : ℝ) : ℝ := a + (1 - α)⁻¹ * max (y - a) 0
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

/-- **Consistency of Rockafellar–Uryasev loss (Example 4.3, line 680).** -/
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

/-- **Measurability of Expected Shortfall via elicitability (Example 4.3).** -/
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

/-- Lower Rockafellar–Uryasev shortfall loss scoring function
$L_\alpha^-(a, y) = -a + \alpha^{-1} \max(a - y, 0)$ (Example 4.3, line 680),
whose Bayes risk equals $-\mathrm{ES}_\alpha^-(\mathbb{P})$ with $q_\alpha^-(\mathbb{P})$ in its
minimizer set (`EmbrechtsWang2015`, Lemmas 2.3 and 3.3). -/
@[expose] noncomputable def lowerRuLoss (α a y : ℝ) : ℝ := -a + α⁻¹ * max (a - y) 0
/-- Definitional unfolding of `lowerRuLoss`. -/
theorem lowerRuLoss_def (α : ℝ) : lowerRuLoss α = fun a y : ℝ ↦ -a + α⁻¹ * max (a - y) 0 := rfl
/-- Evaluation formula for `lowerRuLoss`. -/
@[simp, grind =]
theorem lowerRuLoss_apply (α a y : ℝ) : lowerRuLoss α a y = -a + α⁻¹ * max (a - y) 0 := rfl

/-- Symmetry relating `lowerRuLoss` to `ruLoss`:
`lowerRuLoss α a y = ruLoss (1 - α) (-a) (-y)`. -/
theorem lowerRuLoss_eq_ruLoss (α a y : ℝ) :
    lowerRuLoss α a y = ruLoss (1 - α) (-a) (-y) := by
  simp only [lowerRuLoss_apply, ruLoss_apply]
  have h1 : 1 - (1 - α) = α := by ring
  have h2 : -y - -a = a - y := by ring
  rw [h1, h2]

private lemma expectedLoss_lowerRuLoss_eq_quantile (α a : ℝ)
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) :
    expectedLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1) a P =
      -a + α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) 1,
        max (a - (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : Measure ℝ).quantile u) 0 := by
  have h1 : Integrable (fun y : ℝ ↦ y)
      ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
  have hmax : Integrable (fun y : ℝ ↦ max (a - y) 0)
      ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) :=
    ((integrable_const a).sub h1).sup (integrable_zero _ _ _)
  rw [expectedLoss_apply, integral_univ_eq]
  simp only [lowerRuLoss_apply]
  rw [integral_add (integrable_const (-a)) (hmax.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  congr 2
  conv_lhs =>
    rw [← Measure.map_quantile_volume_Ioo
      (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : Measure ℝ)]
  exact integral_map (Measure.measurable_quantile _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))

private lemma lowerExpectedShortfallFunctional_eq_inv_mul_setIntegral_quantile {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ integrableProbaSet ℝ) :
    lowerExpectedShortfallFunctional α Q =
      α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) α, (Q : Measure ℝ).quantile u := by
  rw [lowerExpectedShortfallFunctional_apply, weightedQuantileFunctional_apply]
  have hq : IntegrableOn (Q : Measure ℝ).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff (Q : Measure ℝ)).mpr hQ
  have h_eq : ∫ γ in Set.Ioo (0 : ℝ) 1,
      (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ =
      ∫ γ in Set.Ioc (0 : ℝ) α ∪ Set.Ioo α 1,
        (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ := by
    rw [Set.Ioc_union_Ioo_eq_Ioo hα.1.le hα.2]
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) α) (Set.Ioo α 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂.1
  have hint₁ : IntegrableOn
      (fun γ ↦ (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ)
      (Set.Ioc (0 : ℝ) α) := by
    have hq_loc : IntegrableOn (Q : Measure ℝ).quantile (Set.Ioc (0 : ℝ) α) :=
      hq.mono_set fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hα.2⟩
    refine (hq_loc.mul_const α⁻¹).congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun γ hγ ↦ ?_)
    simp [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hγ.1.le, hγ.2⟩)]
  have hint₂ : IntegrableOn
      (fun γ ↦ (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ)
      (Set.Ioo α 1) := by
    refine integrableOn_zero.congr_fun (fun γ hγ ↦ ?_) measurableSet_Ioo
    have hnmem : γ ∉ Set.Icc (0 : ℝ) α := fun h ↦ hγ.1.not_ge h.2
    simp [Set.indicator_of_notMem hnmem]
  rw [h_eq, setIntegral_union hdisj measurableSet_Ioo hint₁ hint₂]
  have hpart₁ : ∫ γ in Set.Ioc (0 : ℝ) α,
      (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ =
      α⁻¹ * ∫ u in Set.Ioo (0 : ℝ) α, (Q : Measure ℝ).quantile u := by
    have hcongr : ∫ γ in Set.Ioc (0 : ℝ) α,
        (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ =
        ∫ γ in Set.Ioc (0 : ℝ) α, (Q : Measure ℝ).quantile γ * α⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ by
        simp [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hγ.1.le, hγ.2⟩)]
    rw [hcongr, integral_Ioc_eq_integral_Ioo, integral_mul_const, mul_comm]
  have hpart₂ : ∫ γ in Set.Ioo α 1,
      (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ = 0 := by
    have hcongr : ∫ γ in Set.Ioo α 1,
        (Q : Measure ℝ).quantile γ * Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ =
        ∫ _ in Set.Ioo α 1, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun γ hγ ↦ by
        have hnmem : γ ∉ Set.Icc (0 : ℝ) α := fun h ↦ hγ.1.not_ge h.2
        simp [Set.indicator_of_notMem hnmem]
    rw [hcongr, integral_zero]
  rw [hpart₁, hpart₂, add_zero]

private lemma neg_lowerExpectedShortfall_le_expectedLoss_lowerRuLoss {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) (a : ℝ) :
    -lowerExpectedShortfallFunctional α (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ)) ≤
      expectedLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1) a P := by
  let Q : ProbabilityMeasure ℝ := P.map Subtype.val
  let μ : Measure ℝ := (Q : Measure ℝ)
  have h1 : Integrable (fun y : ℝ ↦ y) μ := hP
  have hq : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr h1
  have hq_α : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) α) :=
    hq.mono_set (Set.Ioo_subset_Ioo le_rfl hα.2.le)
  have hcall_int : Integrable (fun y : ℝ ↦ max (a - y) 0) μ :=
    ((integrable_const a).sub h1).sup (integrable_zero _ _ _)
  have hmax_int : IntegrableOn (fun u ↦ max (a - μ.quantile u) 0) (Set.Ioo (0 : ℝ) 1) :=
    (Measure.measurePreserving_quantile μ).integrable_comp_of_integrable hcall_int
  have hsub_le : ∫ u in Set.Ioo (0 : ℝ) α, (a - μ.quantile u) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, max (a - μ.quantile u) 0 :=
    (setIntegral_mono_on ((integrableOn_const (by simp)).sub hq_α)
      (hmax_int.mono_set (Set.Ioo_subset_Ioo le_rfl hα.2.le)) measurableSet_Ioo
      fun _ _ ↦ le_max_left _ _).trans
      (setIntegral_mono_set hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _)
        (ae_of_all _ (Set.Ioo_subset_Ioo le_rfl hα.2.le)))
  have hsub_eq : ∫ u in Set.Ioo (0 : ℝ) α, (a - μ.quantile u) =
      α * a - ∫ u in Set.Ioo (0 : ℝ) α, μ.quantile u := by
    rw [integral_sub (integrableOn_const (by simp)) hq_α, setIntegral_const, Measure.real,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hα.1.le, smul_eq_mul]
  rw [expectedLoss_lowerRuLoss_eq_quantile α a hP,
    lowerExpectedShortfallFunctional_eq_inv_mul_setIntegral_quantile hα hP]
  have hmul := mul_le_mul_of_nonneg_left (hsub_eq ▸ hsub_le) (inv_nonneg.mpr hα.1.le)
  rw [mul_sub, inv_mul_cancel_left₀ hα.1.ne'] at hmul
  linarith

private lemma expectedLoss_lowerRuLoss_valueAtRisk {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) :
    expectedLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1)
        (valueAtRiskFunctional α (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ))) P =
      -lowerExpectedShortfallFunctional α (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ)) := by
  let Q : ProbabilityMeasure ℝ := P.map Subtype.val
  let μ : Measure ℝ := (Q : Measure ℝ)
  set t := valueAtRiskFunctional α Q
  have ht : t = μ.quantile α := valueAtRiskFunctional_eq_quantile α Q
  have h1 : Integrable (fun y : ℝ ↦ y) μ := hP
  have hq_α : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) α) :=
    ((Measure.integrableOn_quantile_iff μ).mpr h1).mono_set (Set.Ioo_subset_Ioo le_rfl hα.2.le)
  have h_sdiff : ∫ u in Set.Ioo (0 : ℝ) 1, max (t - μ.quantile u) 0 =
      ∫ u in Set.Ioo (0 : ℝ) α, max (t - μ.quantile u) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Set.Ioo_subset_Ioo le_rfl hα.2.le) fun u hu ↦ by
        rw [ht]
        exact max_eq_right (sub_nonpos.mpr (Measure.monotoneOn_quantile μ hα hu.1
          (not_lt.mp fun hlt ↦ hu.2 ⟨hu.1.1, hlt⟩)))
  have h_congr : ∫ u in Set.Ioo (0 : ℝ) α, max (t - μ.quantile u) 0 =
      ∫ u in Set.Ioo (0 : ℝ) α, (t - μ.quantile u) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [ht]
      exact max_eq_left (sub_nonneg.mpr
        (Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans hα.2⟩ hα hu.2.le))
  have hsub_eq : ∫ u in Set.Ioo (0 : ℝ) α, (t - μ.quantile u) =
      α * t - ∫ u in Set.Ioo (0 : ℝ) α, μ.quantile u := by
    rw [integral_sub (integrableOn_const (by simp)) hq_α, setIntegral_const, Measure.real,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hα.1.le, smul_eq_mul]
  rw [expectedLoss_lowerRuLoss_eq_quantile α t hP,
    lowerExpectedShortfallFunctional_eq_inv_mul_setIntegral_quantile hα hP,
    h_sdiff, h_congr, hsub_eq, mul_sub, inv_mul_cancel_left₀ hα.1.ne']
  ring

/-- **Consistency of the lower Rockafellar–Uryasev shortfall loss (Example 4.3,
line 680).** -/
theorem isConsistentLoss_lowerRuLoss {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsConsistentLoss (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1) Set.univ
      {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ} := by
  let L : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦ lowerRuLoss α a y.1
  have hmeas : ∀ a : ℝ, Measurable (L a) := fun _ ↦
    measurable_const.add
      (((measurable_const.sub measurable_subtype_coe).max measurable_const).const_mul _)
  have hint : ∀ a : ℝ, ∀ P ∈ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ},
      Integrable (L a) (P : Measure ↥(Set.univ : Set ℝ)) := by
    intro a P hP
    rw [integrable_univ_iff]
    have h1 : Integrable (fun y : ℝ ↦ y)
        ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    exact (integrable_const (-a)).add
      ((((integrable_const a).sub h1).sup (integrable_zero _ _ _)).const_mul _)
  refine consistent_of_convexOn_univ hmeas hint (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · refine ⟨convex_univ, fun a₁ _ a₂ _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpt : ∀ y : ↥(Set.univ : Set ℝ),
        L (u * a₁ + v * a₂) y ≤ u * L a₁ y + v * L a₂ y := fun y ↦ by
      simp only [L, lowerRuLoss_apply]
      have hlin : (u * a₁ + v * a₂) - y.1 = u * (a₁ - y.1) + v * (a₂ - y.1) := by
        calc (u * a₁ + v * a₂) - y.1 = (u * a₁ + v * a₂) - (u + v) * y.1 := by rw [huv, one_mul]
          _ = u * (a₁ - y.1) + v * (a₂ - y.1) := by ring
      have hmax_le : max ((u * a₁ + v * a₂) - y.1) 0 ≤
          u * max (a₁ - y.1) 0 + v * max (a₂ - y.1) 0 := by
        rw [hlin]
        exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
          (add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _)))
      have hmul_le := mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hα.1.le)
      linarith
    have hadd : u * expectedLoss L a₁ P + v * expectedLoss L a₂ P =
        ∫ y : ↥(Set.univ : Set ℝ), (u * L a₁ y + v * L a₂ y)
          ∂(P : Measure ↥(Set.univ : Set ℝ)) := by
      simp only [expectedLoss_apply]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint a₁ P hP).const_mul u) ((hint a₂ P hP).const_mul v)]
    rw [hadd, expectedLoss_apply]
    exact integral_mono (hint _ P hP)
      (((hint a₁ P hP).const_mul u).add ((hint a₂ P hP).const_mul v)) hpt
  · have h1 : Integrable (fun y : ℝ ↦ y)
        ((P.map Subtype.val : ProbabilityMeasure ℝ) : Measure ℝ) := hP
    have hinv_gt : 1 < α⁻¹ := (one_lt_inv₀ hα.1).mpr hα.2
    set mStar := lowerExpectedShortfallFunctional α (P.map Subtype.val)
    have ha_le : ∀ a ∈ minimizerSet L Set.univ P,
        expectedLoss L a P ≤ -mStar := by
      intro a ha
      have h0 := ha.2 (valueAtRiskFunctional α (P.map Subtype.val)) (Set.mem_univ _)
      rwa [expectedLoss_lowerRuLoss_valueAtRisk hα hP] at h0
    have hexp_eq : ∀ a : ℝ, expectedLoss L a P =
        -a + α⁻¹ * ∫ y : ℝ, max (a - y) 0 ∂(P.map Subtype.val : Measure ℝ) := by
      intro a
      have hmax : Integrable (fun y : ℝ ↦ max (a - y) 0) (P.map Subtype.val : Measure ℝ) :=
        ((integrable_const a).sub h1).sup (integrable_zero _ _ _)
      rw [expectedLoss_apply, integral_univ_eq]
      simp only [lowerRuLoss_apply]
      rw [integral_add (integrable_const (-a)) (hmax.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
    refine ⟨⟨valueAtRiskFunctional α (P.map Subtype.val), ?_⟩,
      ⟨mStar, fun a ha ↦ ?_⟩,
      ⟨(α⁻¹ * (∫ y, y ∂(P.map Subtype.val : Measure ℝ)) - mStar) / (α⁻¹ - 1),
        fun a ha ↦ ?_⟩⟩
    · simp only [mem_minimizerSet_iff, Set.mem_univ, true_and,
        expectedLoss_lowerRuLoss_valueAtRisk hα hP]
      exact fun b _ ↦ neg_lowerExpectedShortfall_le_expectedLoss_lowerRuLoss hα hP b
    · have hle := ha_le a ha
      rw [hexp_eq] at hle
      have hnonneg : 0 ≤ α⁻¹ * ∫ y : ℝ, max (a - y) 0 ∂(P.map Subtype.val : Measure ℝ) :=
        mul_nonneg (inv_nonneg.mpr hα.1.le) (integral_nonneg fun _ ↦ le_max_right _ _)
      linarith
    · have hle := ha_le a ha
      rw [hexp_eq] at hle
      have hlin : ∫ y, (a - y) ∂(P.map Subtype.val : Measure ℝ) =
          a - ∫ y, y ∂(P.map Subtype.val : Measure ℝ) := by
        rw [integral_sub (integrable_const a) h1, integral_const, probReal_univ, one_smul]
      have hint_le : a - ∫ y, y ∂(P.map Subtype.val : Measure ℝ) ≤
          ∫ y, max (a - y) 0 ∂(P.map Subtype.val : Measure ℝ) := by
        rw [← hlin]
        exact integral_mono ((integrable_const a).sub h1)
          (((integrable_const a).sub h1).sup (integrable_zero _ _ _)) fun y ↦ le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hα.1.le)
      rw [le_div_iff₀ (sub_pos.mpr hinv_gt)]; nlinarith

/-- $q_\alpha^-(\mathbb{P})$ belongs to the minimizer set of `lowerRuLoss α` on
`integrableProbaSet ℝ` (`EmbrechtsWang2015`, Lemmas 2.3 and 3.3). -/
theorem valueAtRiskFunctional_mem_minimizerSet_lowerRuLoss {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) :
    valueAtRiskFunctional α (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ)) ∈
      minimizerSet (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1) Set.univ P := by
  refine ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
  rw [expectedLoss_lowerRuLoss_valueAtRisk hα hP]
  exact neg_lowerExpectedShortfall_le_expectedLoss_lowerRuLoss hα hP b

/-- `bayesRiskFunctional` of `lowerRuLoss α` equals `-lowerExpectedShortfallFunctional α`. -/
theorem bayesRiskFunctional_lowerRuLoss_eq_neg_lowerExpectedShortfall {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ) :
    bayesRiskFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1) Set.univ P =
      -lowerExpectedShortfallFunctional α (P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ)) := by
  have hmem := lowerElicitedFunctional_mem_minimizerSet (isConsistentLoss_lowerRuLoss hα) hP
  have hle₁ := hmem.2 (valueAtRiskFunctional α (P.map Subtype.val)) (Set.mem_univ _)
  rw [expectedLoss_lowerRuLoss_valueAtRisk hα hP] at hle₁
  rw [bayesRiskFunctional_apply]
  exact le_antisymm hle₁ (neg_lowerExpectedShortfall_le_expectedLoss_lowerRuLoss hα hP _)

/-- **Measurability of lower Expected Shortfall via elicitability (Example 4.3,
lines 680–682).** -/
theorem measurable_lowerExpectedShortfall_via_elicitability {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S ↦ lowerExpectedShortfallFunctional α P.1) := by
  have hm := (measurable_pullback_univ
    (measurable_bayesRiskFunctional (isConsistentLoss_lowerRuLoss hα)) hS).neg
  have heq : (fun P : ↥S ↦ lowerExpectedShortfallFunctional α P.1) = fun P : ↥S ↦
      -bayesRiskFunctional (fun a (y : ↥(Set.univ : Set ℝ)) ↦ lowerRuLoss α a y.1) Set.univ
        (toUnivProba P.1) := by
    ext P
    have hmem : (toUnivProba P.1).map Subtype.val ∈ integrableProbaSet ℝ := by
      rw [toUnivProba_map_val]; exact hS P.2
    rw [bayesRiskFunctional_lowerRuLoss_eq_neg_lowerExpectedShortfall hα hmem,
      toUnivProba_map_val, neg_neg]
  rw [heq]; exact hm

end VarianceAndExpectedShortfall

/-! ### Section 4: Expectiles and generalized $\tau$-quantiles -/

section ExpectilesAndGeneralizedQuantiles

/-- **Strict consistency of modified expectile loss (Section 4, line 666).** -/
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
          min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 := fun P hP a₁ a₂ t ht0 ht1 ↦ by
    rw [expectedLoss_apply, expectedLoss_apply, expectedLoss_apply, integral_univ_eq,
      integral_univ_eq, integral_univ_eq]
    exact strong_convex_integral_modifiedExpectileLoss hτ hP a₁ a₂ t ht0 ht1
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
  · obtain ⟨R, hR, hcoercive⟩ := coercive_integral_modifiedExpectileLoss hτ hP
    have hcont : Continuous (fun a ↦ expectedLoss L a P) :=
      continuousOn_univ.mp ((hconv P hP).continuousOn isOpen_univ)
    have hg0 : expectedLoss L 0 P = 0 := by
      simp [L, expectedLoss_apply, modifiedExpectileLoss_apply]
    have hcoercive' : ∀ a : ℝ, R < |a| → expectedLoss L 0 P < expectedLoss L a P :=
      fun a haR ↦ by rw [hg0, expectedLoss_apply, integral_univ_eq]; exact hcoercive a haR
    obtain ⟨m₀, _, hm₀⟩ := isCompact_Icc (a := -R) (b := R).exists_isMinOn
      (Set.nonempty_Icc.mpr (by linarith)) hcont.continuousOn
    refine ⟨⟨m₀, Set.mem_univ m₀, fun b _ ↦ ?_⟩, ⟨-R, fun m hm ↦ ?_⟩, ⟨R, fun m hm ↦ ?_⟩⟩
    · by_cases hbR : b ∈ Set.Icc (-R) R
      · exact hm₀ hbR
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hbR
        have hb_abs : R < |b| := by
          rcases hbR with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact hgt
        exact (hm₀ ⟨by linarith, by linarith⟩).trans (hcoercive' b hb_abs).le
    · by_contra hlt; push Not at hlt
      exact (hcoercive' m (by rw [abs_of_neg (by linarith)]; linarith)).not_ge
        (hm.2 0 (Set.mem_univ 0))
    · by_contra hgt; push Not at hgt
      exact (hcoercive' m (by rw [abs_of_pos (by linarith)]; exact hgt)).not_ge
        (hm.2 0 (Set.mem_univ 0))
  · have hc_pos : 0 < min (1 - τ) τ := lt_min (sub_pos.mpr hτ.2) hτ.1
    have hmid := hstrong P hP m₁ m₂ (1 / 2) (by norm_num) (by norm_num)
    have hm_le := hm₁.2 ((1 - 1 / 2) * m₁ + 1 / 2 * m₂) (Set.mem_univ _)
    have hm12 := hm₂.2 m₁ (Set.mem_univ _)
    have hsq_le : min (1 - τ) τ * (1 / 2) * (1 - 1 / 2) * (m₁ - m₂) ^ 2 ≤ 0 := by linarith
    have hsq0 : (m₁ - m₂) ^ 2 = 0 := by have := sq_nonneg (m₁ - m₂); nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- The $\tau$-expectile functional $e_\tau(\mathbb{P})$ on `ProbabilityMeasure ℝ` (line 661). -/
@[expose] noncomputable def expectileFunctional (τ : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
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

/-- **Measurability of $\tau$-expectiles (Section 4, line 666).** -/
theorem measurable_expectileFunctional {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S ↦ expectileFunctional τ P.1) :=
  measurable_pullback_univ
    (measurable_lowerElicitedFunctional (isStrictlyConsistentLoss_modifiedExpectileLoss hτ).1) hS

/-- **Newey–Powell first-order characterization of $\tau$-expectiles (`line 663`).** -/
theorem expectileFunctional_firstOrder_eq {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {P : ProbabilityMeasure ℝ} (hP : P ∈ integrableProbaSet ℝ) :
    τ * ∫ y in Set.Ioi (expectileFunctional τ P), (y - expectileFunctional τ P) ∂(P : Measure ℝ) =
      (1 - τ) * ∫ y in Set.Iic (expectileFunctional τ P),
        (expectileFunctional τ P - y) ∂(P : Measure ℝ) := by
  have hQ : (toUnivProba P).map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ integrableProbaSet ℝ := by
    rw [toUnivProba_map_val]; exact hP
  have hmin := lowerElicitedFunctional_mem_minimizerSet
    (isStrictlyConsistentLoss_modifiedExpectileLoss hτ).1 hQ
  refine modifiedExpectileLoss_firstOrder_of_isMin hτ hP fun b ↦ ?_
  have hb := hmin.2 b (Set.mem_univ b)
  rwa [expectedLoss_apply, integral_univ_eq, toUnivProba_map_val,
    expectedLoss_apply, integral_univ_eq, toUnivProba_map_val] at hb

private lemma isConsistentLoss_mono_set {O : Set ℝ} {L : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S₁ S₂ : Set (ProbabilityMeasure ↥O)} (h : IsConsistentLoss L A S₂) (hsub : S₁ ⊆ S₂) :
    IsConsistentLoss L A S₁ :=
  ⟨h.1, h.2.1, fun a ha P hP ↦ h.2.2.1 a ha P (hsub hP),
    fun P hP ↦ h.2.2.2.1 P (hsub hP), fun P hP ↦ h.2.2.2.2.1 P (hsub hP),
    fun P hP ↦ h.2.2.2.2.2.1 P (hsub hP), fun P hP ↦ h.2.2.2.2.2.2 P (hsub hP)⟩

/-- **Consistency of generalized $\tau$-quantile loss (`main.tex`, lines 668–671).**
For $\tau \in (0, 1)$ and convex, strictly increasing functions $\phi_1, \phi_2 : [0, \infty) \to
[0, \infty)$ normalized by $\phi_1(0) = \phi_2(0) = 0$, `generalizedQuantileLoss τ φ₁ φ₂` is
consistent on `generalizedQuantileProbaSet τ φ₁ φ₂`. -/
theorem isConsistentLoss_generalizedQuantileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁)
    (hφ₂_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂)
    (hφ₁_mono : StrictMonoOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : StrictMonoOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0) :
    IsConsistentLoss
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1)
      Set.univ (generalizedQuantileProbaSet τ φ₁ φ₂) := by
  let L : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1
  have hφ₁_cont : ContinuousOn φ₁ (Set.Ici (0 : ℝ)) :=
    continuousOn_Ici_of_convexOn hφ₁_conv
      (continuousWithinAt_zero_of_convexOn_Ici hφ₁_conv hφ₁_mono.monotoneOn hφ₁_zero)
  have hφ₂_cont : ContinuousOn φ₂ (Set.Ici (0 : ℝ)) :=
    continuousOn_Ici_of_convexOn hφ₂_conv
      (continuousWithinAt_zero_of_convexOn_Ici hφ₂_conv hφ₂_mono.monotoneOn hφ₂_zero)
  have hmeas : ∀ a : ℝ, Measurable (L a) := fun a ↦
    (continuous_generalizedQuantileLoss hφ₁_zero hφ₂_zero hφ₁_cont hφ₂_cont a).measurable.comp
      measurable_subtype_coe
  have hint : ∀ a : ℝ, ∀ P ∈ generalizedQuantileProbaSet τ φ₁ φ₂,
      Integrable (L a) (P : Measure ↥(Set.univ : Set ℝ)) := fun a P hP ↦ hP a
  have hconv : ∀ P ∈ generalizedQuantileProbaSet τ φ₁ φ₂,
      ConvexOn ℝ Set.univ (fun a ↦ expectedLoss L a P) := by
    intro P hP
    refine ⟨convex_univ, fun a₁ _ a₂ _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpt : ∀ y : ↥(Set.univ : Set ℝ), L (u * a₁ + v * a₂) y ≤ u * L a₁ y + v * L a₂ y :=
      fun y ↦ (convexOn_generalizedQuantileLoss hτ hφ₁_conv hφ₂_conv
        hφ₁_mono.monotoneOn hφ₂_mono.monotoneOn hφ₁_zero hφ₂_zero y.1).2
        (Set.mem_univ a₁) (Set.mem_univ a₂) hu hv huv
    have hadd : u * expectedLoss L a₁ P + v * expectedLoss L a₂ P =
        ∫ y : ↥(Set.univ : Set ℝ), (u * L a₁ y + v * L a₂ y)
          ∂(P : Measure ↥(Set.univ : Set ℝ)) := by
      simp only [expectedLoss_apply]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint a₁ P hP).const_mul u) ((hint a₂ P hP).const_mul v)]
    rw [hadd, expectedLoss_apply]
    exact integral_mono (hint _ P hP)
      (((hint a₁ P hP).const_mul u).add ((hint a₂ P hP).const_mul v)) hpt
  refine consistent_of_convexOn_univ hmeas hint hconv fun P hP ↦ ?_
  obtain ⟨⟨m₀, hm₀⟩, Lo, Hi, hLo, hHi⟩ := exists_minimizer_bounds_of_coercive
    (continuousOn_univ.mp ((hconv P hP).continuousOn isOpen_univ))
    (tendsto_integral_generalizedQuantileLoss_atTop hτ hφ₁_conv hφ₁_mono hφ₂_mono
      hφ₁_zero hφ₂_zero hP)
    (tendsto_integral_generalizedQuantileLoss_atBot hτ hφ₂_conv hφ₁_mono hφ₂_mono
      hφ₁_zero hφ₂_zero hP)
  exact ⟨⟨m₀, Set.mem_univ m₀, fun b _ ↦ hm₀ b⟩,
    ⟨Lo, fun m hm ↦ hLo m fun b ↦ hm.2 b (Set.mem_univ b)⟩,
    ⟨Hi, fun m hm ↦ hHi m fun b ↦ hm.2 b (Set.mem_univ b)⟩⟩

/-- Measurability of the lower generalized $\tau$-quantile functional via Theorem 4.1
(lines 668–671). -/
theorem measurable_generalizedQuantile_lower {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁)
    (hφ₂_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂)
    (hφ₁_mono : StrictMonoOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : StrictMonoOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0)
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hS : S ⊆ generalizedQuantileProbaSet τ φ₁ φ₂) :
    Measurable (fun P : ↥S ↦ lowerElicitedFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ P.1) :=
  measurable_lowerElicitedFunctional
    (isConsistentLoss_mono_set
      (isConsistentLoss_generalizedQuantileLoss hτ hφ₁_conv hφ₂_conv hφ₁_mono hφ₂_mono
        hφ₁_zero hφ₂_zero) hS)

/-- Measurability of the upper generalized $\tau$-quantile functional via Theorem 4.1
(lines 668–671). -/
theorem measurable_generalizedQuantile_upper {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁)
    (hφ₂_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂)
    (hφ₁_mono : StrictMonoOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : StrictMonoOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0)
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hS : S ⊆ generalizedQuantileProbaSet τ φ₁ φ₂) :
    Measurable (fun P : ↥S ↦ upperElicitedFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ P.1) :=
  measurable_upperElicitedFunctional
    (isConsistentLoss_mono_set
      (isConsistentLoss_generalizedQuantileLoss hτ hφ₁_conv hφ₂_conv hφ₁_mono hφ₂_mono
        hφ₁_zero hφ₂_zero) hS)

/-- Measurability of the Bayes risk of a generalized $\tau$-quantile loss via Theorem 4.1
(lines 668–671). -/
theorem measurable_generalizedQuantile_bayesRisk {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁)
    (hφ₂_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂)
    (hφ₁_mono : StrictMonoOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : StrictMonoOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0)
    {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hS : S ⊆ generalizedQuantileProbaSet τ φ₁ φ₂) :
    Measurable (fun P : ↥S ↦ bayesRiskFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦ generalizedQuantileLoss τ φ₁ φ₂ a y.1) Set.univ P.1) :=
  measurable_bayesRiskFunctional
    (isConsistentLoss_mono_set
      (isConsistentLoss_generalizedQuantileLoss hτ hφ₁_conv hφ₂_conv hφ₁_mono hφ₂_mono
        hφ₁_zero hφ₂_zero) hS)

/-- Consistency of generalized $\tau$-quantile loss for Elliott et al. (2005) power functions
$\phi_1(u) = u^p$, $\phi_2(u) = u^q$ with $p, q \ge 1$ (line 670). -/
theorem isConsistentLoss_generalizedQuantileLoss_rpow {τ p q : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsConsistentLoss
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦
        generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ p) (fun u : ℝ ↦ u ^ q) a y.1)
      Set.univ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ p) ∧
        P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ q)} :=
  isConsistentLoss_mono_set
    (isConsistentLoss_generalizedQuantileLoss hτ (convexOn_rpow hp) (convexOn_rpow hq)
      (fun _ hx _ _ hlt ↦ Real.rpow_lt_rpow hx hlt (zero_lt_one.trans_le hp))
      (fun _ hx _ _ hlt ↦ Real.rpow_lt_rpow hx hlt (zero_lt_one.trans_le hq))
      (Real.zero_rpow (zero_lt_one.trans_le hp).ne')
      (Real.zero_rpow (zero_lt_one.trans_le hq).ne'))
    (momentProbaSet_rpow_subset_generalizedQuantileProbaSet τ hp hq)

/-- Measurability of the lower generalized $\tau$-quantile for Elliott et al. (2005) power
functions $\phi_1(u) = u^p$, $\phi_2(u) = u^q$ with $p, q \ge 1$. -/
theorem measurable_generalizedQuantile_rpow_lower {τ p q : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hS : S ⊆ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ p) ∧
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ q)}) :
    Measurable (fun P : ↥S ↦ lowerElicitedFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦
        generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ p) (fun u : ℝ ↦ u ^ q) a y.1)
      Set.univ P.1) :=
  measurable_lowerElicitedFunctional
    (isConsistentLoss_mono_set (isConsistentLoss_generalizedQuantileLoss_rpow hτ hp hq) hS)

/-- Measurability of the upper generalized $\tau$-quantile for Elliott et al. (2005) power
functions $\phi_1(u) = u^p$, $\phi_2(u) = u^q$ with $p, q \ge 1$. -/
theorem measurable_generalizedQuantile_rpow_upper {τ p q : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hS : S ⊆ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ p) ∧
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ q)}) :
    Measurable (fun P : ↥S ↦ upperElicitedFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦
        generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ p) (fun u : ℝ ↦ u ^ q) a y.1)
      Set.univ P.1) :=
  measurable_upperElicitedFunctional
    (isConsistentLoss_mono_set (isConsistentLoss_generalizedQuantileLoss_rpow hτ hp hq) hS)

/-- Measurability of the Bayes risk for Elliott et al. (2005) power functions
$\phi_1(u) = u^p$, $\phi_2(u) = u^q$ with $p, q \ge 1$. -/
theorem measurable_generalizedQuantile_rpow_bayesRisk {τ p q : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) {S : Set (ProbabilityMeasure ↥(Set.univ : Set ℝ))}
    (hS : S ⊆ {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ p) ∧
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ q)}) :
    Measurable (fun P : ↥S ↦ bayesRiskFunctional
      (fun a (y : ↥(Set.univ : Set ℝ)) ↦
        generalizedQuantileLoss τ (fun u : ℝ ↦ u ^ p) (fun u : ℝ ↦ u ^ q) a y.1)
      Set.univ P.1) :=
  measurable_bayesRiskFunctional
    (isConsistentLoss_mono_set (isConsistentLoss_generalizedQuantileLoss_rpow hτ hp hq) hS)

/-- Counterexample showing that normalization $\phi_1(0) = \phi_2(0) = 0$ cannot be omitted from
`isConsistentLoss_generalizedQuantileLoss`: for $\tau = 1/4$ and $\phi_1(u) = \phi_2(u) = u + 1$
(which are convex, strictly increasing, and map $[0, \infty) \to [0, \infty)$), the expected loss at
$\delta_0$ has empty minimizer set and is discontinuous at $0$. -/
theorem not_isConsistentLoss_generalizedQuantileLoss_unnormalized :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u + 1) ∧
      StrictMonoOn (fun u : ℝ ↦ u + 1) (Set.Ici (0 : ℝ)) ∧
      (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ u + 1) ∧
      ¬ IsConsistentLoss
        (fun a (y : ↥(Set.univ : Set ℝ)) ↦
          generalizedQuantileLoss (1 / 4) (fun u : ℝ ↦ u + 1) (fun u : ℝ ↦ u + 1) a y.1)
        Set.univ {(⟨Measure.dirac ⟨(0 : ℝ), Set.mem_univ 0⟩, inferInstance⟩ :
          ProbabilityMeasure ↥(Set.univ : Set ℝ))} := by
  refine ⟨(convexOn_id (convex_Ici (0 : ℝ))).add (convexOn_const 1 (convex_Ici 0)),
    fun _ _ _ _ hlt ↦ by linarith, fun u hu ↦ by linarith [Set.mem_Ici.mp hu], fun hL ↦ ?_⟩
  let P₀ : ProbabilityMeasure ↥(Set.univ : Set ℝ) :=
    ⟨Measure.dirac ⟨0, Set.mem_univ 0⟩, inferInstance⟩
  let L : ℝ → ↥(Set.univ : Set ℝ) → ℝ := fun a y ↦
    generalizedQuantileLoss (1 / 4) (fun u : ℝ ↦ u + 1) (fun u : ℝ ↦ u + 1) a y.1
  obtain ⟨m, hm⟩ := (hL.2.2.2.2.1 P₀ (Set.mem_singleton P₀)).2.1
  have hexp : ∀ a : ℝ, expectedLoss L a P₀ = L a ⟨0, Set.mem_univ 0⟩ := fun a ↦ by
    rw [expectedLoss_apply]
    exact integral_dirac' (L a) ⟨0, Set.mem_univ 0⟩
      (hL.2.1 a (Set.mem_univ a)).stronglyMeasurable
  have hL_ge : ∀ a : ℝ, 0 ≤ a → (3 / 4 : ℝ) ≤ L a ⟨0, Set.mem_univ 0⟩ := fun a ha ↦ by
    simp only [L, generalizedQuantileLoss_apply, Set.indicator_of_mem (Set.mem_Iic.mpr ha),
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr ha), Pi.one_apply, zero_mul, add_zero]
    nlinarith [abs_nonneg (a - 0)]
  have hL_neg : ∀ a : ℝ, a < 0 → L a ⟨0, Set.mem_univ 0⟩ = (1 / 4 : ℝ) * (1 - a) := fun a ha ↦ by
    simp only [L, generalizedQuantileLoss_apply, Set.indicator_of_notMem (Set.notMem_Iic.mpr ha),
      Set.indicator_of_mem (Set.mem_Ioi.mpr ha), Pi.one_apply, zero_mul, zero_add]
    rw [sub_zero, abs_of_neg ha]
    ring
  rcases le_or_gt 0 m with hm0 | hm0
  · have hcmp := hm.2 (-1) (Set.mem_univ _)
    rw [hexp, hexp, hL_neg (-1) (by norm_num)] at hcmp
    linarith [hL_ge m hm0]
  · have hcmp := hm.2 (m / 2) (Set.mem_univ _)
    rw [hexp, hexp, hL_neg m hm0, hL_neg (m / 2) (by linarith)] at hcmp
    linarith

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
@[expose] def IsIdentificationFunction {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ)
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
theorem isIdentificationFunction_iff {O : Set ℝ} {V : ℝ → ↥O → ℝ} {A : Set ℝ}
    {S : Set (ProbabilityMeasure ↥O)} : IsIdentificationFunction V A S ↔
      A.OrdConnected ∧ (∀ a ∈ A, Measurable (V a)) ∧
        (∀ a ∈ A, ∀ P ∈ S, Integrable (V a) (P : Measure ↥O)) ∧
        (∀ P ∈ S, ContinuousOn (fun a ↦ expectedLoss V a P) A) ∧
        (∀ P ∈ S, StrictMonoOn (fun a ↦ expectedLoss V a P) A) ∧
        (∀ P ∈ S, ∃! t ∈ A, expectedLoss V t P = 0) := Iff.rfl

/-- Canonical functional identified by `V` on `A`: $T(\mathbb{P}) = \inf \{t \in \mathcal{A} \mid
\bar{V}(t, \mathbb{P}) = 0\}$. -/
@[expose] noncomputable def identifiedFunctional {O : Set ℝ} (V : ℝ → ↥O → ℝ) (A : Set ℝ)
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
