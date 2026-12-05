module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Parikshit Gopalan, Nina Narodytska, Omer Reingold,
   Vatsal Sharan, and Udi Wieder, "KL Divergence Estimation with Multi-group
   Attribution", arXiv:2202.13576 (v1), https://arxiv.org/abs/2202.13576.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.PartitionRefinement
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Definitions for Multi-Group Attribution, Multiaccuracy, and Multicalibration

This module formalizes the foundational definitions and basic structural properties from
Sections 1.1 and 3 of Parikshit Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and
Udi Wieder, *"KL Divergence Estimation with Multi-group Attribution"* (`arXiv:2202.13576v1`):

1. **Real-valued KL and binary KL divergence**: `Papers.arxiv_2202_13576.klDivReal` and
   `Papers.arxiv_2202_13576.binaryKLReal`, with finite-domain log-ratio evaluation.
2. **Importance weights and symmetrized supremum norm**: `Papers.arxiv_2202_13576.importanceWeight`
   ($w(x) = Q(x) / P(x)$), `Papers.arxiv_2202_13576.symmSupNorm`, and
   `symmSupNormReal` ($\|w\|_\infty = \max_{x \in \mathcal{X}}(w(x), 1/w(x))$),
   together with the bound $\mathrm{KL}(Q \| P) \in [0, \log(\|w\|_\infty)]$.
3. **Ideal, exact, and $(\alpha, \beta)$ multi-group attribution**:
   `Papers.arxiv_2202_13576.IsIdealMultiGroupAttribution` (`\label{def:id-attr}`),
   `Papers.arxiv_2202_13576.IsMultiGroupAttribution` (`\label{def:attr}`), and
   `Papers.arxiv_2202_13576.IsApproxMultiGroupAttribution` (`\label{def:ab-attr}`), along with their
   soundness (`\eqref{eq:att2.1}`, `\eqref{eq:ab-att2.1}`) and improvement
   (`\eqref{eq:att2.2}`, `\eqref{eq:ab-att2.2}`) consequences.
4. **Multiaccuracy and the multiaccuracy polytope**: `Papers.arxiv_2202_13576.IsMultiaccurate` and
   `multiaccuracyPolytope` ($K^\alpha(R, \mathcal{C})$), including convexity and
   nonemptiness for $\alpha \ge 0$.
5. **Partitions, $(R, \mathcal{S})$-reweighting, and multicalibration**:
   `Papers.arxiv_2202_13576.IsPartition`, `Papers.arxiv_2202_13576.partitionReweighting`
   (wrapping `InformationTheory.partitionRecoveryMeasure`), the norm contraction
   $\|w\|_\infty \le \|w^*\|_\infty$, `Papers.arxiv_2202_13576.IsApproxMulticalibratedPartition`
   (`\label{def:mcab}`), and `Papers.arxiv_2202_13576.IsMulticalibratedPartition`.

## Main declarations

* `Papers.arxiv_2202_13576.klDivReal`, `Papers.arxiv_2202_13576.binaryKLReal`,
  `Papers.arxiv_2202_13576.klDivReal_eq_sum_log_singleton`
* `Papers.arxiv_2202_13576.importanceWeight`, `Papers.arxiv_2202_13576.symmSupNorm`,
  `symmSupNormReal`, `klDivReal_le_log_symmSupNormReal`
* `IsIdealMultiGroupAttribution`, `IsMultiGroupAttribution`,
  `Papers.arxiv_2202_13576.IsApproxMultiGroupAttribution`
* `Papers.arxiv_2202_13576.IsMultiaccurate`, `Papers.arxiv_2202_13576.multiaccuracyPolytope`,
  `Papers.arxiv_2202_13576.nonempty_multiaccuracyPolytope`,
  `Papers.arxiv_2202_13576.convex_multiaccuracyMeasures`,
  `Papers.arxiv_2202_13576.convex_multiaccuracyDensitySet`
* `Papers.arxiv_2202_13576.IsPartition`, `Papers.arxiv_2202_13576.partitionReweighting`,
  `Papers.arxiv_2202_13576.symmSupNorm_partitionReweighting_le`,
  `Papers.arxiv_2202_13576.symmSupNormReal_partitionReweighting_le`
* `Papers.arxiv_2202_13576.IsApproxMulticalibratedPartition`,
  `Papers.arxiv_2202_13576.IsMulticalibratedPartition`

## Source correspondence

* `new_introduction.tex`: `\label{eq:def-kl}`, `\label{eq:bkl}`,
  `\label{def:id-attr}`, `\label{def:attr}`, `\label{eq:att2.1}`, `\label{eq:att2.2}`.
* `newdefs.tex`: lines 5–7, `\label{def:ab-attr}`,
  `\label{eq:ab-att2.1}`, `\label{eq:ab-att2.2}`, lines 31–41, `\label{def:mcab}`, lines 69–73.
* `multiacc.tex`: line 6 (convexity and nonemptiness of $K^\alpha$).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_13576

/-! ### Real-valued KL divergence and binary KL divergence -/

section RealDivergences

variable {α : Type*} [MeasurableSpace α]

/-- Real-valued Kullback–Leibler divergence `(InformationTheory.klDiv R P).toReal`. -/
noncomputable def klDivReal (R P : Measure α) : ℝ :=
  (klDiv R P).toReal

/-- Definitional unfolding of `klDivReal`. -/
theorem klDivReal_def (R P : Measure α) :
    klDivReal R P = (klDiv R P).toReal := by rfl

/-- `klDivReal` is always nonnegative. -/
theorem klDivReal_nonneg (R P : Measure α) : 0 ≤ klDivReal R P :=
  ENNReal.toReal_nonneg

/-- `klDivReal` from a measure to itself is zero. -/
@[simp, grind =]
theorem klDivReal_self (P : Measure α) [SigmaFinite P] : klDivReal P P = 0 := by
  rw [klDivReal_def, klDiv_self, ENNReal.toReal_zero]

/-- When `klDiv R P ≠ ∞`, `klDivReal R P = 0` if and only if `R = P`. -/
theorem klDivReal_eq_zero_iff {R P : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hfin : klDiv R P ≠ ∞) : klDivReal R P = 0 ↔ R = P := by
  rw [klDivReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin, klDiv_eq_zero_iff]

/-- On a finite discrete space, if `P` charges every singleton, `klDiv R P` is finite. -/
theorem klDiv_ne_top_of_forall_singleton_ne_zero [Finite α] [MeasurableSingletonClass α]
    (R P : Measure α) [IsFiniteMeasure R] [IsFiniteMeasure P] (hP : ∀ x : α, P {x} ≠ 0) :
    klDiv R P ≠ ∞ := by
  cases nonempty_fintype α
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hP]
  exact ENNReal.ofReal_ne_top

/-- On a finite discrete space with full-support reference probability measure `P`,
`klDivReal R P = ∑ x, R.real {x} * Real.log (R.real {x} / P.real {x})`. -/
theorem klDivReal_eq_sum_log_singleton [Fintype α] [MeasurableSingletonClass α]
    (R P : Measure α) [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (hP : ∀ x : α, P {x} ≠ 0) :
    klDivReal R P = ∑ x : α, R.real {x} * Real.log (R.real {x} / P.real {x}) := by
  rw [klDivReal_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  by_cases hnonneg : 0 ≤ ∑ x : α, R.real {x} * Real.log (R.real {x} / P.real {x})
  · exact ENNReal.toReal_ofReal hnonneg
  · push Not at hnonneg
    have h0 : klDiv R P = 0 := by
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hP, probReal_univ, probReal_univ,
        add_sub_cancel_right]
      exact ENNReal.ofReal_of_nonpos hnonneg.le
    have hRP : R = P := (klDiv_eq_zero_iff).mp h0
    subst hRP
    simp at hnonneg

/-- Real-valued binary Kullback–Leibler divergence `(InformationTheory.binaryKL p q).toReal`. -/
noncomputable def binaryKLReal (p q : unitInterval) : ℝ :=
  (binaryKL p q).toReal

/-- Definitional unfolding of `binaryKLReal`. -/
theorem binaryKLReal_def (p q : unitInterval) :
    binaryKLReal p q = (binaryKL p q).toReal := by rfl

/-- `binaryKLReal` is always nonnegative. -/
theorem binaryKLReal_nonneg (p q : unitInterval) : 0 ≤ binaryKLReal p q :=
  ENNReal.toReal_nonneg

/-- `binaryKLReal` between equal parameters is zero. -/
@[simp, grind =]
theorem binaryKLReal_self (p : unitInterval) : binaryKLReal p p = 0 := by
  simp [binaryKLReal_def]

/-- Reflection symmetry `binaryKLReal (1 - p) (1 - q) = binaryKLReal p q`. -/
theorem binaryKLReal_symm (p q : unitInterval) :
    binaryKLReal (unitInterval.symm p) (unitInterval.symm q) = binaryKLReal p q := by
  rw [binaryKLReal_def, binaryKLReal_def, binaryKL_symm]

/-- Closed-form real expression for `binaryKLReal p q` when `0 < q < 1`. -/
theorem binaryKLReal_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKLReal p q =
      (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
  rw [binaryKLReal_def, binaryKL_of_pos_of_lt_one p hq0 hq1, ENNReal.toReal_ofReal]
  have hnonneg :
      0 ≤ (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
    by_contra! hneg
    have h0 : binaryKL p q = 0 := by
      rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
      exact ENNReal.ofReal_of_nonpos hneg.le
    have hpq : p = q := binaryKL_eq_zero_iff.mp h0
    subst hpq
    simp [hq0.ne', (sub_pos.mpr hq1).ne'] at hneg
  exact hnonneg

/-- When `0 < q < 1`, `binaryKLReal p q = 0` if and only if `p = q`. -/
theorem binaryKLReal_eq_zero_iff_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKLReal p q = 0 ↔ p = q := by
  rw [binaryKLReal_def, ENNReal.toReal_eq_zero_iff]
  simp [binaryKL_ne_top_of_pos_of_lt_one p hq0 hq1]

end RealDivergences

/-! ### Importance weights and symmetrized supremum norm -/

section ImportanceWeights

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise importance weight (density ratio) `w(x) = Q(x) / P(x)` on singletons. -/
noncomputable def importanceWeight (Q P : Measure α) (x : α) : ℝ :=
  Q.real {x} / P.real {x}

/-- Definitional unfolding of `importanceWeight`. -/
theorem importanceWeight_def (Q P : Measure α) (x : α) :
    importanceWeight Q P x = Q.real {x} / P.real {x} := by rfl

/-- Importance weights are always nonnegative. -/
theorem importanceWeight_nonneg (Q P : Measure α) (x : α) :
    0 ≤ importanceWeight Q P x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Importance weight `importanceWeight Q P x` is strictly positive when `Q {x}` and `P {x}`
have positive real mass. -/
theorem importanceWeight_pos {Q P : Measure α} {x : α}
    (hQ : 0 < Q.real {x}) (hP : 0 < P.real {x}) :
    0 < importanceWeight Q P x :=
  div_pos hQ hP

/-- Multiplying `P.real {x}` by `importanceWeight Q P x` recovers `Q.real {x}` when
`P.real {x} ≠ 0`. -/
theorem mul_importanceWeight_eq {Q P : Measure α} {x : α} (hP : P.real {x} ≠ 0) :
    P.real {x} * importanceWeight Q P x = Q.real {x} :=
  mul_div_cancel₀ _ hP

private lemma sum_measureReal_singleton [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∑ x : α, μ.real {x} = μ.real Set.univ := by
  rw [← measureReal_biUnion_finset (μ := μ) (s := (Finset.univ : Finset α))
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)]
  simp [Set.iUnion_of_singleton]

/-- Under a full-support probability measure `P` on a finite space, the `P`-expectation of
`importanceWeight Q P` equals `1` for any probability measure `Q`. -/
theorem sum_mul_importanceWeight_eq [Fintype α] [MeasurableSingletonClass α]
    (Q P : Measure α) [IsProbabilityMeasure Q] (hP : ∀ x : α, P.real {x} ≠ 0) :
    ∑ x : α, P.real {x} * importanceWeight Q P x = 1 := by
  simp_rw [mul_importanceWeight_eq (hP _)]
  rw [sum_measureReal_singleton, probReal_univ]

/-- Extended-nonnegative symmetrized supremum norm `‖w‖_∞ = sup_x max(w(x), 1/w(x))`. -/
noncomputable def symmSupNorm {α : Type*} (w : α → ℝ) : ℝ≥0∞ :=
  ⨆ x : α, max (ENNReal.ofReal (w x)) (ENNReal.ofReal (w x))⁻¹

/-- Definitional unfolding of `symmSupNorm`. -/
theorem symmSupNorm_def {α : Type*} (w : α → ℝ) :
    symmSupNorm w = ⨆ x : α, max (ENNReal.ofReal (w x)) (ENNReal.ofReal (w x))⁻¹ := by rfl

/-- Real-valued symmetrized supremum norm `‖w‖_∞ = max_{x ∈ α} max(w(x), (w(x))⁻¹)` on a finite
type (returning `0` on an empty type). -/
noncomputable def symmSupNormReal {α : Type*} [Fintype α] (w : α → ℝ) : ℝ := by
  classical
  exact if h : Nonempty α then
    Finset.univ.sup' Finset.univ_nonempty (fun x ↦ max (w x) (w x)⁻¹)
  else 0

/-- Definitional unfolding of `symmSupNormReal`. -/
theorem symmSupNormReal_def {α : Type*} [Fintype α] (w : α → ℝ) :
    symmSupNormReal w =
      (by classical exact if h : Nonempty α then
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ max (w x) (w x)⁻¹)
      else 0) := by rfl

/-- On a nonempty finite type, `symmSupNormReal w` is the finite maximum of `max (w x) (w x)⁻¹`. -/
theorem symmSupNormReal_eq_sup' {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ) :
    symmSupNormReal w = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ max (w x) (w x)⁻¹) := by
  classical rw [symmSupNormReal_def, dite_eq_left ‹Nonempty α›]

/-- Every value `w x` is bounded above by `symmSupNormReal w`. -/
theorem le_symmSupNormReal {α : Type*} [Fintype α] (w : α → ℝ) (x : α) :
    w x ≤ symmSupNormReal w := by
  have hne : Nonempty α := ⟨x⟩
  rw [symmSupNormReal_eq_sup']
  exact (le_max_left _ _).trans (Finset.le_sup' (fun y ↦ max (w y) (w y)⁻¹) (Finset.mem_univ x))

/-- Every reciprocal `(w x)⁻¹` is bounded above by `symmSupNormReal w`. -/
theorem inv_le_symmSupNormReal {α : Type*} [Fintype α] (w : α → ℝ) (x : α) :
    (w x)⁻¹ ≤ symmSupNormReal w := by
  have hne : Nonempty α := ⟨x⟩
  rw [symmSupNormReal_eq_sup']
  exact (le_max_right _ _).trans (Finset.le_sup' (fun y ↦ max (w y) (w y)⁻¹) (Finset.mem_univ x))

/-- Whenever `0 < w x` at some point `x`, we have `1 ≤ symmSupNormReal w`. -/
theorem one_le_symmSupNormReal_of_pos {α : Type*} [Fintype α] {w : α → ℝ} {x : α} (hx : 0 < w x) :
    1 ≤ symmSupNormReal w := by
  rcases le_or_gt 1 (w x) with h1 | h1
  · exact h1.trans (le_symmSupNormReal w x)
  · have hinv : 1 ≤ (w x)⁻¹ := (one_le_inv₀ hx).mpr h1.le
    exact hinv.trans (inv_le_symmSupNormReal w x)

/-- For probability measures `Q` and `P` on a finite space with `P` full-support,
`1 ≤ symmSupNormReal (importanceWeight Q P)`. -/
theorem one_le_symmSupNormReal_importanceWeight [Fintype α] [MeasurableSingletonClass α]
    (Q P : Measure α) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) :
    1 ≤ symmSupNormReal (importanceWeight Q P) := by
  by_contra! hlt
  have hne : Nonempty α := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have huniv : (Set.univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr hempty
    have h1 : P.real Set.univ = 1 := probReal_univ
    rw [huniv, measureReal_empty] at h1
    norm_num at h1
  have hsum : ∑ x : α, Q.real {x} < ∑ x : α, P.real {x} := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ ?_
    have hw : importanceWeight Q P x < 1 := (le_symmSupNormReal _ x).trans_lt hlt
    rw [importanceWeight_def, div_lt_one (hP x)] at hw
    exact hw
  have hQ1 : ∑ x : α, Q.real {x} = 1 := by rw [sum_measureReal_singleton, probReal_univ]
  have hP1 : ∑ x : α, P.real {x} = 1 := by rw [sum_measureReal_singleton, probReal_univ]
  linarith

/-- Whenever `0 < w x`, `|Real.log (w x)| ≤ Real.log (symmSupNormReal w)`. -/
theorem abs_log_le_log_symmSupNormReal {α : Type*} [Fintype α] {w : α → ℝ} {x : α}
    (hx : 0 < w x) :
    |Real.log (w x)| ≤ Real.log (symmSupNormReal w) := by
  have h1 : 0 < symmSupNormReal w := zero_lt_one.trans_le (one_le_symmSupNormReal_of_pos hx)
  rw [abs_le]
  refine ⟨?_, Real.log_le_log hx (le_symmSupNormReal w x)⟩
  have hinv : Real.log (w x)⁻¹ ≤ Real.log (symmSupNormReal w) :=
    Real.log_le_log (inv_pos.mpr hx) (inv_le_symmSupNormReal w x)
  rw [Real.log_inv] at hinv
  linarith

/-- When `w x > 0` for all `x`, `symmSupNorm w = ENNReal.ofReal (symmSupNormReal w)`. -/
theorem symmSupNorm_eq_ofReal_symmSupNormReal {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ x : α, 0 < w x) :
    symmSupNorm w = ENNReal.ofReal (symmSupNormReal w) := by
  rw [symmSupNorm_def]
  rcases isEmpty_or_nonempty α with hempty | hne
  · simp [symmSupNormReal_def, dite_eq_right (not_nonempty_iff.mpr hempty)]
  · rw [symmSupNormReal_eq_sup']
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [max_le_iff]
      refine ⟨ENNReal.ofReal_le_ofReal ((le_symmSupNormReal w x).trans_eq
        (symmSupNormReal_eq_sup' w)), ?_⟩
      rw [← ENNReal.ofReal_inv_of_pos (hw x)]
      exact ENNReal.ofReal_le_ofReal ((inv_le_symmSupNormReal w x).trans_eq
        (symmSupNormReal_eq_sup' w))
    · obtain ⟨x, _, hx_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun y ↦ max (w y) (w y)⁻¹)
      calc ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun y ↦ max (w y) (w y)⁻¹))
          = ENNReal.ofReal (max (w x) (w x)⁻¹) := congrArg ENNReal.ofReal hx_eq
        _ = max (ENNReal.ofReal (w x)) (ENNReal.ofReal (w x))⁻¹ := by
            rw [ENNReal.ofReal_max (w x) (w x)⁻¹, ENNReal.ofReal_inv_of_pos (hw x)]
        _ ≤ ⨆ y : α, max (ENNReal.ofReal (w y)) (ENNReal.ofReal (w y))⁻¹ :=
            le_iSup (fun y ↦ max (ENNReal.ofReal (w y)) (ENNReal.ofReal (w y))⁻¹) x

/-- Bound `klDivReal Q P ∈ [0, log ‖w‖_∞]` for `Q = w · P` (`newdefs.tex`, line 7). -/
theorem klDivReal_le_log_symmSupNormReal [Fintype α] [MeasurableSingletonClass α]
    (Q P : Measure α) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) :
    0 ≤ klDivReal Q P ∧ klDivReal Q P ≤ Real.log (symmSupNormReal (importanceWeight Q P)) := by
  refine ⟨klDivReal_nonneg Q P, ?_⟩
  have hPne : ∀ x : α, P {x} ≠ 0 := fun x hx ↦ by
    have h0 := hP x
    rw [Measure.real, hx] at h0
    simp at h0
  rw [klDivReal_eq_sum_log_singleton Q P hPne]
  have h1 : 0 < symmSupNormReal (importanceWeight Q P) :=
    zero_lt_one.trans_le (one_le_symmSupNormReal_importanceWeight Q P hP)
  calc ∑ x : α, Q.real {x} * Real.log (Q.real {x} / P.real {x})
      ≤ ∑ x : α, Q.real {x} * Real.log (symmSupNormReal (importanceWeight Q P)) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rcases (measureReal_nonneg (μ := Q) (s := {x})).eq_or_lt with hQx0 | hQx
        · simp [← hQx0]
        · exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (importanceWeight_pos hQx (hP x))
              (le_symmSupNormReal (importanceWeight Q P) x)) hQx.le
    _ = (∑ x : α, Q.real {x}) * Real.log (symmSupNormReal (importanceWeight Q P)) := by
        rw [Finset.sum_mul]
    _ = Real.log (symmSupNormReal (importanceWeight Q P)) := by
        rw [sum_measureReal_singleton, probReal_univ, one_mul]

end ImportanceWeights

/-! ### Ideal, exact, and approximate multi-group attribution -/

section AttributionDefs

variable {α : Type*} [MeasurableSpace α]

/-- **Ideal multi-group attribution** (`\label{def:id-attr}`): for every `C ∈ Cset`,
`Q.real C = R.real C` and `klDiv (Q[|C]) (P[|C]) = klDiv (R[|C]) (P[|C])`. -/
def IsIdealMultiGroupAttribution (P R Q : Measure α) (Cset : Set (Set α)) : Prop :=
  ∀ C ∈ Cset, Q.real C = R.real C ∧ klDiv (Q[|C]) (P[|C]) = klDiv (R[|C]) (P[|C])

/-- Definitional unfolding of `IsIdealMultiGroupAttribution`. -/
theorem isIdealMultiGroupAttribution_iff (P R Q : Measure α) (Cset : Set (Set α)) :
    IsIdealMultiGroupAttribution P R Q Cset ↔
      ∀ C ∈ Cset, Q.real C = R.real C ∧ klDiv (Q[|C]) (P[|C]) = klDiv (R[|C]) (P[|C]) := by
  rfl

/-- **Exact multi-group attribution** (`\label{def:attr}`): for every `C ∈ Cset`,
`Q.real C = R.real C` and
`klDiv (R[|C]) (Q[|C]) + klDiv (Q[|C]) (P[|C]) = klDiv (R[|C]) (P[|C])`. -/
def IsMultiGroupAttribution (P R Q : Measure α) (Cset : Set (Set α)) : Prop :=
  ∀ C ∈ Cset, Q.real C = R.real C ∧
    klDiv (R[|C]) (Q[|C]) + klDiv (Q[|C]) (P[|C]) = klDiv (R[|C]) (P[|C])

/-- Definitional unfolding of `IsMultiGroupAttribution`. -/
theorem isMultiGroupAttribution_iff (P R Q : Measure α) (Cset : Set (Set α)) :
    IsMultiGroupAttribution P R Q Cset ↔
      ∀ C ∈ Cset, Q.real C = R.real C ∧
        klDiv (R[|C]) (Q[|C]) + klDiv (Q[|C]) (P[|C]) = klDiv (R[|C]) (P[|C]) := by
  rfl

/-- **Soundness** (`\eqref{eq:att2.1}`): exact multi-group attribution implies
`klDiv (Q[|C]) (P[|C]) ≤ klDiv (R[|C]) (P[|C])` for every `C ∈ Cset`. -/
theorem klDiv_cond_le_of_isMultiGroupAttribution {P R Q : Measure α} {Cset : Set (Set α)}
    (h : IsMultiGroupAttribution P R Q Cset) {C : Set α} (hC : C ∈ Cset) :
    klDiv (Q[|C]) (P[|C]) ≤ klDiv (R[|C]) (P[|C]) := by
  rw [← (h C hC).2]
  exact le_add_self

/-- **Improvement** (`\eqref{eq:att2.2}`): exact multi-group attribution implies
`klDiv (R[|C]) (Q[|C]) ≤ klDiv (R[|C]) (P[|C])` for every `C ∈ Cset`. -/
theorem klDiv_cond_target_le_of_isMultiGroupAttribution {P R Q : Measure α} {Cset : Set (Set α)}
    (h : IsMultiGroupAttribution P R Q Cset) {C : Set α} (hC : C ∈ Cset) :
    klDiv (R[|C]) (Q[|C]) ≤ klDiv (R[|C]) (P[|C]) := by
  rw [← (h C hC).2]
  exact le_self_add

/-- Real-valued soundness `klDivReal (Q[|C]) (P[|C]) ≤ klDivReal (R[|C]) (P[|C])` under
`IsMultiGroupAttribution` when `klDiv (R[|C]) (P[|C]) ≠ ∞`. -/
theorem klDivReal_cond_le_of_isMultiGroupAttribution {P R Q : Measure α} {Cset : Set (Set α)}
    (h : IsMultiGroupAttribution P R Q Cset) {C : Set α} (hC : C ∈ Cset)
    (hfin : klDiv (R[|C]) (P[|C]) ≠ ∞) :
    klDivReal (Q[|C]) (P[|C]) ≤ klDivReal (R[|C]) (P[|C]) :=
  ENNReal.toReal_mono hfin (klDiv_cond_le_of_isMultiGroupAttribution h hC)

/-- Real-valued improvement `klDivReal (R[|C]) (Q[|C]) ≤ klDivReal (R[|C]) (P[|C])` under
`IsMultiGroupAttribution` when `klDiv (R[|C]) (P[|C]) ≠ ∞`. -/
theorem klDivReal_cond_target_le_of_isMultiGroupAttribution {P R Q : Measure α} {Cset : Set (Set α)}
    (h : IsMultiGroupAttribution P R Q Cset) {C : Set α} (hC : C ∈ Cset)
    (hfin : klDiv (R[|C]) (P[|C]) ≠ ∞) :
    klDivReal (R[|C]) (Q[|C]) ≤ klDivReal (R[|C]) (P[|C]) :=
  ENNReal.toReal_mono hfin (klDiv_cond_target_le_of_isMultiGroupAttribution h hC)

/-- **Approximate `(a, b)` multi-group attribution** (`\label{def:ab-attr}`): for every `C ∈ Cset`,
`|Q.real C - R.real C| ≤ a` and, whenever `0 < R.real C`, `0 < Q.real C`,
`klDiv (R[|C]) (Q[|C]) ≠ ∞`, and
`|klDivReal (R[|C]) (Q[|C]) + klDivReal (Q[|C]) (P[|C]) - klDivReal (R[|C]) (P[|C])| ≤
  b / R.real C`. -/
def IsApproxMultiGroupAttribution (a b : ℝ) (P R Q : Measure α) (Cset : Set (Set α)) : Prop :=
  ∀ C ∈ Cset, |Q.real C - R.real C| ≤ a ∧
    (0 < R.real C → 0 < Q.real C ∧ klDiv (R[|C]) (Q[|C]) ≠ ∞ ∧
      |klDivReal (R[|C]) (Q[|C]) + klDivReal (Q[|C]) (P[|C]) -
        klDivReal (R[|C]) (P[|C])| ≤ b / R.real C)

/-- Definitional unfolding of `IsApproxMultiGroupAttribution`. -/
theorem isApproxMultiGroupAttribution_iff (a b : ℝ) (P R Q : Measure α) (Cset : Set (Set α)) :
    IsApproxMultiGroupAttribution a b P R Q Cset ↔
      ∀ C ∈ Cset, |Q.real C - R.real C| ≤ a ∧
        (0 < R.real C → 0 < Q.real C ∧ klDiv (R[|C]) (Q[|C]) ≠ ∞ ∧
          |klDivReal (R[|C]) (Q[|C]) + klDivReal (Q[|C]) (P[|C]) -
            klDivReal (R[|C]) (P[|C])| ≤ b / R.real C) := by
  rfl

/-- Exact multi-group attribution implies `(0, 0)` multi-group attribution when `P` charges every
singleton on a finite discrete space. -/
theorem isApproxMultiGroupAttribution_of_isMultiGroupAttribution [Finite α]
    [MeasurableSingletonClass α] {P R Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure R]
    {Cset : Set (Set α)} (hP : ∀ x : α, P {x} ≠ 0) (h : IsMultiGroupAttribution P R Q Cset) :
    IsApproxMultiGroupAttribution 0 0 P R Q Cset := by
  cases nonempty_fintype α
  intro C hC
  obtain ⟨hQR, hpyth⟩ := h C hC
  refine ⟨by simp [hQR], fun hRC ↦ ?_⟩
  have hQC : 0 < Q.real C := hQR.symm ▸ hRC
  have hR_ne : R C ≠ 0 := by
    intro h0
    rw [Measure.real, h0] at hRC
    simp at hRC
  have hP_ne : P C ≠ 0 := by
    intro h0
    have hC_empty : C = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      hP x (measure_mono_null (Set.singleton_subset_iff.mpr hx) h0)
    subst hC_empty
    simp at hRC
  have hRP_fin : klDiv (R[|C]) (P[|C]) ≠ ∞ := by
    have hRP_ac : R[|C] ≪ P[|C] := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      rw [cond_apply (C.toFinite.measurableSet), mul_eq_zero] at hs
      rcases hs with hinv | hPs
      · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top P C))
      · have hCs : C ∩ s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          hP x (measure_mono_null (Set.singleton_subset_iff.mpr hx) hPs)
        rw [cond_apply (C.toFinite.measurableSet), hCs, measure_empty, mul_zero]
    have : IsProbabilityMeasure (R[|C]) := cond_isProbabilityMeasure hR_ne
    have : IsProbabilityMeasure (P[|C]) := cond_isProbabilityMeasure hP_ne
    exact klDiv_ne_top hRP_ac Integrable.of_finite
  rw [← hpyth] at hRP_fin
  obtain ⟨hRQ_fin, hQP_fin⟩ := ENNReal.add_ne_top.mp hRP_fin
  have hreal : klDivReal (R[|C]) (Q[|C]) + klDivReal (Q[|C]) (P[|C]) =
      klDivReal (R[|C]) (P[|C]) := by
    rw [klDivReal_def, klDivReal_def, klDivReal_def, ← ENNReal.toReal_add hRQ_fin hQP_fin, hpyth]
  refine ⟨hQC, hRQ_fin, ?_⟩
  simp [sub_eq_zero.mpr hreal]

/-- **Approximate soundness** (`\eqref{eq:ab-att2.1}`): for `C ∈ Cset` with `0 < R.real C`,
`klDivReal (Q[|C]) (P[|C]) - b / R.real C ≤ klDivReal (R[|C]) (P[|C])`. -/
theorem klDivReal_cond_le_of_isApproxMultiGroupAttribution {a b : ℝ} {P R Q : Measure α}
    {Cset : Set (Set α)} (h : IsApproxMultiGroupAttribution a b P R Q Cset)
    {C : Set α} (hC : C ∈ Cset) (hRC : 0 < R.real C) :
    klDivReal (Q[|C]) (P[|C]) - b / R.real C ≤ klDivReal (R[|C]) (P[|C]) := by
  have hpyth := (abs_le.mp ((h C hC).2 hRC).2.2).2
  linarith [klDivReal_nonneg (R[|C]) (Q[|C])]

/-- **Approximate improvement** (`\eqref{eq:ab-att2.2}`): for `C ∈ Cset` with `0 < R.real C`,
`klDivReal (R[|C]) (Q[|C]) - b / R.real C ≤ klDivReal (R[|C]) (P[|C])`. -/
theorem klDivReal_cond_target_le_of_isApproxMultiGroupAttribution {a b : ℝ} {P R Q : Measure α}
    {Cset : Set (Set α)} (h : IsApproxMultiGroupAttribution a b P R Q Cset)
    {C : Set α} (hC : C ∈ Cset) (hRC : 0 < R.real C) :
    klDivReal (R[|C]) (Q[|C]) - b / R.real C ≤ klDivReal (R[|C]) (P[|C]) := by
  have hpyth := (abs_le.mp ((h C hC).2 hRC).2.2).2
  linarith [klDivReal_nonneg (Q[|C]) (P[|C])]

end AttributionDefs

/-! ### Multiaccuracy and the multiaccuracy polytope -/

section Multiaccuracy

variable {α : Type*} [MeasurableSpace α]

/-- **`a`-Multiaccuracy** (`newdefs.tex`, line 31): `Q` is `a`-multiaccurate for `(R, Cset)` if
`|Q.real C - R.real C| ≤ a` for all `C ∈ Cset`. -/
def IsMultiaccurate (a : ℝ) (R Q : Measure α) (Cset : Set (Set α)) : Prop :=
  ∀ C ∈ Cset, |Q.real C - R.real C| ≤ a

/-- Definitional unfolding of `IsMultiaccurate`. -/
theorem isMultiaccurate_iff (a : ℝ) (R Q : Measure α) (Cset : Set (Set α)) :
    IsMultiaccurate a R Q Cset ↔ ∀ C ∈ Cset, |Q.real C - R.real C| ≤ a := by
  rfl

/-- Approximate multi-group attribution implies multiaccuracy. -/
theorem isMultiaccurate_of_isApproxMultiGroupAttribution {a b : ℝ} {P R Q : Measure α}
    {Cset : Set (Set α)} (h : IsApproxMultiGroupAttribution a b P R Q Cset) :
    IsMultiaccurate a R Q Cset :=
  fun C hC ↦ (h C hC).1

/-- The **`a`-multiaccuracy polytope** `K^a(R, Cset)` (`newdefs.tex`, line 31; `multiacc.tex`,
line 6), represented as the set of `a`-multiaccurate probability measures for `(R, Cset)`. -/
def multiaccuracyPolytope (a : ℝ) (R : Measure α) (Cset : Set (Set α)) :
    Set (ProbabilityMeasure α) :=
  {Q | IsMultiaccurate a R (Q : Measure α) Cset}

/-- Membership characterization for `multiaccuracyPolytope`. -/
theorem mem_multiaccuracyPolytope_iff (a : ℝ) (R : Measure α) (Cset : Set (Set α))
    (Q : ProbabilityMeasure α) :
    Q ∈ multiaccuracyPolytope a R Cset ↔ ∀ C ∈ Cset, |(Q : Measure α).real C - R.real C| ≤ a := by
  rfl

/-- For any `a ≥ 0` and probability measure `R`, `K^a(R, Cset)` is nonempty (`R ∈ K^a(R, Cset)`). -/
theorem nonempty_multiaccuracyPolytope {a : ℝ} (ha : 0 ≤ a) (R : Measure α)
    [IsProbabilityMeasure R] (Cset : Set (Set α)) :
    (multiaccuracyPolytope a R Cset).Nonempty :=
  ⟨⟨R, inferInstance⟩, fun C _ ↦ by simpa using ha⟩

/-- The set of `a`-multiaccurate probability measures `{Q : Measure α | IsProbabilityMeasure Q ∧
IsMultiaccurate a R Q Cset}` is `ℝ≥0`-convex (`multiacc.tex`, line 6). -/
theorem convex_multiaccuracyMeasures (a : ℝ) (R : Measure α) (Cset : Set (Set α)) :
    Convex ℝ≥0 {Q : Measure α | IsProbabilityMeasure Q ∧ IsMultiaccurate a R Q Cset} := by
  rintro Q₁ ⟨hQ₁, hm₁⟩ Q₂ ⟨hQ₂, hm₂⟩ u v _ _ huv
  have hprob : IsProbabilityMeasure (u • Q₁ + v • Q₂) := by
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add, huv, ENNReal.coe_one]
  refine ⟨hprob, fun C hC ↦ ?_⟩
  have hreal : (u • Q₁ + v • Q₂).real C = (u : ℝ) * Q₁.real C + (v : ℝ) * Q₂.real C := by
    rw [Measure.real, add_apply, smul_apply, smul_apply,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top Q₁ C))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top Q₂ C)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    rfl
  have huvR : (u : ℝ) + (v : ℝ) = 1 := by exact_mod_cast huv
  rw [hreal, show (u : ℝ) * Q₁.real C + (v : ℝ) * Q₂.real C - R.real C =
      (u : ℝ) * (Q₁.real C - R.real C) + (v : ℝ) * (Q₂.real C - R.real C) by
    calc (u : ℝ) * Q₁.real C + (v : ℝ) * Q₂.real C - R.real C
        = (u : ℝ) * Q₁.real C + (v : ℝ) * Q₂.real C - ((u : ℝ) + (v : ℝ)) * R.real C := by
            rw [huvR, one_mul]
      _ = _ := by ring]
  calc |(u : ℝ) * (Q₁.real C - R.real C) + (v : ℝ) * (Q₂.real C - R.real C)|
      ≤ |(u : ℝ) * (Q₁.real C - R.real C)| + |(v : ℝ) * (Q₂.real C - R.real C)| := abs_add_le _ _
    _ = (u : ℝ) * |Q₁.real C - R.real C| + (v : ℝ) * |Q₂.real C - R.real C| := by
        rw [abs_mul, abs_mul, abs_of_nonneg u.coe_nonneg, abs_of_nonneg v.coe_nonneg]
    _ ≤ (u : ℝ) * a + (v : ℝ) * a := add_le_add (mul_le_mul_of_nonneg_left (hm₁ C hC) u.coe_nonneg)
        (mul_le_mul_of_nonneg_left (hm₂ C hC) v.coe_nonneg)
    _ = ((u : ℝ) + (v : ℝ)) * a := by ring
    _ = a := by rw [huvR, one_mul]

/-- The `a`-multiaccuracy polytope viewed as real density vectors on a finite space is `ℝ`-convex
(`multiacc.tex`, line 6). -/
theorem convex_multiaccuracyDensitySet [Fintype α]
    (a : ℝ) (R : Measure α) (Cset : Set (Set α)) :
    Convex ℝ {q : α → ℝ | (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      ∀ C ∈ Cset, |∑ x, C.indicator q x - R.real C| ≤ a} := by
  rintro q₁ ⟨hq₁_nn, hq₁_sum, hq₁_m⟩ q₂ ⟨hq₂_nn, hq₂_sum, hq₂_m⟩ u v hu hv huv
  refine ⟨fun x ↦ add_nonneg (mul_nonneg hu (hq₁_nn x)) (mul_nonneg hv (hq₂_nn x)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hq₁_sum, hq₂_sum, mul_one, huv]
  · intro C hC
    have hind : ∑ x : α, C.indicator (u • q₁ + v • q₂) x =
        u * ∑ x : α, C.indicator q₁ x + v * ∑ x : α, C.indicator q₂ x := by
      have hpt : ∀ x : α, C.indicator (u • q₁ + v • q₂) x =
          u * C.indicator q₁ x + v * C.indicator q₂ x := fun x ↦ by
        by_cases hx : x ∈ C <;> simp [hx]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hind, show u * ∑ x, C.indicator q₁ x + v * ∑ x, C.indicator q₂ x - R.real C =
        u * (∑ x, C.indicator q₁ x - R.real C) + v * (∑ x, C.indicator q₂ x - R.real C) by
      calc u * ∑ x, C.indicator q₁ x + v * ∑ x, C.indicator q₂ x - R.real C
          = u * ∑ x, C.indicator q₁ x + v * ∑ x, C.indicator q₂ x - (u + v) * R.real C := by
              rw [huv, one_mul]
        _ = _ := by ring]
    calc |u * (∑ x, C.indicator q₁ x - R.real C) + v * (∑ x, C.indicator q₂ x - R.real C)|
        ≤ |u * (∑ x, C.indicator q₁ x - R.real C)| +
            |v * (∑ x, C.indicator q₂ x - R.real C)| := abs_add_le _ _
      _ = u * |∑ x, C.indicator q₁ x - R.real C| + v * |∑ x, C.indicator q₂ x - R.real C| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * a + v * a :=
          add_le_add (mul_le_mul_of_nonneg_left (hq₁_m C hC) hu)
            (mul_le_mul_of_nonneg_left (hq₂_m C hC) hv)
      _ = (u + v) * a := by ring
      _ = a := by rw [huv, one_mul]

end Multiaccuracy

/-! ### Partitions, `(R, S)`-reweighting, and multicalibration -/

section PartitionsAndMulticalibration

variable {α ι : Type*}

/-- A family `S : ι → Set α` is a **partition** of `α` if its cells are pairwise disjoint and cover
`Set.univ` (`newdefs.tex`, line 37). -/
def IsPartition (S : ι → Set α) : Prop :=
  Pairwise (Disjoint on S) ∧ (⋃ i, S i) = Set.univ

/-- Definitional unfolding of `IsPartition`. -/
theorem isPartition_iff (S : ι → Set α) :
    IsPartition S ↔ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = Set.univ := by rfl

/-- Given a partition `S : ι → Set α` and a point `x : α`, the unique cell index `i` with
`x ∈ S i`. -/
noncomputable def partitionCell (S : ι → Set α) (hS : IsPartition S) (x : α) : ι := by
  classical
  have hx : x ∈ ⋃ i, S i := by rw [hS.2]; exact Set.mem_univ x
  exact Classical.choose (Set.mem_iUnion.mp hx)

/-- Every point `x` belongs to `S (partitionCell S hS x)`. -/
theorem mem_partitionCell (S : ι → Set α) (hS : IsPartition S) (x : α) :
    x ∈ S (partitionCell S hS x) := by
  classical
  have hx : x ∈ ⋃ i, S i := by rw [hS.2]; exact Set.mem_univ x
  exact Classical.choose_spec (Set.mem_iUnion.mp hx)

/-- Uniqueness of the partition cell containing `x`. -/
theorem partitionCell_eq_of_mem {S : ι → Set α} (hS : IsPartition S) {i : ι} {x : α}
    (hx : x ∈ S i) : partitionCell S hS x = i := by
  by_contra hne
  exact (hS.1 hne).le_bot ⟨mem_partitionCell S hS x, hx⟩

section Reweighting

variable [MeasurableSpace α] [Fintype ι]

/-- The **`(R, S)`-reweighting** of `P` (`newdefs.tex`, line 38), defined via
`InformationTheory.partitionRecoveryMeasure`. -/
noncomputable def partitionReweighting (S : ι → Set α) (R P : Measure α) : Measure α :=
  partitionRecoveryMeasure S R P

/-- Definitional unfolding of `partitionReweighting`. -/
theorem partitionReweighting_def (S : ι → Set α) (R P : Measure α) :
    partitionReweighting S R P = partitionRecoveryMeasure S R P := by rfl

/-- On a finite discrete space with `P` charging every singleton, `partitionReweighting S R P` is
a probability measure whenever `R` is a probability measure and `S` is a partition. -/
theorem isProbabilityMeasure_partitionReweighting [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α) [IsProbabilityMeasure R]
    [IsFiniteMeasure P] (hP : ∀ x : α, P {x} ≠ 0) :
    IsProbabilityMeasure (partitionReweighting S R P) := by
  cases nonempty_fintype α
  rw [partitionReweighting_def]
  refine isProbabilityMeasure_partitionRecoveryMeasure S (fun i ↦ (S i).toFinite.measurableSet)
    hS.1 hS.2 R P fun i hPi ↦ ?_
  have hSi_empty : S i = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    hP x (measure_mono_null (Set.singleton_subset_iff.mpr hx) hPi)
  simp [hSi_empty]

/-- Pointwise singleton mass of `partitionReweighting S R P` on a finite discrete space:
for `x ∈ S i`,
`(partitionReweighting S R P).real {x} = (R.real (S i) / P.real (S i)) * P.real {x}`. -/
theorem partitionReweighting_real_singleton [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α)
    {i : ι} {x : α} (hx : x ∈ S i) :
    (partitionReweighting S R P).real {x} = (R.real (S i) / P.real (S i)) * P.real {x} := by
  cases nonempty_fintype α
  classical
  rw [partitionReweighting_def, Measure.real,
    partitionRecoveryMeasure_apply S (fun j ↦ (S j).toFinite.measurableSet) R P
      (measurableSet_singleton x),
    Finset.sum_eq_single i]
  · have hinter : ({x} : Set α) ∩ S i = {x} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)
    rw [hinter]
    by_cases hPi : P (S i) = 0
    · have hPx : P {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hPi
      simp [Measure.real, hPi, hPx]
    · rw [ENNReal.toReal_mul, ENNReal.toReal_div]
      rfl
  · intro j _ hji
    have hinter : ({x} : Set α) ∩ S j = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
      rw [Set.mem_inter_iff, Set.mem_singleton_iff] at hy
      obtain ⟨rfl, hyj⟩ := hy
      exact (hS.1 hji).le_bot ⟨hyj, hx⟩
    simp [hinter]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- On a cell `S i` with `P.real {y} ≠ 0`, the importance weight of `partitionReweighting S R P`
relative to `P` is constant and equal to `R.real (S i) / P.real (S i)`. -/
theorem importanceWeight_partitionReweighting_of_mem [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (R P : Measure α)
    (hP : ∀ y : α, P.real {y} ≠ 0) {i : ι} {x : α} (hx : x ∈ S i) :
    importanceWeight (partitionReweighting S R P) P x = R.real (S i) / P.real (S i) := by
  rw [importanceWeight_def, partitionReweighting_real_singleton S hS R P hx,
    mul_div_cancel_right₀ _ (hP x)]

/-- Extended-nonnegative norm contraction `‖w‖_∞ ≤ ‖w^*‖_∞` (`newdefs.tex`, line 40): the
symmetrized norm of `(R, S)`-reweighting weights never exceeds that of the ground-truth weights
`w^*(x) = R(x) / P(x)`. -/
theorem symmSupNorm_partitionReweighting_le [Finite α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (hSne : ∀ i : ι, (S i).Nonempty)
    (R P : Measure α) [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) :
    symmSupNorm (importanceWeight (partitionReweighting S R P) P) ≤
      symmSupNorm (importanceWeight R P) := by
  cases nonempty_fintype α
  classical
  have hPne : ∀ x : α, P.real {x} ≠ 0 := fun x ↦ (hP x).ne'
  rw [symmSupNorm_def]
  refine iSup_le fun x ↦ ?_
  set i := partitionCell S hS x
  have hx : x ∈ S i := mem_partitionCell S hS x
  have hw_eq : importanceWeight (partitionReweighting S R P) P x = R.real (S i) / P.real (S i) :=
    importanceWeight_partitionReweighting_of_mem S hS R P hPne hx
  rw [hw_eq]
  have hSi_fin : (S i).Finite := (S i).toFinite
  have hSi_ne : hSi_fin.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := hSne i
    exact ⟨y, hSi_fin.mem_toFinset.mpr hy⟩
  have hPSi_pos : 0 < P.real (S i) := by
    obtain ⟨y, hy⟩ := hSne i
    exact lt_of_lt_of_le (hP y) (measureReal_mono (Set.singleton_subset_iff.mpr hy))
  have hunion : (⋃ y ∈ hSi_fin.toFinset, ({y} : Set α)) = S i := by
    ext y; simp
  have hR_sum : R.real (S i) = ∑ y ∈ hSi_fin.toFinset, P.real {y} * importanceWeight R P y := by
    conv_lhs => rw [← hunion]
    rw [measureReal_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_singleton.mpr hyz)
      (fun y _ ↦ measurableSet_singleton y)]
    exact Finset.sum_congr rfl fun y _ ↦ (mul_importanceWeight_eq (hPne y)).symm
  have hP_sum : P.real (S i) = ∑ y ∈ hSi_fin.toFinset, P.real {y} := by
    conv_lhs => rw [← hunion]
    exact measureReal_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_singleton.mpr hyz)
      (fun y _ ↦ measurableSet_singleton y)
  rw [max_le_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨y₀, _, hy₀_max⟩ :=
      Finset.exists_mem_eq_sup' hSi_ne (fun y ↦ importanceWeight R P y)
    have hle : R.real (S i) / P.real (S i) ≤ importanceWeight R P y₀ := by
      rw [div_le_iff₀ hPSi_pos, hR_sum, hP_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [mul_comm (importanceWeight R P y₀)]
      refine mul_le_mul_of_nonneg_left ?_ (hP y).le
      rw [← hy₀_max]
      exact Finset.le_sup' (fun z ↦ importanceWeight R P z) hy
    exact (ENNReal.ofReal_le_ofReal hle).trans
      ((le_max_left _ _).trans (le_iSup (fun z ↦ max (ENNReal.ofReal (importanceWeight R P z))
        (ENNReal.ofReal (importanceWeight R P z))⁻¹) y₀))
  · by_cases hzero : ∃ y ∈ hSi_fin.toFinset, R.real {y} = 0
    · obtain ⟨y₀, _, hy₀⟩ := hzero
      have hw₀ : importanceWeight R P y₀ = 0 := by simp [importanceWeight_def, hy₀]
      have htop : (ENNReal.ofReal (importanceWeight R P y₀))⁻¹ = ∞ := by simp [hw₀]
      have hle_sup : (ENNReal.ofReal (importanceWeight R P y₀))⁻¹ ≤
          symmSupNorm (importanceWeight R P) :=
        (le_max_right _ _).trans (le_iSup (fun z ↦ max (ENNReal.ofReal (importanceWeight R P z))
          (ENNReal.ofReal (importanceWeight R P z))⁻¹) y₀)
      rw [htop] at hle_sup
      exact le_top.trans hle_sup
    · push Not at hzero
      have hw_pos : ∀ y ∈ hSi_fin.toFinset, 0 < importanceWeight R P y := fun y hy ↦
        importanceWeight_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm (hzero y hy))) (hP y)
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
        Finset.exists_mem_eq_inf' hSi_ne (fun y ↦ importanceWeight R P y)
      have hw₀_pos : 0 < importanceWeight R P y₀ := hw_pos y₀ hy₀_mem
      have hge : importanceWeight R P y₀ ≤ R.real (S i) / P.real (S i) := by
        rw [le_div_iff₀ hPSi_pos, hR_sum, hP_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [mul_comm (importanceWeight R P y₀)]
        refine mul_le_mul_of_nonneg_left ?_ (hP y).le
        rw [← hy₀_min]
        exact Finset.inf'_le (fun z ↦ importanceWeight R P z) hy
      have hinv_le : (R.real (S i) / P.real (S i))⁻¹ ≤ (importanceWeight R P y₀)⁻¹ :=
        inv_anti₀ hw₀_pos hge
      calc (ENNReal.ofReal (R.real (S i) / P.real (S i)))⁻¹
          = ENNReal.ofReal (R.real (S i) / P.real (S i))⁻¹ :=
            (ENNReal.ofReal_inv_of_pos (hw₀_pos.trans_le hge)).symm
        _ ≤ ENNReal.ofReal (importanceWeight R P y₀)⁻¹ := ENNReal.ofReal_le_ofReal hinv_le
        _ = (ENNReal.ofReal (importanceWeight R P y₀))⁻¹ := ENNReal.ofReal_inv_of_pos hw₀_pos
        _ ≤ symmSupNorm (importanceWeight R P) :=
            (le_max_right _ _).trans (le_iSup (fun z ↦ max (ENNReal.ofReal (importanceWeight R P z))
              (ENNReal.ofReal (importanceWeight R P z))⁻¹) y₀)

/-- Real-valued norm contraction `‖w‖_∞ ≤ ‖w^*‖_∞` when both `P` and `R` have full support
(`newdefs.tex`, line 40). -/
theorem symmSupNormReal_partitionReweighting_le [Fintype α] [MeasurableSingletonClass α]
    (S : ι → Set α) (hS : IsPartition S) (hSne : ∀ i : ι, (S i).Nonempty)
    (R P : Measure α) [IsFiniteMeasure R] [IsFiniteMeasure P]
    (hP : ∀ x : α, 0 < P.real {x}) (hR : ∀ x : α, 0 < R.real {x}) :
    symmSupNormReal (importanceWeight (partitionReweighting S R P) P) ≤
      symmSupNormReal (importanceWeight R P) := by
  rcases isEmpty_or_nonempty α with hempty | ⟨⟨x₀⟩⟩
  · simp [symmSupNormReal_def, dite_eq_right (not_nonempty_iff.mpr hempty)]
  · have hw_pos : ∀ x : α, 0 < importanceWeight (partitionReweighting S R P) P x := fun x ↦ by
      set i := partitionCell S hS x
      have hx : x ∈ S i := mem_partitionCell S hS x
      rw [importanceWeight_partitionReweighting_of_mem S hS R P (fun y ↦ (hP y).ne') hx]
      obtain ⟨y, hy⟩ := hSne i
      exact div_pos (lt_of_lt_of_le (hR y) (measureReal_mono (Set.singleton_subset_iff.mpr hy)))
        (lt_of_lt_of_le (hP y) (measureReal_mono (Set.singleton_subset_iff.mpr hy)))
    have hwstar_pos : ∀ x : α, 0 < importanceWeight R P x := fun x ↦
      importanceWeight_pos (hR x) (hP x)
    have hle := symmSupNorm_partitionReweighting_le S hS hSne R P hP
    rw [symmSupNorm_eq_ofReal_symmSupNormReal hw_pos,
      symmSupNorm_eq_ofReal_symmSupNormReal hwstar_pos] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans
      (one_le_symmSupNormReal_of_pos (hwstar_pos x₀)))).mp hle

/-- **`a`-Approximate multicalibration** (`\label{def:mcab}`, `newdefs.tex`, lines 60–67):
the partition `S` is `a`-approximately multi-calibrated for `(P, R, Cset)` if for all `C ∈ Cset`,
`∑ i, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C| ≤ a`. -/
def IsApproxMulticalibratedPartition (a : ℝ) (P R : Measure α) (S : ι → Set α)
    (Cset : Set (Set α)) : Prop :=
  ∀ C ∈ Cset, ∑ i : ι, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C| ≤ a

/-- Definitional unfolding of `IsApproxMulticalibratedPartition`. -/
theorem isApproxMulticalibratedPartition_iff (a : ℝ) (P R : Measure α) (S : ι → Set α)
    (Cset : Set (Set α)) :
    IsApproxMulticalibratedPartition a P R S Cset ↔
      ∀ C ∈ Cset, ∑ i : ι, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C| ≤ a := by
  rfl

end Reweighting

section PointwiseMulticalibration

variable [MeasurableSpace α]

/-- **`a`-Multicalibration** (`newdefs.tex`, line 70–73): for every cell `S i` (with
`0 < R.real (S i)`) and every `C ∈ Cset`, `|(R[|S i]).real C - (P[|S i]).real C| ≤ a`. -/
def IsMulticalibratedPartition (a : ℝ) (P R : Measure α) (S : ι → Set α)
    (Cset : Set (Set α)) : Prop :=
  ∀ i : ι, 0 < R.real (S i) → ∀ C ∈ Cset, |(R[|S i]).real C - (P[|S i]).real C| ≤ a

/-- Definitional unfolding of `IsMulticalibratedPartition`. -/
theorem isMulticalibratedPartition_iff (a : ℝ) (P R : Measure α) (S : ι → Set α)
    (Cset : Set (Set α)) :
    IsMulticalibratedPartition a P R S Cset ↔
      ∀ i : ι, 0 < R.real (S i) → ∀ C ∈ Cset, |(R[|S i]).real C - (P[|S i]).real C| ≤ a := by
  rfl

/-- Pointwise `a`-multicalibration implies `a`-approximate multicalibration (`newdefs.tex`,
line 74). -/
theorem IsMulticalibratedPartition.isApproxMulticalibratedPartition [Finite α]
    [MeasurableSingletonClass α] [Fintype ι] {a : ℝ} {P R : Measure α}
    [IsProbabilityMeasure R] {S : ι → Set α} (hS : IsPartition S) {Cset : Set (Set α)}
    (h : IsMulticalibratedPartition a P R S Cset) :
    IsApproxMulticalibratedPartition a P R S Cset := by
  intro C hC
  calc ∑ i : ι, R.real (S i) * |(R[|S i]).real C - (P[|S i]).real C|
      ≤ ∑ i : ι, R.real (S i) * a := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases (measureReal_nonneg (μ := R) (s := S i)).eq_or_lt with hRi0 | hRi
        · simp [← hRi0]
        · exact mul_le_mul_of_nonneg_left (h i hRi C hC) hRi.le
    _ = (∑ i : ι, R.real (S i)) * a := by rw [Finset.sum_mul]
    _ = a := by
        have hsum : ∑ i : ι, R.real (S i) = 1 := by
          have hunion := measureReal_biUnion_finset (μ := R) (s := (Finset.univ : Finset ι))
            (fun i _ j _ hij ↦ hS.1 hij) (fun i _ ↦ (S i).toFinite.measurableSet)
          simpa [hS.2] using hunion.symm
        rw [hsum, one_mul]

end PointwiseMulticalibration

end PartitionsAndMulticalibration

end Papers.arxiv_2202_13576
