module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v2),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Algebra.Group.Basic
public import Papers.arxiv_2207_05982.MainResult

/-!
# Topological Vector Spaces, Finite-Dimensional Essential Smoothness, and Exposing Families

This module formalizes Examples 4.9 (`\label{examples:linear}`, lines 875–923 of
`submissionJMAA.tex`) of José M. Zapata, *"On the representation of weakly maxitive monetary risk
measures and their rate functions"* (`arXiv:2207.05982v2`):

1. **Topological vector spaces (`Examples 4.9(1)`)**: on a Hausdorff topological vector space `E`,
   `IsTopologicalAddGroup.regularSpace` makes `E` regular, and taking
   $\mathcal{H} = E^* \subseteq C(E, \mathbb{R})$ (`dualContinuousSet E`) yields a dual cumulant
   $\Lambda(y) = \overline{\phi}(y)$ (`dualCumulant`) with convex epigraph whose conjugate
   $\overline{\phi}_{E^*}^*$ coincides with the Fenchel conjugate `fenchelConjugateDual`.
2. **Finite dimension `ℝ^d` (`Examples 4.9(2)`)**:
   - **Erratum counterexample (`example49_missing_essential_smoothness_counterexample`)**: in
     `submissionJMAA.tex` lines 894 and 896, the text states that `(a)`–`(c)` alone imply
     `\eqref{eq:condition}`, omitting `(d)` (`IsEssentiallySmooth`, Dembo–Zeitouni Definition
     2.3.5, listed at line 892). On `Fin 1 → ℝ` with
     $\underline{\phi}(g) = \overline{\phi}(g) = \max(g(0), g(e_0))$, conditions `(a)`–`(c)` hold,
     $\Lambda(y) = \max(0, y(e_0))$, $\Lambda^*(x) = 0$ on $[0, 1]$ and $\infty$ outside, and
     $\mathscr{E} \subseteq \{0, e_0\}$, so richness fails on $(0, e_0)$.
   - **Repaired Dembo–Zeitouni Theorem 2.3.6(c) (`hasRichExposedPoints_of_isEssentiallySmooth`)**:
     adding `(d)` (`IsEssentiallySmooth`) ensures that every $y \in \mathrm{int}(D_\Lambda)$
     exposes $\nabla \Lambda(y) \in \mathscr{E}$ and $\nabla \Lambda(\mathrm{int}(D_\Lambda))$ is
     energy-dense in $\{x \mid \Lambda^*(x) < \infty\}$, yielding `HasRichExposedPoints`.
3. **Exposing families of functions (`Examples 4.9(3)`)**: `IsExposingFamily` for $(f_a)_{a \in E}$
   with $\overline{\phi}(f_x) = \underline{\phi}(f_x) = 0$, $f_a(x) \le f_x(x)$, and
   $f_x(y) < f_y(y)$ for $y \ne x$, proving $\mathscr{E} = E$, $\overline{I} = \underline{I} =
   \overline{\phi}_{\mathcal{H}}^* = \sup_{a \in E} f_a$, and full LDP and LP via Theorem 4.5.

## Main declarations

- `Papers.arxiv_2207_05982.dualContinuousSet`, `Papers.arxiv_2207_05982.dualCumulant`,
  `Papers.arxiv_2207_05982.fenchelConjugateDual`,
  `Papers.arxiv_2207_05982.conjugateOn_dualContinuousSet_eq_fenchelConjugateDual`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure.convex_epigraph_dualCumulant`.
- `Papers.arxiv_2207_05982.twoPointMaxRisk`,
  `Papers.arxiv_2207_05982.example49_missing_essential_smoothness_counterexample`.
- `Papers.arxiv_2207_05982.IsEssentiallySmooth`,
  `Papers.arxiv_2207_05982.hasRichExposedPoints_of_isEssentiallySmooth`.
- `Papers.arxiv_2207_05982.IsExposingFamily`,
  `Papers.arxiv_2207_05982.IsExposingFamily.minRateFunction_and_LDP_LP`.

## Source correspondence

- Section 4, Examples `\label{examples:linear}`(1) (lines 878–884 of `submissionJMAA.tex`):
  `dualContinuousSet`, `dualCumulant`, `fenchelConjugateDual`,
  `conjugateOn_dualContinuousSet_eq_fenchelConjugateDual`,
  `IsWeaklyMaxitiveRiskMeasure.convex_epigraph_dualCumulant`.
- Section 4, Examples `\label{examples:linear}`(2) (lines 885–896 of `submissionJMAA.tex`):
  `twoPointMaxRisk`, `example49_missing_essential_smoothness_counterexample`,
  `IsEssentiallySmooth`, `hasRichExposedPoints_of_isEssentiallySmooth`.
- Section 4, Examples `\label{examples:linear}`(3) (lines 899–922 of `submissionJMAA.tex`):
  `IsExposingFamily`, `IsExposingFamily.exposedLocus_range_eq_univ`,
  `IsExposingFamily.minRateFunction_and_LDP_LP`.

## Formalization Notes

In Section 4, Examples `\label{examples:linear}`(2) (lines 894 and 896 of `submissionJMAA.tex`,
`arXiv:2207.05982v2`), the text asserts that conditions `(a)`–`(c)` imply `\eqref{eq:condition}`
and can replace `\eqref{eq:condition}` in Theorem `\label{thm:main}`, omitting condition `(d)`
(essential smoothness, line 892). Witnessed by
`example49_missing_essential_smoothness_counterexample` and repaired in
`hasRichExposedPoints_of_isEssentiallySmooth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_05982

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Topological Vector Spaces and Dual Fenchel Conjugate (`Examples 4.9(1)`) -/

section TopologicalVectorSpace

/-- View a continuous linear functional `y : E →L[ℝ] ℝ` as an element of `C(E, ℝ)`. -/
def dualContinuousMap {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (y : E →L[ℝ] ℝ) : C(E, ℝ) :=
  ⟨y, y.continuous⟩

@[simp]
theorem dualContinuousMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (y : E →L[ℝ] ℝ) (x : E) :
    dualContinuousMap y x = y x := by rfl

/-- The continuous dual `E →L[ℝ] ℝ` embedded as a subset of `C(E, ℝ)`. -/
@[expose] def dualContinuousSet (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    Set C(E, ℝ) :=
  Set.range dualContinuousMap

/-- Definitional unfolding of `dualContinuousSet`. -/
theorem dualContinuousSet_def (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    dualContinuousSet E = Set.range dualContinuousMap := by rfl

@[simp]
theorem dualContinuousMap_mem_dualContinuousSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (y : E →L[ℝ] ℝ) :
    dualContinuousMap y ∈ dualContinuousSet E :=
  ⟨y, rfl⟩

/-- The dual cumulant functional $\Lambda(y) = \overline{\phi}(y)$ on `E →L[ℝ] ℝ`. -/
@[expose] noncomputable def dualCumulant {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (y : E →L[ℝ] ℝ) : EReal :=
  φ_up (BorelBotFun.ofContinuousMap (dualContinuousMap y))

/-- Definitional unfolding of `dualCumulant`. -/
theorem dualCumulant_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (y : E →L[ℝ] ℝ) :
    dualCumulant φ_up y = φ_up (BorelBotFun.ofContinuousMap (dualContinuousMap y)) := by rfl

/-- The Fenchel conjugate $\Lambda^*(x) = \sup_{y \in E^*} \{y(x) - \Lambda(y)\}$. -/
@[expose] noncomputable def fenchelConjugateDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (x : E) : EReal :=
  ⨆ y : E →L[ℝ] ℝ, ((y x : EReal) - dualCumulant φ_up y)

/-- Definitional unfolding of `fenchelConjugateDual`. -/
theorem fenchelConjugateDual_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (x : E) :
    fenchelConjugateDual φ_up x = ⨆ y : E →L[ℝ] ℝ, ((y x : EReal) - dualCumulant φ_up y) := by
  rfl

/-- **Examples 4.9(1)**: for $\mathcal{H} = E^*$, `conjugateOn φ_up (dualContinuousSet E)`
coincides with `fenchelConjugateDual φ_up`. -/
theorem conjugateOn_dualContinuousSet_eq_fenchelConjugateDual {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (x : E) :
    conjugateOn φ_up (dualContinuousSet E) x = fenchelConjugateDual φ_up x := by
  rw [conjugateOn_def, fenchelConjugateDual_def]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup_le fun y ↦ ?_)
  · obtain ⟨y, rfl⟩ := Set.mem_range.1 hf
    exact le_iSup (f := fun z : E →L[ℝ] ℝ ↦ ((z x : EReal) - dualCumulant φ_up z)) y
  · exact le_iSup₂ (f := fun (g : C(E, ℝ)) (_ : g ∈ dualContinuousSet E) ↦
      (g x : EReal) - φ_up (BorelBotFun.ofContinuousMap g)) (dualContinuousMap y) ⟨y, rfl⟩

/-- **Examples 4.9(1)**: when `φ_up` is a weakly maxitive monetary risk measure on a topological
vector space `E`, `dualCumulant φ_up` has a convex epigraph on `E →L[ℝ] ℝ`. -/
theorem IsWeaklyMaxitiveRiskMeasure.convex_epigraph_dualCumulant {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_up : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ_up) :
    Convex ℝ {p : (E →L[ℝ] ℝ) × ℝ | dualCumulant φ_up p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  have hconv := hφ.convex_epigraph_ofContinuousMap
  have hmem := hconv (x := (dualContinuousMap p.1, p.2)) hp
    (y := (dualContinuousMap q.1, q.2)) hq ha hb hab
  have hlin : a • dualContinuousMap p.1 + b • dualContinuousMap q.1 =
      dualContinuousMap (a • p.1 + b • q.1) := by
    ext x; simp
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hmem ⊢
  rw [dualCumulant_def, ← hlin]
  exact hmem

/-- **Examples 4.9(1)**: on any Hausdorff topological vector space `E`, every topological additive
group is regular (`IsTopologicalAddGroup.regularSpace`), so Theorem 4.5 applies directly with
$\mathcal{H} = E^*$. -/
theorem SatisfiesJointMaxitivity.tvs_minRateFunction_and_bounds {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal}
    (h : SatisfiesJointMaxitivity φ_low φ_up)
    (htight : IsTightConcentration (riskConcentration φ_up)) :
    (∀ x ∈ exposedLocus φ_low φ_up (dualContinuousSet E),
      (minRateFunction (riskConcentration φ_low) x : EReal) = fenchelConjugateDual φ_up x ∧
        (minRateFunction (riskConcentration φ_up) x : EReal) = fenchelConjugateDual φ_up x) ∧
    (∀ C : Set E, IsClosed C →
      riskConcentration φ_up C ≤ -(⨅ y ∈ C, fenchelConjugateDual φ_up y)) ∧
    (∀ O : Set E, IsOpen O →
      -(⨅ y ∈ O ∩ exposedLocus φ_low φ_up (dualContinuousSet E), fenchelConjugateDual φ_up y) ≤
        riskConcentration φ_low O) := by
  refine ⟨fun x hx ↦ ?_, fun C hC ↦ ?_, fun O hO ↦ ?_⟩
  · simpa only [conjugateOn_dualContinuousSet_eq_fenchelConjugateDual] using
      h.minRateFunction_eq_conjugateOn_of_mem_exposedLocus htight hx
  · simpa only [conjugateOn_dualContinuousSet_eq_fenchelConjugateDual] using
      h.riskConcentration_closed_le_neg_iInf_conjugateOn (dualContinuousSet E) htight hC
  · simpa only [conjugateOn_dualContinuousSet_eq_fenchelConjugateDual] using
      h.neg_iInf_exposedLocus_le_riskConcentration_open (dualContinuousSet E) htight hO

end TopologicalVectorSpace

/-! ### 2. Finite Dimension: Missing-`(d)` Erratum and Dembo–Zeitouni Essential Smoothness -/

section FiniteDimensionalErratum

/-- Two-point maximum risk measure $\phi(f) = \max(f(0), f(e_0))$ on `Fin 1 → ℝ`, serving as
the counterexample showing that conditions `(a)`–`(c)` in Examples 4.9(2) (`submissionJMAA.tex`
lines 894 and 896) do not imply `\eqref{eq:condition}` without condition `(d)` (essential
smoothness). -/
@[expose] def twoPointMaxRisk (f : BorelBotFun (Fin 1 → ℝ)) : EReal :=
  f 0 ⊔ f (Pi.single 0 1)

theorem isMaxitiveRiskMeasure_twoPointMaxRisk : IsMaxitiveRiskMeasure twoPointMaxRisk where
  map_zero := by simp [twoPointMaxRisk]
  mono _ _ h := sup_le_sup (h 0) (h _)
  map_addConst f c := by
    simp only [twoPointMaxRisk, BorelBotFun.addConst_apply]
    rcases le_total (f 0) (f (Pi.single 0 1)) with h | h
    · rw [sup_eq_right.2 h, sup_eq_right.2 (add_le_add_left h _)]
    · rw [sup_eq_left.2 h, sup_eq_left.2 (add_le_add_left h _)]
  map_sup_le f g := by
    simp only [twoPointMaxRisk, BorelBotFun.sup_apply]
    exact (sup_sup_sup_comm _ _ _ _).le

private theorem isWeaklyMaxitiveRiskMeasure_twoPointMaxRisk :
    IsWeaklyMaxitiveRiskMeasure twoPointMaxRisk where
  toIsBorelMonetaryRiskMeasure := isMaxitiveRiskMeasure_twoPointMaxRisk.toIsBorelMonetaryRiskMeasure
  map_usc_le_sup_lsc f _ N g _ hle := by
    refine sup_le ?_ ?_
    · refine (hle 0).trans ?_
      rw [BorelBotFun.finset_sup_apply]
      exact Finset.sup_le fun i _ ↦
        le_sup_left.trans (Finset.le_sup (f := fun j ↦ twoPointMaxRisk (g j)) (Finset.mem_univ i))
    · refine (hle (Pi.single 0 1)).trans ?_
      rw [BorelBotFun.finset_sup_apply]
      exact Finset.sup_le fun i _ ↦
        le_sup_right.trans (Finset.le_sup (f := fun j ↦ twoPointMaxRisk (g j)) (Finset.mem_univ i))

theorem isTightConcentration_riskConcentration_twoPointMaxRisk :
    IsTightConcentration (riskConcentration twoPointMaxRisk) := by
  rw [isTightConcentration_def]
  intro r
  let K : Set (Fin 1 → ℝ) := {0, Pi.single 0 1}
  refine ⟨K, (Set.toFinite K).isCompact, ?_⟩
  have hKc : riskConcentration twoPointMaxRisk Kᶜ = ⊥ := by
    rw [riskConcentration_of_measurableSet _ (Set.toFinite K).isClosed.isOpen_compl.measurableSet]
    simp [twoPointMaxRisk, K]
  rw [hKc]
  exact EReal.bot_lt_coe _

private lemma dualCumulant_twoPointMaxRisk (y : (Fin 1 → ℝ) →L[ℝ] ℝ) :
    dualCumulant twoPointMaxRisk y =
      ((max (0 : ℝ) (y (Pi.single 0 1)) : ℝ) : EReal) := by
  simp only [dualCumulant, twoPointMaxRisk, BorelBotFun.ofContinuousMap_apply,
    dualContinuousMap_apply, map_zero]
  rcases le_total (0 : ℝ) (y (Pi.single 0 1)) with hy | hy
  · rw [max_eq_right hy, sup_eq_right.2 (EReal.coe_le_coe_iff.2 hy)]
  · rw [max_eq_left hy, sup_eq_left.2 (EReal.coe_le_coe_iff.2 hy)]

private lemma conjugateOn_twoPointMaxRisk_eq_zero_of_mem_Icc
    {x : Fin 1 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    conjugateOn twoPointMaxRisk (dualContinuousSet (Fin 1 → ℝ)) x = 0 := by
  rw [conjugateOn_dualContinuousSet_eq_fenchelConjugateDual, fenchelConjugateDual_def]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · rw [dualCumulant_twoPointMaxRisk, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hx_eq : x = x 0 • Pi.single 0 1 := by
      ext i; fin_cases i; simp
    have hyx : y x = x 0 * y (Pi.single 0 1) := by
      conv_lhs => rw [hx_eq]
      rw [map_smul, smul_eq_mul]
    rw [hyx]
    rcases le_total (y (Pi.single 0 1)) 0 with hy | hy
    · have h0 : x 0 * y (Pi.single 0 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hy
      linarith [le_max_left (0 : ℝ) (y (Pi.single 0 1))]
    · have h1 : x 0 * y (Pi.single 0 1) ≤ 1 * y (Pi.single 0 1) :=
        mul_le_mul_of_nonneg_right hx1 hy
      linarith [le_max_right (0 : ℝ) (y (Pi.single 0 1))]
  · refine le_iSup_of_le (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) ?_
    simp [dualCumulant_twoPointMaxRisk]

/-- **Source Erratum Witness (`Examples 4.9(2)`, `submissionJMAA.tex` lines 894 & 896)**:
on `Fin 1 → ℝ`, `twoPointMaxRisk` satisfies `SatisfiesJointMaxitivity`, tightness, and all three
conditions `(a)`–`(c)` of Examples 4.9(2), yet `HasRichExposedPoints` fails on the open unit
interval $(0, 1)$. -/
theorem example49_missing_essential_smoothness_counterexample :
    SatisfiesJointMaxitivity twoPointMaxRisk twoPointMaxRisk ∧
    IsTightConcentration (riskConcentration twoPointMaxRisk) ∧
    (∀ y : (Fin 1 → ℝ) →L[ℝ] ℝ,
      twoPointMaxRisk (BorelBotFun.ofContinuousMap (dualContinuousMap y)) =
        twoPointMaxRisk (BorelBotFun.ofContinuousMap (dualContinuousMap y))) ∧
    ((0 : (Fin 1 → ℝ) →L[ℝ] ℝ) ∈
      interior {y | dualCumulant twoPointMaxRisk y < ⊤}) ∧
    LowerSemicontinuous (dualCumulant twoPointMaxRisk) ∧
    ¬ HasRichExposedPoints twoPointMaxRisk twoPointMaxRisk
      (dualContinuousSet (Fin 1 → ℝ)) := by
  refine ⟨isWeaklyMaxitiveRiskMeasure_twoPointMaxRisk.satisfiesJointMaxitivity,
    isTightConcentration_riskConcentration_twoPointMaxRisk, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · have huniv : {y : (Fin 1 → ℝ) →L[ℝ] ℝ | dualCumulant twoPointMaxRisk y < ⊤} = Set.univ := by
      ext y; simp [dualCumulant_twoPointMaxRisk, EReal.coe_lt_top]
    rw [huniv, interior_univ]
    trivial
  · have heq : dualCumulant twoPointMaxRisk =
        fun y : (Fin 1 → ℝ) →L[ℝ] ℝ ↦
          ((max (0 : ℝ) (y (Pi.single 0 1)) : ℝ) : EReal) :=
      funext dualCumulant_twoPointMaxRisk
    rw [heq]
    have hcont : Continuous fun y : (Fin 1 → ℝ) →L[ℝ] ℝ ↦
        max (0 : ℝ) (y (Pi.single 0 1)) :=
      continuous_const.max (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · intro hrich
    let O : Set (Fin 1 → ℝ) := {x | 0 < x 0 ∧ x 0 < 1}
    have hO_open : IsOpen O :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    let xhalf : Fin 1 → ℝ := Pi.single 0 ((1 : ℝ) / 2)
    have hxhalf_O : xhalf ∈ O := by
      simp only [O, xhalf, Set.mem_ofPred_eq, Pi.single_apply, ite_true]
      constructor <;> norm_num
    have hinf_O : (⨅ x ∈ O,
        conjugateOn twoPointMaxRisk (dualContinuousSet (Fin 1 → ℝ)) x) ≤ 0 :=
      (biInf_le (f := conjugateOn twoPointMaxRisk (dualContinuousSet _)) hxhalf_O).trans_eq
        (conjugateOn_twoPointMaxRisk_eq_zero_of_mem_Icc (by simp [xhalf]) (by norm_num [xhalf]))
    have hdisj : O ∩ exposedLocus twoPointMaxRisk twoPointMaxRisk
        (dualContinuousSet (Fin 1 → ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxO hxE
      obtain ⟨f, hf_exp, _, _⟩ := mem_exposedLocus_iff.1 hxE
      rw [isHExposingFun_def] at hf_exp
      obtain ⟨⟨y, rfl⟩, hstrict⟩ := hf_exp
      have h0_ne : (0 : Fin 1 → ℝ) ≠ x := by
        intro h0; rw [← h0] at hxO; simp [O] at hxO
      have he0_ne : (Pi.single 0 1 : Fin 1 → ℝ) ≠ x := by
        intro h1; rw [← h1] at hxO; simp [O] at hxO
      have h0_conj := conjugateOn_twoPointMaxRisk_eq_zero_of_mem_Icc (x := 0) (by simp) (by simp)
      have he0_conj :=
        conjugateOn_twoPointMaxRisk_eq_zero_of_mem_Icc (x := Pi.single 0 1) (by simp) (by simp)
      have hx_conj := conjugateOn_twoPointMaxRisk_eq_zero_of_mem_Icc hxO.1.le hxO.2.le
      have hlt0 := hstrict 0 h0_ne
      have hlte0 := hstrict (Pi.single 0 1) he0_ne
      rw [h0_conj, hx_conj, sub_zero, sub_zero, dualContinuousMap_apply,
        dualContinuousMap_apply, map_zero, EReal.coe_lt_coe_iff] at hlt0
      rw [he0_conj, hx_conj, sub_zero, sub_zero, dualContinuousMap_apply,
        dualContinuousMap_apply, EReal.coe_lt_coe_iff] at hlte0
      have hx_eq : x = x 0 • Pi.single 0 1 := by
        ext i; fin_cases i; simp
      have hyx : y x = x 0 * y (Pi.single 0 1) := by
        conv_lhs => rw [hx_eq]
        rw [map_smul, smul_eq_mul]
      rw [hyx] at hlt0 hlte0
      have hy_pos : 0 < y (Pi.single 0 1) := by nlinarith [hxO.1]
      nlinarith [hxO.2]
    have hrich_O := (hasRichExposedPoints_def _ _ _).1 hrich O hO_open
    rw [hdisj] at hrich_O
    simp only [Set.mem_empty_iff_false, iInf_false, iInf_top] at hrich_O
    rw [hrich_O] at hinf_O
    exact not_le_of_gt (EReal.zero_lt_top) hinf_O

end FiniteDimensionalErratum

/-! ### 3. Repaired Dembo–Zeitouni Essential Smoothness on `ℝ^d` (`Examples 4.9(2)`) -/

section EssentiallySmooth

/-- **Dembo–Zeitouni Definition 2.3.5 (`\label{examples:linear}`(2)(d))**: a proper convex
functional $\Lambda : (\mathbb{R}^d)^* \to \overline{\mathbb{R}}$ is *essentially smooth* if
$\mathrm{int}(D_\Lambda)$ is nonempty, $\Lambda$ is finite and differentiable throughout
$\mathrm{int}(D_\Lambda)$ with gradient map $\nabla \Lambda : (\mathbb{R}^d)^* \to \mathbb{R}^d$,
and $\|\nabla \Lambda(y_n)\| \to \infty$ along every sequence $y_n \in \mathrm{int}(D_\Lambda)$
converging to a point of $\partial \mathrm{int}(D_\Lambda)$. -/
def IsEssentiallySmooth {d : ℕ}
    (Λ : ((Fin d → ℝ) →L[ℝ] ℝ) → EReal) : Prop :=
  let U₀ := interior {y : (Fin d → ℝ) →L[ℝ] ℝ | Λ y < ⊤}
  U₀.Nonempty ∧
  ∃ grad : ((Fin d → ℝ) →L[ℝ] ℝ) → (Fin d → ℝ),
    (∀ y ∈ U₀, Λ y = ((Λ y).toReal : EReal) ∧
      HasFDerivAt (fun z ↦ (Λ z).toReal) (ContinuousLinearMap.apply ℝ ℝ (grad y)) y) ∧
    (∀ (y : ℕ → ((Fin d → ℝ) →L[ℝ] ℝ))
      (y₀ : (Fin d → ℝ) →L[ℝ] ℝ),
      (∀ n, y n ∈ U₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ frontier U₀ →
      Tendsto (fun n ↦ ‖grad (y n)‖) atTop atTop)

private lemma convex_segment_mem_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} (hD : Convex ℝ D) {y z : V} (hy : y ∈ interior D) (hz : z ∈ D)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • y + t • z ∈ interior D := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  refine mem_interior.2 ⟨Metric.ball ((1 - t) • y + t • z) ((1 - t) * r),
    fun u hu ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self (mul_pos h1t hr_pos)⟩
  let v : V := y + (1 - t)⁻¹ • (u - ((1 - t) • y + t • z))
  have hv_ball : v ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h1t.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hu
    calc (1 - t)⁻¹ * ‖u - ((1 - t) • y + t • z)‖
        < (1 - t)⁻¹ * ((1 - t) * r) := mul_lt_mul_of_pos_left hu (inv_pos.2 h1t)
      _ = r := inv_mul_cancel_left₀ h1t.ne' r
  have hu_eq : u = (1 - t) • v + t • z := by
    dsimp [v]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [hu_eq]
  exact hD (interior_subset (hr_ball hv_ball)) hz (sub_nonneg.2 ht1.le) ht0 (sub_add_cancel 1 t)

private lemma directional_deriv_le_sub_of_convex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : Set V} {f : V → ℝ}
    (hf_conv : ConvexOn ℝ (interior D) f) {y : V} (hy : y ∈ interior D)
    {df : V →L[ℝ] ℝ} (hdf : HasFDerivAt f df y) {z : V} (hz : z ∈ interior D) :
    df (z - y) ≤ f z - f y := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let c : ℝ := δ / (‖z - y‖ + 1)
  have hc_pos : 0 < c := div_pos hδ (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.1 (hdf.isLittleO.def hc_pos)
  let t : ℝ := min (1 / 2) (r₀ / (2 * (‖z - y‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num)
    (div_pos hr₀_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hy_close : y + t • (z - y) ∈ Metric.ball y r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have ht_le_div : t ≤ r₀ / (2 * (‖z - y‖ + 1)) := min_le_right _ _
    have hmul : t * (2 * (‖z - y‖ + 1)) ≤ r₀ :=
      (le_div_iff₀ (mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one))).1
        ht_le_div
    nlinarith [norm_nonneg (z - y)]
  have hbound := hr₀_ball hy_close
  dsimp only [Set.mem_ofPred_eq] at hbound
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_le] at hbound
  have hyt : y + t • (z - y) = (1 - t) • y + t • z := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hconv_ineq := hf_conv.2 hy hz
    (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
  rw [← hyt, smul_eq_mul, smul_eq_mul] at hconv_ineq
  have hnorm_smul : c * ‖t • (z - y)‖ ≤ t * δ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hc_mul : c * ‖z - y‖ ≤ δ := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)]
      nlinarith
    nlinarith
  have hstep : t * df (z - y) ≤ t * (f z - f y + δ) := by
    have hlin : df (t • (z - y)) = t * df (z - y) := by simp [smul_eq_mul]
    rw [hlin] at hbound
    nlinarith
  exact (mul_le_mul_iff_of_pos_left ht_pos).1 hstep

/-- First-order optimality step for `y ↦ Λ_real y - y x₀ + (η / 2) * ‖y‖ ^ 2` at an interior
minimizer `y_min ∈ U₀` with gradient `x_eta` on `Fin d → ℝ`. -/
private lemma first_order_min_ball_step {d : ℕ}
    {Λ_real : ((Fin d → ℝ) →L[ℝ] ℝ) → ℝ}
    {U₀ : Set ((Fin d → ℝ) →L[ℝ] ℝ)} (hU₀ : IsOpen U₀)
    {y_min : (Fin d → ℝ) →L[ℝ] ℝ} (hymin : y_min ∈ U₀)
    {x_eta x₀ : Fin d → ℝ}
    (hdiff : HasFDerivAt Λ_real (ContinuousLinearMap.apply ℝ ℝ x_eta) y_min)
    {η C₀ δ : ℝ} (hη_pos : 0 < η) (hδ_pos : 0 < δ)
    (hf_min : ∀ y ∈ U₀,
      Λ_real y_min - y_min x₀ + (η / 2) * ‖y_min‖ ^ 2 ≤
        Λ_real y - y x₀ + (η / 2) * ‖y‖ ^ 2)
    (h0_mem : (0 : (Fin d → ℝ) →L[ℝ] ℝ) ∈ U₀)
    (hlow_ymin : y_min x₀ - C₀ ≤ Λ_real y_min)
    (hC₀_nn : 0 ≤ Λ_real 0 + C₀)
    (hη_def : η = δ ^ 2 / (8 * (Λ_real 0 + C₀ + 1))) :
    ‖x_eta - x₀‖ < δ ∧ y_min x_eta - y_min x₀ + η * ‖y_min‖ ^ 2 = 0 := by
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.1 hU₀ y_min hymin
  have hproj_norm : ∀ j : Fin d,
      ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j‖ ≤ 1 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by
      simpa using norm_le_pi_norm x j)
  have hcoord_bound : ∀ i : Fin d, |x_eta i - x₀ i| ≤ η * ‖y_min‖ := by
    intro i
    rw [abs_le]
    have hdir_sign : ∀ sgn : ℝ, |sgn| = 1 →
        sgn * (x₀ i - x_eta i) ≤ η * ‖y_min‖ := by
      intro sgn hsgn
      let w : (Fin d → ℝ) →L[ℝ] ℝ := sgn • ContinuousLinearMap.proj i
      have hw_norm : ‖w‖ ≤ 1 := by
        dsimp [w]
        rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
        exact hproj_norm i
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let c : ℝ := ε / 2
      have hc_pos : 0 < c := half_pos hε
      obtain ⟨r₄, hr₄_pos, hr₄_ball⟩ := Metric.mem_nhds_iff.1 (hdiff.isLittleO.def hc_pos)
      let t : ℝ := min 1 (min (r₃ / 2) (min (r₄ / 2) (ε / (η + 1))))
      have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (half_pos hr₃_pos)
        (lt_min (half_pos hr₄_pos) (div_pos hε (add_pos_of_nonneg_of_pos hη_pos.le zero_lt_one))))
      have hyw_mem : y_min + t • w ∈ U₀ := by
        refine hr₃_sub ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left y_min (t • w), norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ r₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        nlinarith
      have hyw_r₄ : y_min + t • w ∈ Metric.ball y_min r₄ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left y_min (t • w), norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ r₄ / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        nlinarith
      have hbd := hr₄_ball hyw_r₄
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left, ContinuousLinearMap.apply_apply,
        smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le] at hbd
      have hmin_t := hf_min (y_min + t • w) hyw_mem
      have hnorm_tri : ‖y_min + t • w‖ ≤ ‖y_min‖ + t := by
        calc ‖y_min + t • w‖ ≤ ‖y_min‖ + ‖t • w‖ := norm_add_le _ _
          _ = ‖y_min‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ ‖y_min‖ + t := by nlinarith
      have hsq_le : ‖y_min + t • w‖ ^ 2 ≤ (‖y_min‖ + t) ^ 2 :=
        sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (add_nonneg (norm_nonneg _) ht_pos.le)])
      have hnorm_tw : c * ‖t • w‖ ≤ t * (ε / 2) := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have : c * ‖w‖ ≤ ε / 2 := by dsimp [c]; nlinarith
        nlinarith
      have ht_eps : (η / 2) * t ≤ ε / 2 := by
        have ht_le : t ≤ ε / (η + 1) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hmul : t * (η + 1) ≤ ε :=
          (le_div_iff₀ (add_pos_of_nonneg_of_pos hη_pos.le zero_lt_one)).1 ht_le
        nlinarith
      have hw_eval : w (x₀ - x_eta) = sgn * (x₀ i - x_eta i) := by
        dsimp [w]
        rw [smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.sub_apply]
      have hw_x₀ : (y_min + t • w) x₀ = y_min x₀ + t * w x₀ := by simp [smul_eq_mul]
      have hw_diff : w x₀ - w x_eta = w (x₀ - x_eta) := by rw [← map_sub]
      rw [hw_x₀] at hmin_t
      have hstep : t * (sgn * (x₀ i - x_eta i)) ≤ t * (η * ‖y_min‖ + ε) := by
        rw [← hw_eval, ← hw_diff]
        have h1 : t * (η / 2 * t) ≤ t * (ε / 2) := mul_le_mul_of_nonneg_left ht_eps ht_pos.le
        have h2 : η / 2 * ‖y_min + t • w‖ ^ 2 ≤
            η / 2 * ‖y_min‖ ^ 2 + t * (η * ‖y_min‖) + t * (η / 2 * t) := by
          have := mul_le_mul_of_nonneg_left hsq_le (half_pos hη_pos).le
          linarith [show η / 2 * (‖y_min‖ + t) ^ 2 =
            η / 2 * ‖y_min‖ ^ 2 + t * (η * ‖y_min‖) + t * (η / 2 * t) by ring]
        have h3 : t * (η * ‖y_min‖ + ε) =
            t * (η * ‖y_min‖) + t * (ε / 2) + t * (ε / 2) := by ring
        linarith [hbd.1]
      exact (mul_le_mul_iff_of_pos_left ht_pos).1 hstep
    have hpos := hdir_sign 1 (by norm_num)
    have hneg := hdir_sign (-1) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hdist_le : ‖x_eta - x₀‖ ≤ η * ‖y_min‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hη_pos.le (norm_nonneg _))]
    intro i
    rw [Real.norm_eq_abs]
    exact hcoord_bound i
  have hymin_norm_sq : (η / 2) * ‖y_min‖ ^ 2 ≤ Λ_real 0 + C₀ := by
    have hf0 := hf_min 0 h0_mem
    simp only [zero_apply, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hf0
    linarith
  have hdist_lt : ‖x_eta - x₀‖ < δ := by
    have hsq_lt : (η * ‖y_min‖) ^ 2 < δ ^ 2 := by
      have h1 : (η * ‖y_min‖) ^ 2 = 2 * η * ((η / 2) * ‖y_min‖ ^ 2) := by ring
      rw [h1]
      have h2 : 2 * η * ((η / 2) * ‖y_min‖ ^ 2) ≤ 2 * η * (Λ_real 0 + C₀) :=
        mul_le_mul_of_nonneg_left hymin_norm_sq (by linarith)
      have h3 : 2 * η * (Λ_real 0 + C₀) =
          δ ^ 2 * (Λ_real 0 + C₀) / (4 * (Λ_real 0 + C₀ + 1)) := by
        rw [hη_def]; field_simp; ring
      refine lt_of_le_of_lt h2 ?_
      rw [h3, div_lt_iff₀ (by linarith)]
      nlinarith [sq_pos_of_pos hδ_pos]
    have habs : |η * ‖y_min‖| < |δ| := sq_lt_sq.1 hsq_lt
    rw [abs_of_nonneg (mul_nonneg hη_pos.le (norm_nonneg _)), abs_of_pos hδ_pos] at habs
    exact lt_of_le_of_lt hdist_le habs
  have hray_opt : y_min x_eta - y_min x₀ + η * ‖y_min‖ ^ 2 = 0 := by
    let g_ray : ℝ → ℝ := fun t ↦
      Λ_real ((1 + t) • y_min) - (1 + t) * y_min x₀ + (η / 2) * (1 + t) ^ 2 * ‖y_min‖ ^ 2
    have hg_der : HasDerivAt g_ray (y_min x_eta - y_min x₀ + η * ‖y_min‖ ^ 2) 0 := by
      have hγ : HasDerivAt (fun t : ℝ ↦ (1 + t) • y_min) y_min 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const
          y_min
      have hgrad0 : HasFDerivAt Λ_real (ContinuousLinearMap.apply ℝ ℝ x_eta)
          ((1 + (0 : ℝ)) • y_min) := by
        simpa using hdiff
      have h1 : HasDerivAt (fun t : ℝ ↦ Λ_real ((1 + t) • y_min))
          ((ContinuousLinearMap.apply ℝ ℝ x_eta) y_min) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) hgrad0 hγ
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) * y_min x₀) (y_min x₀) 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).mul_const
          (y_min x₀)
      have h3 : HasDerivAt (fun t : ℝ ↦ (η / 2) * (1 + t) ^ 2 * ‖y_min‖ ^ 2)
          (η * ‖y_min‖ ^ 2) 0 := by
        have hlin := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
        have hp := hlin.mul hlin
        convert (hp.const_mul (η / 2)).mul_const (‖y_min‖ ^ 2) using 1
        · ext t; dsimp; ring
        · simp only [Pi.add_apply, id_eq]; norm_num
      convert (h1.sub h2).add h3 using 1
      simp [ContinuousLinearMap.apply_apply]
    have hg_loc : IsLocalMin g_ray 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
        (div_pos hr₃_pos (add_pos_of_nonneg_of_pos (norm_nonneg y_min) zero_lt_one))] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hmem : (1 + t) • y_min ∈ U₀ := by
        refine hr₃_sub ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (1 + t) • y_min - y_min = t • y_min := by rw [add_smul, one_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖y_min‖ ≤ |t| * (‖y_min‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          _ < r₃ := (lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg y_min) zero_lt_one)).1 ht
      have hmin := hf_min ((1 + t) • y_min) hmem
      dsimp [g_ray] at hmin ⊢
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hmin
      have hlin : ((1 + t) • y_min) x₀ = (1 + t) * y_min x₀ := by simp [smul_eq_mul]
      rw [hlin] at hmin
      simpa [one_add_mul, mul_assoc, mul_comm, mul_left_comm] using hmin
    exact hg_loc.hasDerivAt_eq_zero hg_der
  exact ⟨hdist_lt, hray_opt⟩

private lemma grad_mem_exposedLocus_of_isEssentiallySmooth {d : ℕ}
    {φ_low φ_up : BorelBotFun (Fin d → ℝ) → EReal}
    (h : SatisfiesJointMaxitivity φ_low φ_up)
    (ha : ∀ y : (Fin d → ℝ) →L[ℝ] ℝ,
      φ_low (BorelBotFun.ofContinuousMap (dualContinuousMap y)) =
        φ_up (BorelBotFun.ofContinuousMap (dualContinuousMap y)))
    {grad : ((Fin d → ℝ) →L[ℝ] ℝ) → (Fin d → ℝ)}
    (hD_conv : Convex ℝ {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤})
    (hΛ_convOn : ConvexOn ℝ
      (interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤})
      (fun y : (Fin d → ℝ) →L[ℝ] ℝ ↦ (dualCumulant φ_up y).toReal))
    (hgrad_diff : ∀ y ∈ interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤},
      dualCumulant φ_up y = ((dualCumulant φ_up y).toReal : EReal) ∧
        HasFDerivAt (fun z ↦ (dualCumulant φ_up z).toReal)
          (ContinuousLinearMap.apply ℝ ℝ (grad y)) y)
    {y : (Fin d → ℝ) →L[ℝ] ℝ}
    (hy : y ∈ interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤}) :
    grad y ∈ exposedLocus φ_low φ_up (dualContinuousSet (Fin d → ℝ)) ∧
      conjugateOn φ_up (dualContinuousSet (Fin d → ℝ)) (grad y) =
        ((y (grad y) - (dualCumulant φ_up y).toReal : ℝ) : EReal) := by
  let Eucl := Fin d → ℝ
  let Dual := Eucl →L[ℝ] ℝ
  let Λ := dualCumulant φ_up
  let U₀ := interior {y : Dual | Λ y < ⊤}
  let x : Eucl := grad y
  have hy_fin : Λ y = ((Λ y).toReal : EReal) := (hgrad_diff y hy).1
  have hy_der : HasFDerivAt (fun z ↦ (Λ z).toReal) (ContinuousLinearMap.apply ℝ ℝ x) y :=
    (hgrad_diff y hy).2
  have hne_bot : ∀ z : Dual, Λ z ≠ ⊥ := by
    intro z hz
    have hzD : z ∈ {w : Dual | dualCumulant φ_up w < ⊤} := by
      dsimp only [Λ] at hz; simp [hz]
    let mid : Dual := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z
    have hw : mid ∈ U₀ := by
      dsimp only [mid]
      convert convex_segment_mem_interior hD_conv hy hzD (t := 1 / 2) (by norm_num) (by norm_num)
        using 2
      norm_num
    have hm := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant
      (x := (y, (Λ y).toReal)) hy_fin.le
      (y := (z, (Λ mid).toReal - (Λ y).toReal - 2 * |(Λ mid).toReal| - 2))
      (by dsimp only [Λ] at hz; simp [hz]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hm
    change dualCumulant φ_up mid ≤
        ↑(1 / 2 * (Λ y).toReal +
          1 / 2 * ((Λ mid).toReal - (Λ y).toReal - 2 * |(Λ mid).toReal| - 2)) at hm
    rw [(hgrad_diff mid hw).1, EReal.coe_le_coe_iff] at hm
    dsimp only [Λ] at hm
    set m : ℝ := (dualCumulant φ_up mid).toReal
    have hm2 : m ≤ (1 / 2 : ℝ) * m - |m| - 1 := hm.trans_eq (by ring)
    have hm3 : (2 : ℝ) * m ≤ m - 2 * |m| - 2 :=
      (mul_le_mul_of_nonneg_left hm2 zero_le_two).trans_eq (by ring)
    linarith [neg_le_abs m, abs_nonneg m]
  have hconj_le : ∀ z : Dual,
      ((z x : EReal) - Λ z) ≤ ((y x - (Λ y).toReal : ℝ) : EReal) := by
    intro z
    cases hz : Λ z with
    | top => simp
    | bot => exact absurd hz (hne_bot z)
    | coe c =>
      have hzD : z ∈ {w : Dual | Λ w < ⊤} := by simp [hz]
      have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          t * (z x - y x) ≤ t * (c - (Λ y).toReal) := by
        intro t ht
        let wt : Dual := (1 - t) • y + t • z
        have hwt_mem : wt ∈ U₀ := convex_segment_mem_interior hD_conv hy hzD ht.1.le ht.2
        have hdir := directional_deriv_le_sub_of_convex hΛ_convOn hy hy_der hwt_mem
        have hwt_sub : wt - y = t • (z - y) := by
          dsimp [wt]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hwt_sub, ContinuousLinearMap.apply_apply, smul_apply,
          sub_apply, smul_eq_mul] at hdir
        have hzc : dualCumulant φ_up z ≤ ↑c := by
          dsimp only [Λ] at hz; rw [hz]
        have hconv_wt := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant
          (x := (y, (Λ y).toReal)) hy_fin.le (y := (z, c)) hzc
          (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hconv_wt
        rw [(hgrad_diff wt hwt_mem).1, EReal.coe_le_coe_iff] at hconv_wt
        linarith
      have h12 := hstep (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hconj_eq : conjugateOn φ_up (dualContinuousSet Eucl) x =
      ((y x - (Λ y).toReal : ℝ) : EReal) := by
    rw [conjugateOn_dualContinuousSet_eq_fenchelConjugateDual, fenchelConjugateDual_def]
    refine le_antisymm (iSup_le hconj_le) ?_
    refine le_iSup_of_le y ?_
    have hly : dualCumulant φ_up y = ↑(Λ y).toReal := hy_fin
    calc ((y x - (Λ y).toReal : ℝ) : EReal)
        = (y x : EReal) - ↑(Λ y).toReal := EReal.coe_sub _ _
      _ = (y x : EReal) - dualCumulant φ_up y :=
          congrArg (fun z : EReal ↦ ((y x : ℝ) : EReal) - z) hly.symm
      _ ≤ (y x : EReal) - dualCumulant φ_up y := le_rfl
  refine ⟨?_, hconj_eq⟩
  rw [mem_exposedLocus_iff]
  refine ⟨dualContinuousMap y, ?_, (ha y).symm, ?_⟩
  · rw [isHExposingFun_def]
    refine ⟨⟨y, rfl⟩, fun x' hx' ↦ ?_⟩
    rw [hconj_eq, dualContinuousMap_apply, dualContinuousMap_apply, ← EReal.coe_sub]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx'
    let w : Dual := (x' i₀ - x i₀) • ContinuousLinearMap.proj i₀
    have hw_pos : 0 < w (x' - x) := by
      simp only [w, smul_apply, smul_eq_mul]
      exact mul_self_pos.2 (sub_ne_zero.2 hi₀)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    have hc_pos : 0 < (w (x' - x)) / (2 * (‖w‖ + 1)) :=
      div_pos hw_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one))
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.1 (hy_der.isLittleO.def hc_pos)
    let t : ℝ := min 1 (min (r₀ / (2 * (‖w‖ + 1))) (r₁ / (2 * (‖w‖ + 1))))
    have hw1_pos : 0 < 2 * (‖w‖ + 1) :=
      mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
    have ht_pos : 0 < t := lt_min zero_lt_one
      (lt_min (div_pos hr₀_pos hw1_pos) (div_pos hr₁_pos hw1_pos))
    have hyw_mem : y + t • w ∈ U₀ := by
      refine hr₀_sub ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ r₀ / (2 * (‖w‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hmul := (le_div_iff₀ hw1_pos).1 ht_le
      have hle_half : t * (‖w‖ + 1) ≤ r₀ / 2 := by linarith
      calc t * ‖w‖ ≤ t * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ ≤ r₀ / 2 := hle_half
        _ < r₀ := half_lt_self hr₀_pos
    have hyw_r₁ : y + t • w ∈ Metric.ball y r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ r₁ / (2 * (‖w‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hmul := (le_div_iff₀ hw1_pos).1 ht_le
      have hle_half : t * (‖w‖ + 1) ≤ r₁ / 2 := by linarith
      calc t * ‖w‖ ≤ t * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ ≤ r₁ / 2 := hle_half
        _ < r₁ := half_lt_self hr₁_pos
    have hbd := hr₁_ball hyw_r₁
    dsimp only [Set.mem_ofPred_eq] at hbd
    rw [add_sub_cancel_left, ContinuousLinearMap.apply_apply, smul_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_le] at hbd
    have hnorm_smul : (w (x' - x)) / (2 * (‖w‖ + 1)) * ‖t • w‖ ≤ t * (w (x' - x) / 2) := by
      have hnorm_tw : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      rw [hnorm_tw]
      have h1 : (w (x' - x)) / (2 * (‖w‖ + 1)) * ‖w‖ ≤ w (x' - x) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hw1_pos two_pos]
        nlinarith
      nlinarith
    have hsub_le :=
      sub_le_conjugateOn φ_up (dualContinuousMap_mem_dualContinuousSet (y + t • w)) x'
    change ((y + t • w) x' : EReal) - dualCumulant φ_up (y + t • w) ≤ _ at hsub_le
    rw [(hgrad_diff (y + t • w) hyw_mem).1, ← EReal.coe_sub] at hsub_le
    have hsub_lt : ((y x' : ℝ) : EReal) -
        (((y + t • w) x' - (Λ (y + t • w)).toReal : ℝ) : EReal) <
        ((y x - (y x - (Λ y).toReal) : ℝ) : EReal) := by
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
      have hwx' : (y + t • w) x' = y x' + t * w x' := by simp [smul_eq_mul]
      have hwdiff : w x' - w x = w (x' - x) := by rw [← map_sub]
      rw [hwx']
      nlinarith
    exact lt_of_le_of_lt (EReal.sub_le_sub le_rfl hsub_le) hsub_lt
  · rw [inExpDomain_iff]
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    let t : ℝ := 1 + r₀ / (2 * (‖y‖ + 1))
    have ht1 : 1 < t := lt_add_of_pos_right 1
      (div_pos hr₀_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)))
    have ht0 : 0 ≤ t := zero_le_one.trans ht1.le
    refine ⟨t, ht1, ?_⟩
    have hpos_eq : (BorelBotFun.ofContinuousMap (dualContinuousMap y)).posSMul t ht0 =
        BorelBotFun.ofContinuousMap (dualContinuousMap (t • y)) := by
      ext z
      rw [BorelBotFun.posSMul_apply, BorelBotFun.ofContinuousMap_apply,
        BorelBotFun.ofContinuousMap_apply, dualContinuousMap_apply, dualContinuousMap_apply,
        smul_apply, smul_eq_mul, EReal.coe_mul]
    rw [hpos_eq]
    have hty_mem : t • y ∈ U₀ := by
      refine hr₀_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : t • y - y = (r₀ / (2 * (‖y‖ + 1))) • y := by
        dsimp [t]; rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg
        (div_nonneg hr₀_pos.le (mul_nonneg two_pos.le (by positivity)))]
      have hmul := (div_mul_eq_mul_div r₀ (2 * (‖y‖ + 1)) ‖y‖)
      have hle1 : r₀ * ‖y‖ ≤ r₀ * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hr₀_pos.le
      calc r₀ / (2 * (‖y‖ + 1)) * ‖y‖ = (r₀ * ‖y‖) / (2 * (‖y‖ + 1)) := hmul
        _ ≤ (r₀ * (‖y‖ + 1)) / (2 * (‖y‖ + 1)) :=
          div_le_div_of_nonneg_right hle1 (mul_nonneg two_pos.le (by positivity))
        _ = r₀ / 2 := by
          have hy1 : ‖y‖ + 1 ≠ 0 := by positivity
          field_simp
        _ < r₀ := half_lt_self hr₀_pos
    exact interior_subset hty_mem

private lemma minimizer_mem_interior_of_isEssentiallySmooth {d : ℕ}
    {φ_low φ_up : BorelBotFun (Fin d → ℝ) → EReal}
    (h : SatisfiesJointMaxitivity φ_low φ_up)
    {grad : ((Fin d → ℝ) →L[ℝ] ℝ) → (Fin d → ℝ)}
    (hD_conv : Convex ℝ {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤})
    (hΛ_convOn : ConvexOn ℝ
      (interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤})
      (fun y : (Fin d → ℝ) →L[ℝ] ℝ ↦ (dualCumulant φ_up y).toReal))
    (hb : (0 : (Fin d → ℝ) →L[ℝ] ℝ) ∈
      interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤})
    (hgrad_diff : ∀ y ∈ interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤},
      dualCumulant φ_up y = ((dualCumulant φ_up y).toReal : EReal) ∧
        HasFDerivAt (fun z ↦ (dualCumulant φ_up z).toReal)
          (ContinuousLinearMap.apply ℝ ℝ (grad y)) y)
    (hgrad_steep : ∀ (y : ℕ → (Fin d → ℝ) →L[ℝ] ℝ) (y₀ : (Fin d → ℝ) →L[ℝ] ℝ),
      (∀ n, y n ∈ interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤}) →
      Tendsto y atTop (𝓝 y₀) →
      y₀ ∈ frontier (interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤}) →
      Tendsto (fun n ↦ ‖grad (y n)‖) atTop atTop)
    {x₀ : Fin d → ℝ} {C₀ η : ℝ}
    (hΛ_lower : ∀ y : (Fin d → ℝ) →L[ℝ] ℝ, ((y x₀ - C₀ : ℝ) : EReal) ≤ dualCumulant φ_up y)
    (h0_fin : dualCumulant φ_up 0 = ((dualCumulant φ_up 0).toReal : EReal))
    (hη_pos : 0 < η)
    {y_min : (Fin d → ℝ) →L[ℝ] ℝ}
    (hymin_D : y_min ∈ {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤})
    (hΛ_ymin_fin : dualCumulant φ_up y_min = ((dualCumulant φ_up y_min).toReal : EReal))
    (hF_global : ∀ y : (Fin d → ℝ) →L[ℝ] ℝ,
      dualCumulant φ_up y_min - ((y_min x₀ : ℝ) : EReal) + (((η / 2) * ‖y_min‖ ^ 2 : ℝ) : EReal) ≤
        dualCumulant φ_up y - ((y x₀ : ℝ) : EReal) + (((η / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) :
    y_min ∈ interior {y : (Fin d → ℝ) →L[ℝ] ℝ | dualCumulant φ_up y < ⊤} := by
  let Dual := (Fin d → ℝ) →L[ℝ] ℝ
  let U₀ := interior {y : Dual | dualCumulant φ_up y < ⊤}
  by_contra hnot_U₀
  let tseq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  let yk : ℕ → Dual := fun k ↦ tseq k • y_min
  have hyk_U₀ : ∀ k : ℕ, yk k ∈ U₀ := by
    intro k
    have ht0 : 0 ≤ tseq k := by
      dsimp [tseq]; have : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    have ht1 : tseq k < 1 := by
      dsimp [tseq]; have : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.2 (by positivity)
      linarith
    simpa [yk] using convex_segment_mem_interior hD_conv hb hymin_D ht0 ht1
  have hyk_lim : Tendsto yk atTop (𝓝 y_min) := by
    have ht_lim : Tendsto tseq atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun k ↦ ?_
        push_cast; ring
      simpa [tseq] using tendsto_const_nhds.sub h0
    simpa [yk] using ht_lim.smul_const y_min
  have hymin_front : y_min ∈ frontier U₀ :=
    ⟨mem_closure_of_tendsto hyk_lim (Eventually.of_forall hyk_U₀),
      by rwa [isOpen_interior.interior_eq]⟩
  have hsteep := hgrad_steep yk y_min hyk_U₀ hyk_lim hymin_front
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.1 isOpen_interior (0 : Dual) hb
  let r₂ : ℝ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  have hB2_sub : Metric.closedBall (0 : Dual) r₂ ⊆ U₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_ball
  have hΛ_cont : ContinuousOn (fun z : Dual ↦ (dualCumulant φ_up z).toReal) U₀ :=
    hΛ_convOn.continuousOn isOpen_interior
  obtain ⟨M_ball, hM_ball⟩ := (isCompact_closedBall (0 : Dual) r₂).exists_bound_of_continuousOn
    (hΛ_cont.mono hB2_sub)
  let C_ray : ℝ := |(dualCumulant φ_up y_min).toReal| + |(dualCumulant φ_up 0).toReal| +
    2 * (‖y_min‖ * ‖x₀‖) + (η / 2) * ‖y_min‖ ^ 2
  let B_const : ℝ := M_ball + C₀ + ‖y_min‖ * ‖x₀‖ + C_ray
  have hC_nn : 0 ≤ C_ray := by
    have := abs_nonneg (dualCumulant φ_up y_min).toReal
    have := abs_nonneg (dualCumulant φ_up 0).toReal
    have := mul_nonneg (norm_nonneg y_min) (norm_nonneg x₀)
    have := mul_nonneg (half_pos hη_pos).le (sq_nonneg ‖y_min‖)
    dsimp [C_ray]; linarith
  have hB_nn : 0 ≤ B_const := by
    have hM0 : |(dualCumulant φ_up (0 : Dual)).toReal| ≤ M_ball :=
      hM_ball 0 (Metric.mem_closedBall_self hr₂_pos.le)
    have h0_le_abs : (dualCumulant φ_up (0 : Dual)).toReal ≤
        |(dualCumulant φ_up (0 : Dual)).toReal| := le_abs_self _
    have h0_low := hΛ_lower 0
    rw [zero_apply, h0_fin, EReal.coe_le_coe_iff] at h0_low
    have := mul_nonneg (norm_nonneg y_min) (norm_nonneg x₀)
    dsimp [B_const]; linarith
  have hbound_norm : ∀ k : ℕ, ‖grad (yk k)‖ ≤ B_const / r₂ := by
    intro k
    have htk_pos : 0 < tseq k := by
      dsimp [tseq]; have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have htk_lt1 : tseq k < 1 := by
      dsimp [tseq]; have : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.2 (by positivity)
      linarith
    have hray_dir : (yk k) (grad (yk k)) ≤ C_ray := by
      let s : ℝ := (1 + tseq k) / 2
      have hs_gt : tseq k < s := by dsimp [s]; linarith
      have hs_lt1 : s < 1 := by dsimp [s]; linarith
      have hs_mem : s • y_min ∈ U₀ := by
        simpa using
          convex_segment_mem_interior hD_conv hb hymin_D (by dsimp [s]; linarith) hs_lt1
      have hdirs := directional_deriv_le_sub_of_convex hΛ_convOn (hyk_U₀ k)
        (hgrad_diff (yk k) (hyk_U₀ k)).2 hs_mem
      have hsub_s : s • y_min - yk k = ((s - tseq k) / tseq k) • yk k := by
        dsimp [yk]; rw [← sub_smul, smul_smul, div_mul_cancel₀ _ htk_pos.ne']
      rw [hsub_s, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at hdirs
      have hconv_s := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant
        (x := (0, (dualCumulant φ_up 0).toReal)) h0_fin.le
        (y := (y_min, (dualCumulant φ_up y_min).toReal)) hΛ_ymin_fin.le
        (sub_nonneg.2 hs_lt1.le) (by linarith) (sub_add_cancel 1 s)
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, smul_eq_mul,
        Set.mem_ofPred_eq] at hconv_s
      rw [(hgrad_diff (s • y_min) hs_mem).1, EReal.coe_le_coe_iff] at hconv_s
      have hF_le := hF_global (yk k)
      rw [hΛ_ymin_fin, (hgrad_diff (yk k) (hyk_U₀ k)).1, ← EReal.coe_sub,
        ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hF_le
      have hyx₀ : y_min x₀ ≤ ‖y_min‖ * ‖x₀‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using y_min.le_opNorm x₀)
      have hyk_x₀ : (yk k) x₀ = tseq k * y_min x₀ := rfl
      have hyk_norm_sq : ‖yk k‖ ^ 2 ≤ ‖y_min‖ ^ 2 := by
        have h1 : ‖yk k‖ = tseq k * ‖y_min‖ := by
          simp [yk, norm_smul, Real.norm_of_nonneg htk_pos.le]
        have hsq1 : tseq k ^ 2 ≤ 1 :=
          (sq_le_one_iff_abs_le_one (tseq k)).2 ((abs_of_pos htk_pos).le.trans htk_lt1.le)
        rw [h1, mul_pow]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg ‖y_min‖)
      have h1s_eq : 1 - s = s - tseq k := by dsimp [s]; ring
      have h1t_eq : 1 - tseq k = 2 * (s - tseq k) := by dsimp [s]; ring
      have hst_pos : 0 < s - tseq k := sub_pos.2 hs_gt
      have hdiff_s : (dualCumulant φ_up (s • y_min)).toReal - (dualCumulant φ_up (yk k)).toReal ≤
          (s - tseq k) * C_ray := by
        dsimp [C_ray]
        rw [h1s_eq] at hconv_s
        rw [hyk_x₀] at hF_le
        have hm0 : (s - tseq k) * (dualCumulant φ_up 0).toReal ≤
            (s - tseq k) * |(dualCumulant φ_up 0).toReal| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hst_pos.le
        have hmy : (s - tseq k) * (-(dualCumulant φ_up y_min).toReal) ≤
            (s - tseq k) * |(dualCumulant φ_up y_min).toReal| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hst_pos.le
        have hxy_mul : 2 * (s - tseq k) * y_min x₀ ≤ 2 * (s - tseq k) * (‖y_min‖ * ‖x₀‖) :=
          mul_le_mul_of_nonneg_left hyx₀ (by linarith)
        have hq_nn : 0 ≤ (s - tseq k) * (η / 2 * ‖y_min‖ ^ 2) :=
          mul_nonneg hst_pos.le (mul_nonneg (half_pos hη_pos).le (sq_nonneg _))
        have hq_le1 : (s - tseq k) * (η / 2 * ‖y_min‖ ^ 2) ≤ η / 2 * ‖y_min‖ ^ 2 :=
          mul_le_of_le_one_left (mul_nonneg (half_pos hη_pos).le (sq_nonneg _)) (by linarith)
        have hq_yk : η * ‖yk k‖ ^ 2 * (1 / 2) ≤ η * ‖y_min‖ ^ 2 * (1 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyk_norm_sq hη_pos.le) (by norm_num)
        dsimp [s] at hconv_s hm0 hmy hxy_mul hq_nn hq_le1 ⊢
        ring_nf at hconv_s hF_le hq_yk hm0 hmy hxy_mul hq_nn hq_le1 ⊢
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ htk_pos] at hdirs
      have hmain_ray : (yk k) (grad (yk k)) ≤ tseq k * C_ray := by
        have hmul_tk := mul_le_mul_of_nonneg_right hdiff_s htk_pos.le
        have := hdirs.trans hmul_tk
        nlinarith
      nlinarith
    rw [pi_norm_le_iff_of_nonneg (div_nonneg hB_nn hr₂_pos.le)]
    intro i
    let sgn : ℝ := if 0 ≤ grad (yk k) i then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : sgn * grad (yk k) i = ‖grad (yk k) i‖ := by
      rw [Real.norm_eq_abs]
      dsimp [sgn]; split_ifs with hpos
      · rw [one_mul, abs_of_nonneg hpos]
      · rw [abs_of_neg (not_le.1 hpos)]; ring
    have hproj_norm : ∀ j : Fin d,
        ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j‖ ≤ 1 := fun j ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by
        simpa using norm_le_pi_norm x j)
    let z : Dual := (r₂ * sgn) • ContinuousLinearMap.proj i
    have hz_mem : z ∈ Metric.closedBall (0 : Dual) r₂ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hr₂_pos, hsgn_abs, mul_one]
      exact mul_le_of_le_one_right hr₂_pos.le (hproj_norm i)
    have hdirz := directional_deriv_le_sub_of_convex hΛ_convOn (hyk_U₀ k)
      (hgrad_diff (yk k) (hyk_U₀ k)).2 (hB2_sub hz_mem)
    rw [ContinuousLinearMap.apply_apply, sub_apply] at hdirz
    have hz_eval : z (grad (yk k)) = r₂ * ‖grad (yk k) i‖ := by
      simp only [z, smul_apply, smul_eq_mul]
      rw [ContinuousLinearMap.proj_apply, mul_assoc, hsgn_mul]
    have hΛz_le : (dualCumulant φ_up z).toReal ≤ M_ball :=
      (le_abs_self _).trans (hM_ball z hz_mem)
    have hΛyk_ge : -((dualCumulant φ_up (yk k)).toReal) ≤ C₀ + ‖y_min‖ * ‖x₀‖ := by
      have hlow := hΛ_lower (yk k)
      rw [(hgrad_diff (yk k) (hyk_U₀ k)).1, EReal.coe_le_coe_iff] at hlow
      have hyk_norm : ‖yk k‖ ≤ ‖y_min‖ := by
        dsimp [yk]
        rw [norm_smul, Real.norm_of_nonneg htk_pos.le]
        nlinarith [norm_nonneg y_min]
      have hyk_x₀ : -((yk k) x₀) ≤ ‖yk k‖ * ‖x₀‖ :=
        (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using (yk k).le_opNorm x₀)
      nlinarith [norm_nonneg y_min, norm_nonneg x₀]
    rw [le_div_iff₀ hr₂_pos, mul_comm]
    linarith
  exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := B_const / r₂))
    (tendsto_atTop_mono hbound_norm hsteep)

/-- **Repaired Examples 4.9(2) (`Dembo–Zeitouni Theorem 2.3.6(c)`)**: on `Fin d → ℝ`, under
`SatisfiesJointMaxitivity φ_low φ_up` and conditions `(a)`–`(d)` (`ha`, `hb`, `hc`, and
`IsEssentiallySmooth (dualCumulant φ_up)`), the dual family `dualContinuousSet (Fin d → ℝ)`
satisfies `HasRichExposedPoints`. -/
theorem hasRichExposedPoints_of_isEssentiallySmooth {d : ℕ}
    {φ_low φ_up : BorelBotFun (Fin d → ℝ) → EReal}
    (h : SatisfiesJointMaxitivity φ_low φ_up)
    (ha : ∀ y : (Fin d → ℝ) →L[ℝ] ℝ,
      φ_low (BorelBotFun.ofContinuousMap (dualContinuousMap y)) =
        φ_up (BorelBotFun.ofContinuousMap (dualContinuousMap y)))
    (hb : (0 : (Fin d → ℝ) →L[ℝ] ℝ) ∈ interior {y | dualCumulant φ_up y < ⊤})
    (hc : LowerSemicontinuous (dualCumulant φ_up))
    (hd : IsEssentiallySmooth (dualCumulant φ_up)) :
    HasRichExposedPoints φ_low φ_up (dualContinuousSet (Fin d → ℝ)) := by
  let Eucl := Fin d → ℝ
  let Dual := Eucl →L[ℝ] ℝ
  let Λ : Dual → EReal := dualCumulant φ_up
  let D : Set Dual := {y | Λ y < ⊤}
  let U₀ : Set Dual := interior D
  have hD_conv : Convex ℝ D := by
    intro y₁ hy₁ y₂ hy₂ a b ha0 hb0 hab
    cases h1 : Λ y₁ with
    | top => simp [D, h1] at hy₁
    | bot =>
      have hep1 : (y₁, (0 : ℝ)) ∈ {p : Dual × ℝ | Λ p.1 ≤ (p.2 : EReal)} := by simp [h1]
      cases h2 : Λ y₂ with
      | top => simp [D, h2] at hy₂
      | bot =>
        have hep2 : (y₂, (0 : ℝ)) ∈ {p : Dual × ℝ | Λ p.1 ≤ (p.2 : EReal)} := by simp [h2]
        have hm := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant hep1 hep2
          ha0 hb0 hab
        exact lt_of_le_of_lt hm (EReal.coe_lt_top _)
      | coe r₂ =>
        have hep2 : (y₂, r₂) ∈ {p : Dual × ℝ | Λ p.1 ≤ (p.2 : EReal)} := by simp [h2]
        have hm := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant hep1 hep2
          ha0 hb0 hab
        exact lt_of_le_of_lt hm (EReal.coe_lt_top _)
    | coe r₁ =>
      have hep1 : (y₁, r₁) ∈ {p : Dual × ℝ | Λ p.1 ≤ (p.2 : EReal)} := by simp [h1]
      cases h2 : Λ y₂ with
      | top => simp [D, h2] at hy₂
      | bot =>
        have hep2 : (y₂, (0 : ℝ)) ∈ {p : Dual × ℝ | Λ p.1 ≤ (p.2 : EReal)} := by simp [h2]
        have hm := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant hep1 hep2
          ha0 hb0 hab
        exact lt_of_le_of_lt hm (EReal.coe_lt_top _)
      | coe r₂ =>
        have hep2 : (y₂, r₂) ∈ {p : Dual × ℝ | Λ p.1 ≤ (p.2 : EReal)} := by simp [h2]
        have hm := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant hep1 hep2
          ha0 hb0 hab
        exact lt_of_le_of_lt hm (EReal.coe_lt_top _)
  obtain ⟨_, grad, hgrad_diff, hgrad_steep⟩ := hd
  have hΛ_convOn : ConvexOn ℝ U₀ (fun y : Dual ↦ (Λ y).toReal) := by
    refine ⟨hD_conv.interior, fun y₁ hy₁ y₂ hy₂ a b ha0 hb0 hab ↦ ?_⟩
    have hy1_eq := (hgrad_diff y₁ hy₁).1
    have hy2_eq := (hgrad_diff y₂ hy₂).1
    have hy12_eq := (hgrad_diff (a • y₁ + b • y₂) (hD_conv.interior hy₁ hy₂ ha0 hb0 hab)).1
    have hm := h.isWeaklyMaxitiveRiskMeasure_up.convex_epigraph_dualCumulant
      (x := (y₁, (Λ y₁).toReal)) hy1_eq.le
      (y := (y₂, (Λ y₂).toReal)) hy2_eq.le ha0 hb0 hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hm
    rw [hy12_eq, EReal.coe_le_coe_iff] at hm
    exact hm
  -- Step 1: Every `y ∈ U₀` exposes `x = grad y` and places `grad y ∈ exposedLocus`
  have hgrad_exposed : ∀ y ∈ U₀, grad y ∈ exposedLocus φ_low φ_up (dualContinuousSet Eucl) ∧
      conjugateOn φ_up (dualContinuousSet Eucl) (grad y) =
        ((y (grad y) - (Λ y).toReal : ℝ) : EReal) :=
    fun _ hy ↦ grad_mem_exposedLocus_of_isEssentiallySmooth h ha hD_conv hΛ_convOn hgrad_diff hy
  -- Step 2: Density of `grad '' U₀` in `{x | conjugateOn φ_up H x < ⊤}`
  rw [hasRichExposedPoints_def]
  intro O hO
  refine le_antisymm (iInf₂_mono' fun x hx ↦ ⟨x, hx.1, le_rfl⟩) ?_
  refine le_iInf₂ fun x₀ hx₀O ↦ ?_
  cases hC₀ : conjugateOn φ_up (dualContinuousSet Eucl) x₀ with
  | top => exact le_top
  | bot =>
    have h0_fin : Λ 0 = ((Λ 0).toReal : EReal) := (hgrad_diff 0 hb).1
    dsimp [Λ] at h0_fin
    have h0_le := sub_le_conjugateOn φ_up (dualContinuousMap_mem_dualContinuousSet (0 : Dual)) x₀
    rw [hC₀, dualContinuousMap_apply, zero_apply, ← dualCumulant_def φ_up, h0_fin,
      ← EReal.coe_sub] at h0_le
    exact absurd h0_le (not_le_of_gt (EReal.bot_lt_coe _))
  | coe C₀ =>
    have h0_fin : Λ 0 = ((Λ 0).toReal : EReal) := (hgrad_diff 0 hb).1
    have hΛ_lower : ∀ y : Dual, ((y x₀ - C₀ : ℝ) : EReal) ≤ Λ y := by
      intro y
      have hle := sub_le_conjugateOn φ_up (dualContinuousMap_mem_dualContinuousSet y) x₀
      rw [hC₀, dualContinuousMap_apply, ← dualCumulant_def φ_up] at hle
      dsimp [Λ] at hle ⊢
      cases hyΛ : dualCumulant φ_up y with
      | top => exact le_top
      | bot =>
        rw [hyΛ] at hle
        simp [EReal.coe_ne_top] at hle
      | coe r =>
        rw [hyΛ, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    have hC₀_nonneg : 0 ≤ (Λ 0).toReal + C₀ := by
      have h0 := hΛ_lower 0
      rw [zero_apply, h0_fin, EReal.coe_le_coe_iff] at h0
      linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hO x₀ hx₀O
    let η : ℝ := (δ ^ 2) / (8 * ((Λ 0).toReal + C₀ + 1))
    have hη_pos : 0 < η := div_pos (sq_pos_of_pos hδ_pos) (by linarith)
    let F : Dual → EReal := fun y ↦
      Λ y - ((y x₀ : ℝ) : EReal) + (((η / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
    have hF_lsc : LowerSemicontinuous F := by
      have hcont : Continuous fun y : Dual ↦ -y x₀ + (η / 2) * ‖y‖ ^ 2 :=
        (ContinuousLinearMap.apply ℝ ℝ x₀).continuous.neg.add
          (continuous_const.mul (continuous_norm.pow 2))
      have heq : F = fun y : Dual ↦ Λ y + ((-y x₀ + (η / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
        ext y; simp [F, sub_eq_add_neg, EReal.coe_add, add_assoc]
      rw [heq]
      exact hc.add' (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous fun _ ↦
        EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    have hF_lower : ∀ y : Dual, (((η / 2) * ‖y‖ ^ 2 - C₀ : ℝ) : EReal) ≤ F y := by
      intro y
      have h1 := add_le_add_left
        (EReal.sub_le_sub (hΛ_lower y) (le_refl ((y x₀ : ℝ) : EReal)))
        (((η / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
      refine le_trans ?_ h1
      rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      ring_nf; exact le_rfl
    have hF0 : F 0 = ((Λ 0).toReal : EReal) := by
      dsimp [F]
      rw [h0_fin, zero_apply, EReal.coe_zero, sub_zero, norm_zero]
      simp
    let R : ℝ := Real.sqrt (2 * ((Λ 0).toReal + C₀ + 1) / η)
    have hR_pos : 0 < R := Real.sqrt_pos.2 (div_pos (by linarith) hη_pos)
    have hF_outside : ∀ y : Dual, R < ‖y‖ → F 0 < F y := by
      intro y hyR
      rw [hF0]
      refine lt_of_lt_of_le ?_ (hF_lower y)
      rw [EReal.coe_lt_coe_iff]
      have hsq : 2 * ((Λ 0).toReal + C₀ + 1) / η < ‖y‖ ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg (by linarith) hη_pos.le)]
        exact sq_lt_sq.2 (by rwa [abs_of_pos hR_pos, abs_of_pos (lt_trans hR_pos hyR)])
      have hmul : 2 * ((Λ 0).toReal + C₀ + 1) < η * ‖y‖ ^ 2 := by
        have := (div_lt_iff₀ hη_pos).1 hsq; linarith
      linarith
    let B : Set Dual := Metric.closedBall 0 R
    have hB_comp : IsCompact B := isCompact_closedBall 0 R
    have h0_mem_B : (0 : Dual) ∈ B := Metric.mem_closedBall_self hR_pos.le
    let m : EReal := ⨅ y ∈ B, F y
    have hm_le_F0 : m ≤ F 0 := biInf_le (f := F) h0_mem_B
    have hm_ge : (((-C₀ : ℝ) : EReal)) ≤ m := by
      refine le_iInf₂ fun y _ ↦ (le_trans ?_ (hF_lower y))
      rw [EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg ‖y‖]
    have hm_fin : ∃ m₀ : ℝ, m = (m₀ : EReal) := by
      cases hm : m with
      | top => rw [hm, hF0] at hm_le_F0; exact absurd hm_le_F0 (not_le_of_gt (EReal.coe_lt_top _))
      | bot => rw [hm] at hm_ge; exact absurd hm_ge (not_le_of_gt (EReal.bot_lt_coe _))
      | coe m₀ => exact ⟨m₀, rfl⟩
    obtain ⟨m₀, hm₀⟩ := hm_fin
    have hex_seq : ∀ n : ℕ, ∃ y ∈ B, F y < ((m₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have hlt : m < ((m₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        rw [hm₀, EReal.coe_lt_coe_iff]
        have : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.2 (by positivity)
        linarith
      dsimp [m] at hlt
      obtain ⟨y, hFy⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hyB, hFy'⟩ := iInf_lt_iff.1 hFy
      exact ⟨y, hyB, hFy'⟩
    choose yseq hyseqB hFyseq using hex_seq
    obtain ⟨y_min, hy_minB, φ, hφ_mono, hφ_lim⟩ := hB_comp.tendsto_subseq hyseqB
    have hF_ymin_le : F y_min ≤ m := by
      rw [hm₀]
      refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hr
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - m₀))
      have hEv : ∀ᶠ k : ℕ in atTop, F (yseq (φ k)) ≤ (r : EReal) := by
        filter_upwards [eventually_ge_atTop N] with k hk
        refine (hFyseq (φ k)).le.trans (EReal.coe_le_coe_iff.2 ?_)
        have hk_ge : (N : ℝ) ≤ (φ k : ℝ) + 1 := by
          have : N ≤ φ k := hk.trans (hφ_mono.id_le k)
          exact_mod_cast (Nat.le_succ_of_le this)
        have hdiv_le : 1 / ((φ k : ℝ) + 1) < r - m₀ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ (sub_pos.2 hr)).1 hN
          nlinarith [sub_pos.2 hr]
        linarith
      exact ((hF_lsc.le_liminf (x := y_min)).trans (liminf_le_liminf_of_le hφ_lim)).trans
        (liminf_le_of_frequently_le' hEv.frequently)
    have hF_global : ∀ y : Dual, F y_min ≤ F y := by
      intro y
      by_cases hyB : y ∈ B
      · exact hF_ymin_le.trans (biInf_le (f := F) hyB)
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hyB
        exact (hF_ymin_le.trans hm_le_F0).trans (hF_outside y hyB).le
    have hF_ymin_le_0 : F y_min ≤ ((Λ 0).toReal : EReal) :=
      hF_ymin_le.trans (hm_le_F0.trans_eq hF0)
    have hymin_D : y_min ∈ D := by
      cases hyΛ : Λ y_min with
      | top =>
        have : F y_min = ⊤ := by
          dsimp [F]
          rw [hyΛ, EReal.top_sub (EReal.coe_ne_top _)]
          exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
        rw [this] at hF_ymin_le_0
        exact absurd hF_ymin_le_0 (not_le_of_gt (EReal.coe_lt_top _))
      | coe _ => simp [D, hyΛ]
      | bot => simp [D, hyΛ]
    have hΛ_ymin_fin : Λ y_min = ((Λ y_min).toReal : EReal) := by
      cases hyΛ : Λ y_min with
      | top => simp [D, hyΛ] at hymin_D
      | bot =>
        have h1 := hΛ_lower y_min
        rw [hyΛ] at h1
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
      | coe _ => simp
    -- Step 3: Show `y_min ∈ U₀` using steepness (`hgrad_steep`)
    have hymin_U₀ : y_min ∈ U₀ :=
      minimizer_mem_interior_of_isEssentiallySmooth h hD_conv hΛ_convOn hb hgrad_diff hgrad_steep
        (x₀ := x₀) (C₀ := C₀) (η := η) hΛ_lower h0_fin hη_pos hymin_D hΛ_ymin_fin hF_global
    -- Step 4: First-order optimality of `F` at `y_min ∈ U₀` places `grad y_min ∈ O ∩ exposedLocus`
    have hf_min : ∀ y ∈ U₀,
        (Λ y_min).toReal - y_min x₀ + (η / 2) * ‖y_min‖ ^ 2 ≤
          (Λ y).toReal - y x₀ + (η / 2) * ‖y‖ ^ 2 := by
      intro y hyU
      have hF_le := hF_global y
      dsimp [F] at hF_le
      have hymin_eq : Λ y_min = ((Λ y_min).toReal : EReal) := hΛ_ymin_fin
      dsimp [Λ] at hF_le hymin_eq ⊢
      rw [hymin_eq, (hgrad_diff y hyU).1, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hF_le
      exact hF_le
    have hlow_ymin_real : y_min x₀ - C₀ ≤ (Λ y_min).toReal := by
      have hlow := hΛ_lower y_min
      rw [hΛ_ymin_fin, EReal.coe_le_coe_iff] at hlow
      exact hlow
    obtain ⟨hdist_lt, hray_opt⟩ := first_order_min_ball_step isOpen_interior hymin_U₀
      (hgrad_diff y_min hymin_U₀).2 hη_pos hδ_pos hf_min hb hlow_ymin_real hC₀_nonneg rfl
    have hx_eta_O : grad y_min ∈ O := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      exact hdist_lt
    have hconj_le_C₀ :
        conjugateOn φ_up (dualContinuousSet Eucl) (grad y_min) ≤ (C₀ : EReal) := by
      rw [(hgrad_exposed y_min hymin_U₀).2, EReal.coe_le_coe_iff]
      have hsq_nn : 0 ≤ η * ‖y_min‖ ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
      linarith
    have hx_mem_inter : grad y_min ∈ O ∩ exposedLocus φ_low φ_up (dualContinuousSet Eucl) :=
      ⟨hx_eta_O, (hgrad_exposed y_min hymin_U₀).1⟩
    exact (biInf_le (f := conjugateOn φ_up (dualContinuousSet Eucl)) hx_mem_inter).trans
      hconj_le_C₀

end EssentiallySmooth

/-! ### 4. Exposing Families of Functions (`Examples 4.9(3)`) -/

section ExposingFamily

/-- **Examples 4.9(3)**: a family $(f_a)_{a \in E}$ in $C_{\overline{\phi}}(E)$ is an
*exposing family* for $(\underline{\phi}, \overline{\phi})$ if
$f_x \in B_{\overline{\phi}}(E)$ and $\overline{\phi}(f_x) = \underline{\phi}(f_x) = 0$ for
every $x \in E$, $f_a(x) \le f_x(x)$ for all $a, x \in E$, and $f_x(y) < f_y(y)$ for all
$y \ne x$. -/
@[expose] def IsExposingFamily {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_low φ_up : BorelBotFun E → EReal) (f : E → C(E, ℝ)) : Prop :=
  (∀ x : E,
    InExpDomain φ_up (BorelBotFun.ofContinuousMap (f x)) ∧
    φ_up (BorelBotFun.ofContinuousMap (f x)) = 0 ∧
    φ_low (BorelBotFun.ofContinuousMap (f x)) = 0) ∧
  (∀ a x : E, f a x ≤ f x x) ∧
  (∀ x y : E, y ≠ x → f x y < f y y)

/-- Definitional unfolding of `IsExposingFamily`. -/
theorem isExposingFamily_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_low φ_up : BorelBotFun E → EReal) (f : E → C(E, ℝ)) :
    IsExposingFamily φ_low φ_up f ↔
      (∀ x : E,
        InExpDomain φ_up (BorelBotFun.ofContinuousMap (f x)) ∧
        φ_up (BorelBotFun.ofContinuousMap (f x)) = 0 ∧
        φ_low (BorelBotFun.ofContinuousMap (f x)) = 0) ∧
      (∀ a x : E, f a x ≤ f x x) ∧
      (∀ x y : E, y ≠ x → f x y < f y y) := Iff.rfl

/-- **Examples 4.9(3)**: for an exposing family `(f_a)_{a ∈ E}`, the conjugate on `Set.range f`
satisfies $\overline{\phi}_{\mathcal{H}}^*(x) = \sup_{a \in E} f_a(x) = f_x(x)$ for all
$x \in E$. -/
theorem IsExposingFamily.conjugateOn_range_eq_iSup {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal}
    {f : E → C(E, ℝ)} (hf : IsExposingFamily φ_low φ_up f) (x : E) :
    conjugateOn φ_up (Set.range f) x = ⨆ a : E, ((f a x : ℝ) : EReal) ∧
      conjugateOn φ_up (Set.range f) x = ((f x x : ℝ) : EReal) := by
  have h1 : conjugateOn φ_up (Set.range f) x = ⨆ a : E, ((f a x : ℝ) : EReal) := by
    rw [conjugateOn_def]
    refine le_antisymm (iSup₂_le fun g hg ↦ ?_) (iSup_le fun a ↦ ?_)
    · obtain ⟨a, rfl⟩ := hg
      rw [(hf.1 a).2.1, sub_zero]
      exact le_iSup (f := fun b : E ↦ ((f b x : ℝ) : EReal)) a
    · refine le_iSup₂_of_le (f a) ⟨a, rfl⟩ ?_
      rw [(hf.1 a).2.1, sub_zero]
  have h2 : (⨆ a : E, ((f a x : ℝ) : EReal)) = ((f x x : ℝ) : EReal) := by
    refine le_antisymm (iSup_le fun a ↦ EReal.coe_le_coe_iff.2 (hf.2.1 a x)) ?_
    exact le_iSup (f := fun a : E ↦ ((f a x : ℝ) : EReal)) x
  exact ⟨h1, h1.trans h2⟩

/-- **Examples 4.9(3)**: for an exposing family `(f_a)_{a ∈ E}`, every point $x \in E$ is
$\mathcal{H}$-exposed (`exposedLocus φ_low φ_up (Set.range f) = Set.univ`), so
`HasRichExposedPoints φ_low φ_up (Set.range f)` holds trivially. -/
theorem IsExposingFamily.exposedLocus_range_eq_univ {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal}
    {f : E → C(E, ℝ)} (hf : IsExposingFamily φ_low φ_up f) :
    exposedLocus φ_low φ_up (Set.range f) = Set.univ := by
  ext x
  rw [mem_exposedLocus_iff]
  simp only [Set.mem_univ, iff_true]
  refine ⟨f x, ?_, (hf.1 x).2.1.trans (hf.1 x).2.2.symm, (hf.1 x).1⟩
  rw [isHExposingFun_def]
  refine ⟨⟨x, rfl⟩, fun y hyx ↦ ?_⟩
  rw [(hf.conjugateOn_range_eq_iSup y).2, (hf.conjugateOn_range_eq_iSup x).2,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hlt := hf.2.2 x y hyx
  linarith

/-- **Examples 4.9(3)**: `HasRichExposedPoints φ_low φ_up (Set.range f)` holds trivially for any
exposing family. -/
theorem IsExposingFamily.hasRichExposedPoints_range {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal}
    {f : E → C(E, ℝ)} (hf : IsExposingFamily φ_low φ_up f) :
    HasRichExposedPoints φ_low φ_up (Set.range f) := by
  rw [hasRichExposedPoints_def]
  intro O _
  rw [hf.exposedLocus_range_eq_univ, Set.inter_univ]

/-- **Examples 4.9(3)**: on a regular Hausdorff space `E` under `SatisfiesJointMaxitivity` and
tightness of `riskConcentration φ_up`, any exposing family `(f_a)_{a ∈ E}` identifies
$\overline{I}(x) = \underline{I}(x) = \overline{\phi}_{\mathcal{H}}^*(x) = \sup_{a \in E} f_a(x)$
for all $x \in E$ and yields full `HasRiskPairLDP` and `HasRiskPairLP`. -/
theorem IsExposingFamily.minRateFunction_and_LDP_LP {E : Type*} [TopologicalSpace E]
    [RegularSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    (htight : IsTightConcentration (riskConcentration φ_up))
    {f : E → C(E, ℝ)} (hf : IsExposingFamily φ_low φ_up f) :
    (∀ x : E,
      (minRateFunction (riskConcentration φ_low) x : EReal) =
        conjugateOn φ_up (Set.range f) x ∧
      (minRateFunction (riskConcentration φ_up) x : EReal) =
        conjugateOn φ_up (Set.range f) x ∧
      conjugateOn φ_up (Set.range f) x = ⨆ a : E, ((f a x : ℝ) : EReal)) ∧
    HasRiskPairLDP φ_low φ_up (fun x ↦ (conjugateOn φ_up (Set.range f) x).toENNReal) ∧
    HasRiskPairLP φ_low φ_up (fun x ↦ (conjugateOn φ_up (Set.range f) x).toENNReal) := by
  have hmain :=
    h.hasRiskPairLDP_and_LP_of_hasRichExposedPoints htight hf.hasRichExposedPoints_range
  refine ⟨fun x ↦ ?_, hmain.2.1, hmain.2.2⟩
  have hxE : x ∈ exposedLocus φ_low φ_up (Set.range f) := by
    rw [hf.exposedLocus_range_eq_univ]; trivial
  have hrate := h.minRateFunction_eq_conjugateOn_of_mem_exposedLocus htight hxE
  exact ⟨hrate.1, hrate.2, (hf.conjugateOn_range_eq_iSup x).1⟩

end ExposingFamily

end Papers.arxiv_2207_05982

end
