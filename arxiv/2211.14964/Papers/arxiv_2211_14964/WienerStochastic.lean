module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.PathFunctionals
public import Papers.arxiv_2211_14964.CaratheodoryDaniell
public import Papers.arxiv_2211_14964.WienerCylinder

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Trim

/-!
# Section 6.2 (Part 2): Wiener's Daniell Integral and Identification with Wiener Measure

This module formalizes the Daniell-integral construction of Wiener measure in Subsection 6.2
(*Stochastic processes*) of Adriaan de Clercq, *The Daniell Integral: Integration without measure*
(`arXiv:2211.14964v1`), under standard Lean axioms:

* The initial simple-function vector space `wienerInitialSpan` (`T₀`) spanned by indicators of
  finite-premeasure cylinder sets in `wienerCylinderRing` (proved equal to the span of indicators
  of rectangular cylinders `wienerRectangles`), together with its linear integral
  `wienerInitialSpanIntegral` and extended-real lift `(wienerInitialSet, wienerInitialIntegral)`.
* Explicit sum formula `I(∑ c_i χ_{R_i}) = ∑ c_i μ(R_i)`
  (`wienerInitialIntegral_sum_erealIndicator`) and verification of the extended vector lattice and
  `I`-integral axioms together with Stone's condition (`isExtendedVectorLattice_wienerInitialSet`,
  `isIIntegral_wienerInitialIntegral`, `isDaniellMeasurableFn_univ_wiener`).
* Extension to the Wiener integrable class `ℒ_W` (`wienerIntegrableClass`) and Wiener Daniell
  integral `∫_W` (`wienerDaniellIntegral`), inducing the complete probability measure
  `wienerDaniellMeasure` on `wienerDaniellMeasurableSpace`.
* Dense-evaluation generation of the Borel `σ`-algebra on `WienerPathSpace` by `wienerRectangles`
  and `wienerCylinderRing` (`measurableSpace_wienerPathSpace_eq_generateFrom_wienerRectangles`),
  showing that `wienerDaniellMeasure` restricts on Borel sets to `stdWienerPathMeasure`, equals
  the completion `stdWienerPathMeasure.completion`, pushes forward to
  `ProbabilityTheory.stdWienerMeasure` on `C([0, 1], ℝ)`, and yields exact equivalence between
  `wienerDaniellIntegral` and Bochner integration against `stdWienerPathMeasure` and
  `ProbabilityTheory.stdWienerMeasure`.
* Non-vacuity witness via the continuous time-integral functional `wienerUnitIntegralFn`
  (`f ↦ ∫₀¹ f(t) dt`), proving `realToERealFn wienerUnitIntegralFn ∉ wienerInitialSet` while both
  `wienerUnitIntegralFn` and `wienerUnitIntegralFn ^ 2` belong to `wienerIntegrableClass` with
  Wiener Daniell integrals `0` and `1 / 3`.

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 3601–3620):
  initial lattice `T₀`, linear functional `I`, extended class `ℒ_W`, Wiener Daniell integral
  `∫_W`, and identification of the resulting Daniell–Stone measure with Wiener measure.

## Formalization notes

Uses the repaired cylinder ring `wienerCylinderRing` and Gaussian transition pre-measure
`wienerPreMeasure` from `WienerCylinder.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal unitInterval

/-! ### Initial lattice `T₀` and linear functional `I` on `WienerPathSpace` -/

section InitialSpace

/-- Every cylinder set in `wienerCylinderRing` has `wienerPreMeasure ≤ 1`. -/
theorem wienerPreMeasure_le_one {E : Set WienerPathSpace} (hE : E ∈ wienerCylinderRing) :
    wienerPreMeasure E ≤ 1 := by
  rw [wienerPreMeasure_eq_stdWienerPathMeasure hE]
  exact prob_le_one

/-- Every cylinder set in `wienerCylinderRing` has finite `wienerPreMeasure`. -/
theorem wienerPreMeasure_lt_top {E : Set WienerPathSpace} (hE : E ∈ wienerCylinderRing) :
    wienerPreMeasure E < ⊤ :=
  (wienerPreMeasure_le_one hE).trans_lt ENNReal.one_lt_top

/-- Every rectangular Borel cylinder in `wienerRectangles` has finite `wienerPreMeasure`. -/
theorem wienerPreMeasure_lt_top_of_mem_wienerRectangles {E : Set WienerPathSpace}
    (hE : E ∈ wienerRectangles) : wienerPreMeasure E < ⊤ :=
  wienerPreMeasure_lt_top (wienerRectangles_subset_wienerCylinderRing hE)

/-- The initial real vector subspace `T₀` of cylinder simple functions on `WienerPathSpace`. -/
@[expose] def wienerInitialSpan : Submodule ℝ (WienerPathSpace → ℝ) :=
  ringSimpleSpan wienerCylinderRing wienerPreMeasure

theorem wienerInitialSpan_def :
    wienerInitialSpan = ringSimpleSpan wienerCylinderRing wienerPreMeasure := rfl

private theorem indicator_eq_sum_finpartition {E : Set WienerPathSpace} (P : Finpartition E) :
    E.indicator (1 : WienerPathSpace → ℝ) =
      ∑ u ∈ P.parts, u.indicator (1 : WienerPathSpace → ℝ) := by
  ext f
  simp only [Finset.sum_apply]
  have hU : (⋃ u ∈ P.parts, u) = E := by
    rw [← Finset.sup_set_eq_biUnion]
    change P.parts.sup id = E
    exact P.sup_parts
  by_cases hfE : f ∈ E
  · have hfU : f ∈ ⋃ u ∈ P.parts, u := by rw [hU]; exact hfE
    obtain ⟨u₀, hu₀, hfu₀⟩ := Set.mem_iUnion₂.mp hfU
    rw [Set.indicator_of_mem hfE, Pi.one_apply]
    exact (Set.indicator_of_mem hfu₀ (1 : WienerPathSpace → ℝ)).symm.trans
      (Finset.sum_eq_single_of_mem u₀ hu₀ fun u hu hne ↦
        Set.indicator_of_notMem (fun hfu ↦
          Set.disjoint_left.mp (P.disjoint (Finset.mem_coe.mpr hu)
            (Finset.mem_coe.mpr hu₀) hne) hfu hfu₀) 1).symm
  · rw [Set.indicator_of_notMem hfE]
    refine (Finset.sum_eq_zero fun u hu ↦ ?_).symm
    exact Set.indicator_of_notMem
      (fun hfu ↦ hfE (by rw [← hU]; exact Set.mem_iUnion₂.mpr ⟨u, hu, hfu⟩)) 1

/-- `wienerInitialSpan` coincides with the real span of indicators of rectangular Borel cylinders
`R ∈ wienerRectangles`. -/
theorem wienerInitialSpan_eq_span_wienerRectangles :
    wienerInitialSpan =
      Submodule.span ℝ {f : WienerPathSpace → ℝ | ∃ R ∈ wienerRectangles, f = R.indicator 1} := by
  refine le_antisymm ?_ ?_
  · rw [wienerInitialSpan_def, ringSimpleSpan_def, Submodule.span_le]
    rintro _ ⟨E, hE, -, rfl⟩
    obtain ⟨P, hP⟩ := isSetSemiring_wienerRectangles.mem_supClosure_iff.mp hE
    rw [indicator_eq_sum_finpartition P]
    exact Submodule.sum_mem _ fun u hu ↦
      Submodule.subset_span ⟨u, hP hu, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨R, hR, rfl⟩
    exact indicator_mem_ringSimpleSpan (wienerRectangles_subset_wienerCylinderRing hR)
      (wienerPreMeasure_lt_top_of_mem_wienerRectangles hR)

/-- Extended-real initial vector lattice `T₀` on `WienerPathSpace`. -/
@[expose] def wienerInitialSet : Set (WienerPathSpace → EReal) :=
  ringSimpleERealSet wienerCylinderRing wienerPreMeasure

theorem wienerInitialSet_def :
    wienerInitialSet = ringSimpleERealSet wienerCylinderRing wienerPreMeasure := rfl

@[simp, grind =] theorem mem_wienerInitialSet_iff {φ : WienerPathSpace → EReal} :
    φ ∈ wienerInitialSet ↔ ∃ f ∈ wienerInitialSpan, realToERealFn f = φ :=
  mem_ringSimpleERealSet_iff

/-- Canonical linear integral functional `I : wienerInitialSpan →ₗ[ℝ] ℝ`. -/
@[expose] def wienerInitialSpanIntegral : wienerInitialSpan →ₗ[ℝ] ℝ :=
  ringSimpleIntegral isSetRing_wienerCylinderRing isPreMeasure_wienerPreMeasure

/-- The initial functional `I : wienerInitialSet → ℝ` on extended-real cylinder simple functions. -/
@[expose] def wienerInitialIntegral : wienerInitialSet → ℝ :=
  ringSimpleERealIntegral isSetRing_wienerCylinderRing isPreMeasure_wienerPreMeasure

theorem wienerInitialIntegral_def (g : wienerInitialSet) :
    wienerInitialIntegral g =
      ringSimpleERealIntegral isSetRing_wienerCylinderRing isPreMeasure_wienerPreMeasure g := rfl

@[simp] theorem wienerInitialIntegral_erealIndicator {R : Set WienerPathSpace}
    (hR : R ∈ wienerCylinderRing) :
    wienerInitialIntegral ⟨erealIndicator R, mem_wienerInitialSet_iff.mpr
      ⟨R.indicator 1, indicator_mem_ringSimpleSpan hR (wienerPreMeasure_lt_top hR),
        (erealIndicator_def R).symm⟩⟩ = (wienerPreMeasure R).toReal :=
  ringSimpleERealIntegral_erealIndicator isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure hR (wienerPreMeasure_lt_top hR)

theorem wienerInitialIntegral_erealIndicator_wienerCylinder (P : IntervalPartition 0 1)
    {B : Fin P.n → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) :
    wienerInitialIntegral ⟨erealIndicator (wienerCylinder P B), mem_wienerInitialSet_iff.mpr
      ⟨(wienerCylinder P B).indicator 1,
        indicator_mem_ringSimpleSpan
          (wienerRectangles_subset_wienerCylinderRing ⟨P, B, hB, rfl⟩)
          (wienerPreMeasure_lt_top_of_mem_wienerRectangles ⟨P, B, hB, rfl⟩),
        (erealIndicator_def _).symm⟩⟩ = (wienerCylinderGaussianIntegral P B).toReal := by
  rw [wienerInitialIntegral_erealIndicator
      (wienerRectangles_subset_wienerCylinderRing ⟨P, B, hB, rfl⟩),
    wienerPreMeasure_wienerCylinder P hB]

/-- Explicit linear-combination evaluation `I(∑ c_i χ_{R_i}) = ∑ c_i μ(R_i)` for finite sums of
cylinder indicators in `wienerCylinderRing`. -/
theorem wienerInitialIntegral_sum_erealIndicator {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (R : ι → Set WienerPathSpace) (hR : ∀ i ∈ s, R i ∈ wienerCylinderRing) :
    wienerInitialIntegral
        ⟨realToERealFn (∑ i ∈ s, c i • (R i).indicator (1 : WienerPathSpace → ℝ)),
          mem_wienerInitialSet_iff.mpr
            ⟨_, sum_smul_indicator_mem_ringSimpleSpan s c R fun i hi ↦
              ⟨hR i hi, wienerPreMeasure_lt_top (hR i hi)⟩, rfl⟩⟩ =
      ∑ i ∈ s, c i * (wienerPreMeasure (R i)).toReal :=
  ringSimpleERealIntegral_sum_erealIndicator isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure s c R fun i hi ↦ ⟨hR i hi, wienerPreMeasure_lt_top (hR i hi)⟩

/-- Explicit linear-combination evaluation `I(∑ c_i χ_{R_i}) = ∑ c_i μ(R_i)` on rectangular
cylinders `R i ∈ wienerRectangles`. -/
theorem wienerInitialIntegral_sum_erealIndicator_rectangles {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (R : ι → Set WienerPathSpace) (hR : ∀ i ∈ s, R i ∈ wienerRectangles) :
    wienerInitialIntegral
        ⟨realToERealFn (∑ i ∈ s, c i • (R i).indicator (1 : WienerPathSpace → ℝ)),
          mem_wienerInitialSet_iff.mpr
            ⟨_, sum_smul_indicator_mem_ringSimpleSpan s c R fun i hi ↦
              ⟨wienerRectangles_subset_wienerCylinderRing (hR i hi),
                wienerPreMeasure_lt_top_of_mem_wienerRectangles (hR i hi)⟩, rfl⟩⟩ =
      ∑ i ∈ s, c i * (wienerPreMeasure (R i)).toReal :=
  wienerInitialIntegral_sum_erealIndicator s c R fun i hi ↦
    wienerRectangles_subset_wienerCylinderRing (hR i hi)

/-- `wienerInitialSet` is an extended vector lattice on `WienerPathSpace`. -/
theorem isExtendedVectorLattice_wienerInitialSet :
    IsExtendedVectorLattice wienerInitialSet :=
  isExtendedVectorLattice_ringSimpleERealSet isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure

/-- `wienerInitialIntegral` is an `I`-integral on `wienerInitialSet`. -/
theorem isIIntegral_wienerInitialIntegral :
    IsIIntegral wienerInitialSet wienerInitialIntegral :=
  isIIntegral_ringSimpleERealIntegral isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure

/-- The constant function `1 = χ_X` lies in `wienerInitialSet`. -/
theorem erealIndicator_univ_mem_wienerInitialSet :
    erealIndicator (Set.univ : Set WienerPathSpace) ∈ wienerInitialSet :=
  mem_wienerInitialSet_iff.mpr
    ⟨(Set.univ : Set WienerPathSpace).indicator 1,
      indicator_mem_ringSimpleSpan univ_mem_wienerCylinderRing
        (wienerPreMeasure_lt_top univ_mem_wienerCylinderRing),
      (erealIndicator_def Set.univ).symm⟩

/-- Stone's condition for `wienerInitialSet`. -/
theorem erealIndicator_univ_inf_mem_wienerInitialSet
    {φ : WienerPathSpace → EReal} (hφ : φ ∈ wienerInitialSet) :
    erealIndicator Set.univ ⊓ φ ∈ wienerInitialSet :=
  erealIndicator_univ_inf_mem_ringSimpleERealSet isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure hφ

/-- `χ_X` is Daniell measurable with respect to `wienerInitialIntegral`. -/
theorem isDaniellMeasurableFn_univ_wiener :
    IsDaniellMeasurableFn wienerInitialIntegral (erealIndicator Set.univ) :=
  isDaniellMeasurableFn_univ_ringSimple isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure

end InitialSpace

/-! ### Extended Wiener Daniell Integral `(ℒ_W, ∫_W)` and Induced Measure -/

section WienerDaniellMeasure

/-- The class `ℒ_W` of Wiener Daniell-integrable functions on `WienerPathSpace`. -/
abbrev wienerIntegrableClass : Set (WienerPathSpace → EReal) :=
  integrableClass wienerInitialIntegral

/-- The Wiener Daniell integral `∫_W : ℒ_W → ℝ`. -/
abbrev wienerDaniellIntegral : wienerIntegrableClass → ℝ :=
  daniellIntegral wienerInitialIntegral

/-- The `σ`-algebra of Wiener Daniell measurable sets on `WienerPathSpace`. -/
@[expose, instance_reducible] def wienerDaniellMeasurableSpace :
    MeasurableSpace WienerPathSpace :=
  daniellMeasurableSpace isExtendedVectorLattice_wienerInitialSet
    isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener

theorem wienerDaniellMeasurableSpace_def :
    wienerDaniellMeasurableSpace =
      daniellMeasurableSpace isExtendedVectorLattice_wienerInitialSet
        isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener := rfl

theorem measurableSet_wienerDaniellMeasurableSpace_iff {E : Set WienerPathSpace} :
    MeasurableSet[wienerDaniellMeasurableSpace] E ↔
      E ∈ daniellMeasurableSets wienerInitialIntegral :=
  measurableSet_daniellMeasurableSpace_iff isExtendedVectorLattice_wienerInitialSet
    isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener

/-- The complete Wiener measure obtained by applying the Daniell–Stone theorem to
`(wienerInitialSet, wienerInitialIntegral)`. -/
@[expose] def wienerDaniellMeasure : @Measure WienerPathSpace wienerDaniellMeasurableSpace :=
  daniellMeasure isExtendedVectorLattice_wienerInitialSet
    isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener

theorem wienerDaniellMeasure_def :
    wienerDaniellMeasure =
      daniellMeasure isExtendedVectorLattice_wienerInitialSet
        isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener := by rfl

/-- `wienerDaniellMeasure` is a complete measure on `wienerDaniellMeasurableSpace`. -/
theorem isComplete_wienerDaniellMeasure :
    @Measure.IsComplete WienerPathSpace wienerDaniellMeasurableSpace wienerDaniellMeasure :=
  isComplete_daniellMeasure isExtendedVectorLattice_wienerInitialSet
    isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener

/-- `wienerDaniellMeasure` agrees with `wienerPreMeasure` on every set in `wienerCylinderRing`. -/
theorem wienerDaniellMeasure_eq_wienerPreMeasure {E : Set WienerPathSpace}
    (hE : E ∈ wienerCylinderRing) :
    wienerDaniellMeasure E = wienerPreMeasure E :=
  daniellMeasure_ringSimple_eq isSetRing_wienerCylinderRing isPreMeasure_wienerPreMeasure
    isDaniellMeasurableFn_univ_wiener hE

/-- `wienerDaniellMeasure` agrees with `stdWienerPathMeasure` on every set in
`wienerCylinderRing`. -/
theorem wienerDaniellMeasure_eq_stdWienerPathMeasure_of_mem_cylinderRing
    {E : Set WienerPathSpace} (hE : E ∈ wienerCylinderRing) :
    wienerDaniellMeasure E = stdWienerPathMeasure E :=
  (wienerDaniellMeasure_eq_wienerPreMeasure hE).trans
    (wienerPreMeasure_eq_stdWienerPathMeasure hE)

/-- `wienerDaniellMeasure` assigns total mass `1` to `WienerPathSpace`. -/
theorem wienerDaniellMeasure_univ :
    wienerDaniellMeasure Set.univ = 1 := by
  rw [wienerDaniellMeasure_eq_stdWienerPathMeasure_of_mem_cylinderRing univ_mem_wienerCylinderRing,
    measure_univ]

instance isProbabilityMeasure_wienerDaniellMeasure :
    @IsProbabilityMeasure WienerPathSpace wienerDaniellMeasurableSpace wienerDaniellMeasure where
  measure_univ := wienerDaniellMeasure_univ

/-- Specialization of the Daniell–Stone theorem to `(wienerInitialSet, wienerInitialIntegral)`. -/
theorem wiener_daniell_stone :
    @Measure.IsComplete WienerPathSpace wienerDaniellMeasurableSpace wienerDaniellMeasure ∧
      (∀ x : WienerPathSpace → EReal,
        (x ∈ wienerIntegrableClass ↔
          @Measurable WienerPathSpace EReal wienerDaniellMeasurableSpace _ x ∧
            (∫⁻ t, (fnAbs x t).toENNReal ∂wienerDaniellMeasure) < ⊤) ∧
        (x ∈ wienerIntegrableClass ↔
          IsDaniellMuIntegrable isExtendedVectorLattice_wienerInitialSet
            isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener x)) ∧
      ∀ x : wienerIntegrableClass,
        wienerDaniellIntegral x = ∫ t, (x.1 t).toReal ∂wienerDaniellMeasure :=
  daniell_stone isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral
    fun _ hφ ↦ erealIndicator_univ_inf_mem_wienerInitialSet hφ

end WienerDaniellMeasure

/-! ### Borel `σ`-algebra Generation and Exact Identification with Wiener Measure -/

section WienerMeasureIdentification

private theorem dense_Ioi_zero_unitInterval : Dense (Set.Ioi (0 : unitInterval)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · let u : ℕ → unitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 2),
        ⟨by positivity, div_le_one_of_le₀
          (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]) (by positivity)⟩⟩
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioi (0 : unitInterval) := fun n ↦
      Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 1 / ((n : ℝ) + 2); positivity)
    have hu_lim : Tendsto u atTop (𝓝 (0 : unitInterval)) := by
      refine tendsto_subtype_rng.mpr ?_
      change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ))
      exact (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (2 : ℝ))))).congr fun n ↦ by simp [one_div]
    exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)
  · exact subset_closure
      (Subtype.coe_lt_coe.mp (lt_of_le_of_ne t.2.1 fun h ↦ ht (Subtype.ext h.symm)))

private theorem partition_insert_unit (t : unitInterval) (ht0 : 0 < (t : ℝ)) :
    ∃ P : IntervalPartition 0 1, ∃ i₀ : Fin P.n, P.rightUnit i₀ = t := by
  let P : IntervalPartition 0 1 :=
    { pts := {0, (t : ℝ), 1}
      a_mem := by simp
      b_mem := by simp
      pts_sub := fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact Set.left_mem_Icc.mpr zero_le_one;
          exact t.2; exact Set.right_mem_Icc.mpr zero_le_one] }
  have ht_mem : (t : ℝ) ∈ P.pts := by simp [P]
  have hex : ∃ k : Fin (P.n + 1), P.point k = (t : ℝ) := by
    by_contra hnot
    have hcard : (Finset.univ.image P.point).card < P.pts.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨(t : ℝ), ht_mem, fun him ↦ by
          rcases Finset.mem_image.mp him with ⟨k, _, hk⟩; exact hnot ⟨k, hk⟩⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        exact P.point_mem k
    rw [Finset.card_image_of_injective _ P.strictMono_point.injective,
      Finset.card_univ, Fintype.card_fin, P.card_pts] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨k, hk⟩ := hex
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, P.point_zero zero_le_one] at hk; linarith
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.mpr hk0
  refine ⟨P, i₀, ?_⟩
  ext
  change P.point i₀.succ = (t : ℝ)
  rw [hi₀, hk]

private theorem preimage_eval_mem_generateFrom_wienerRectangles (t : unitInterval)
    (ht : 0 < (t : ℝ)) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet[MeasurableSpace.generateFrom wienerRectangles]
      ((fun f : WienerPathSpace ↦ f.1 t) ⁻¹' B) := by
  by_cases ht1 : (t : ℝ) = 1
  · have ht_eq : t = 1 := Subtype.ext ht1
    have hrect : ((fun f : WienerPathSpace ↦ f.1 t) ⁻¹' B) =
        wienerCylinder (⊥ : IntervalPartition 0 1) (fun _ ↦ B) := by
      ext f
      simp only [Set.mem_preimage, mem_wienerCylinder_iff]
      have hpts : (⊥ : IntervalPartition 0 1).pts = {0, 1} := rfl
      have hnpos : 0 < (⊥ : IntervalPartition 0 1).n := by
        have hcard := (⊥ : IntervalPartition 0 1).card_pts
        rw [hpts, Finset.card_pair (by norm_num)] at hcard
        omega
      have hall1 : ∀ i : Fin (⊥ : IntervalPartition 0 1).n,
          (⊥ : IntervalPartition 0 1).rightUnit i = 1 := fun i ↦ by
        ext
        have hm := (⊥ : IntervalPartition 0 1).point_mem i.succ
        rw [hpts, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h0 | h1
        · have hpos := (⊥ : IntervalPartition 0 1).strictMono_point (Fin.succ_pos i)
          rw [(⊥ : IntervalPartition 0 1).point_zero zero_le_one, h0] at hpos
          exact absurd hpos (lt_irrefl 0)
        · exact h1
      constructor
      · intro hf i; rwa [hall1 i, ← ht_eq]
      · intro hf
        have h0 := hf ⟨0, hnpos⟩
        rwa [hall1 ⟨0, hnpos⟩, ← ht_eq] at h0
    rw [hrect]
    exact MeasurableSpace.measurableSet_generateFrom ⟨⊥, fun _ ↦ B, fun _ ↦ hB, rfl⟩
  · obtain ⟨P, i₀, hi₀⟩ := partition_insert_unit t ht
    have hrect : ((fun f : WienerPathSpace ↦ f.1 t) ⁻¹' B) =
        wienerCylinder P (Function.update (fun _ ↦ Set.univ) i₀ B) := by
      ext f
      simp only [Set.mem_preimage, mem_wienerCylinder_iff]
      constructor
      · intro hf j
        by_cases hj : j = i₀
        · subst hj; simpa [hi₀] using hf
        · simp [hj]
      · intro hf
        have h0 := hf i₀
        simpa [hi₀] using h0
    rw [hrect]
    refine MeasurableSpace.measurableSet_generateFrom ⟨P, _, fun j ↦ ?_, rfl⟩
    by_cases hj : j = i₀
    · subst hj; simpa using hB
    · simp [hj]

/-- The rectangular Borel cylinders `wienerRectangles` generate the canonical subspace Borel
`σ`-algebra on `WienerPathSpace`. -/
theorem measurableSpace_wienerPathSpace_eq_generateFrom_wienerRectangles :
    (inferInstance : MeasurableSpace WienerPathSpace) =
      MeasurableSpace.generateFrom wienerRectangles := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun E ⟨P, B, hB, hEq⟩ ↦ ?_)
  · change MeasurableSpace.comap Subtype.val ContinuousMap.measurableSpace ≤
      MeasurableSpace.generateFrom wienerRectangles
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_Ioi_zero_unitInterval,
      MeasurableSpace.comap_iSup, iSup_le_iff]
    rintro ⟨t, ht⟩
    rw [MeasurableSpace.comap_comp]
    rintro _ ⟨B, hB, rfl⟩
    exact preimage_eval_mem_generateFrom_wienerRectangles t ht hB
  · rw [hEq, wienerCylinder_eq_preimage]
    exact (MeasurableSet.univ_pi hB).preimage (measurable_wienerEval P)

/-- The cylinder algebra `wienerCylinderRing` generates the canonical Borel `σ`-algebra on
`WienerPathSpace`. -/
theorem measurableSpace_wienerPathSpace_eq_generateFrom_wienerCylinderRing :
    (inferInstance : MeasurableSpace WienerPathSpace) =
      MeasurableSpace.generateFrom wienerCylinderRing :=
  measurableSpace_wienerPathSpace_eq_generateFrom_wienerRectangles.trans
    generateFrom_wienerRectangles_eq_wienerCylinderRing

/-- Every Borel subset of `WienerPathSpace` is Wiener Daniell measurable. -/
theorem borel_le_wienerDaniellMeasurableSpace :
    (inferInstance : MeasurableSpace WienerPathSpace) ≤ wienerDaniellMeasurableSpace := by
  rw [measurableSpace_wienerPathSpace_eq_generateFrom_wienerCylinderRing]
  exact generateFrom_le_daniellMeasurableSpace_ringSimple isSetRing_wienerCylinderRing
    isPreMeasure_wienerPreMeasure isDaniellMeasurableFn_univ_wiener

/-- Trimming `wienerDaniellMeasure` to the canonical Borel `σ`-algebra on `WienerPathSpace`
recovers `stdWienerPathMeasure` identically. -/
theorem wienerDaniellMeasure_trim_eq_stdWienerPathMeasure :
    wienerDaniellMeasure.trim borel_le_wienerDaniellMeasurableSpace = stdWienerPathMeasure := by
  let hgen := measurableSpace_wienerPathSpace_eq_generateFrom_wienerCylinderRing
  refine @Measure.ext_of_generateFrom_of_iUnion WienerPathSpace inferInstance _ _
    wienerCylinderRing (fun _ ↦ Set.univ) hgen
    isSetRing_wienerCylinderRing.isSetSemiring.isPiSystem
    (Set.iUnion_const Set.univ) (fun _ ↦ univ_mem_wienerCylinderRing)
    (fun _ ↦ by
      rw [trim_measurableSet_eq borel_le_wienerDaniellMeasurableSpace MeasurableSet.univ,
        wienerDaniellMeasure_univ]
      exact ENNReal.one_ne_top)
    (fun E hE ↦ by
      have hEm : MeasurableSet E :=
        (congrArg (fun m ↦ @MeasurableSet WienerPathSpace m E) hgen).mpr
          (MeasurableSpace.measurableSet_generateFrom hE)
      rw [trim_measurableSet_eq borel_le_wienerDaniellMeasurableSpace hEm,
        wienerDaniellMeasure_eq_stdWienerPathMeasure_of_mem_cylinderRing hE])

/-- `wienerDaniellMeasure` agrees with `stdWienerPathMeasure` on every Borel subset of
`WienerPathSpace`. -/
theorem wienerDaniellMeasure_eq_stdWienerPathMeasure {E : Set WienerPathSpace}
    (hE : MeasurableSet E) :
    wienerDaniellMeasure E = stdWienerPathMeasure E := by
  rw [← wienerDaniellMeasure_trim_eq_stdWienerPathMeasure,
    trim_measurableSet_eq borel_le_wienerDaniellMeasurableSpace hE]

/-- Pushing forward the Borel restriction of `wienerDaniellMeasure` along `Subtype.val` recovers
`ProbabilityTheory.stdWienerMeasure` on `C([0, 1], ℝ)`. -/
theorem wienerDaniellMeasure_trim_map_val_eq_stdWienerMeasure :
    (wienerDaniellMeasure.trim borel_le_wienerDaniellMeasurableSpace).map Subtype.val =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [wienerDaniellMeasure_trim_eq_stdWienerPathMeasure]
  ext S _
  rw [Measure.map_apply measurable_subtype_coe ‹MeasurableSet S›, stdWienerPathMeasure_preimage]

private theorem measurable_wienerInitialSet {φ : WienerPathSpace → EReal}
    (hφ : φ ∈ wienerInitialSet) : Measurable φ := by
  obtain ⟨f, hf, rfl⟩ := mem_wienerInitialSet_iff.mp hφ
  have hf_meas : Measurable f := by
    refine ringSimpleSpan_induction Measurable hf
      (fun R hR _ ↦ (measurable_const.indicator ?_))
      measurable_zero (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂)
      (fun a _ _ h ↦ h.const_smul a)
    exact (congrArg (fun m ↦ @MeasurableSet WienerPathSpace m R)
      measurableSpace_wienerPathSpace_eq_generateFrom_wienerCylinderRing).mpr
        (MeasurableSpace.measurableSet_generateFrom hR)
  rw [realToERealFn_def]
  exact hf_meas.coe_real_ereal

private theorem measurable_of_mem_seqIncClass_wiener {φ : WienerPathSpace → EReal}
    (hφ : φ ∈ seqIncClass wienerInitialSet) : Measurable φ := by
  obtain ⟨u, hu⟩ := mem_seqIncClass_iff.mp hφ
  obtain ⟨_, rfl⟩ := tendstoInc_iff_iSup_eq.mp hu
  rw [show (⨆ n, (u n).1) = fun f ↦ ⨆ n, (u n).1 f from funext fun _ ↦ iSup_apply]
  exact Measurable.iSup fun n ↦ measurable_wienerInitialSet (u n).2

private theorem nullFn_wiener_ae_zero {z : WienerPathSpace → EReal} (hz0 : 0 ≤ z)
    (hzn : IsNullFn wienerInitialIntegral z) : z =ᵐ[stdWienerPathMeasure] 0 := by
  have hz_int : z ∈ wienerIntegrableClass := (isNullFn_iff.mp hzn).1
  have hIz : daniellIntegral wienerInitialIntegral ⟨z, hz_int⟩ = 0 :=
    hzn.daniellIntegral_eq_zero isExtendedVectorLattice_wienerInitialSet
      isIIntegral_wienerInitialIntegral
  have hex : ∀ k : ℕ, ∃ φ : seqIncClass wienerInitialSet, z ≤ φ.1 ∧
      seqIntegral wienerInitialIntegral φ ≤ ((1 / (k + 1 : ℝ) : ℝ) : EReal) := fun k ↦ by
    have hlt : upperIntegral wienerInitialIntegral z < ((1 / (k + 1 : ℝ) : ℝ) : EReal) := by
      rw [← coe_daniellIntegral_eq_upperIntegral wienerInitialIntegral ⟨z, hz_int⟩, hIz,
        EReal.coe_lt_coe_iff]
      positivity
    rw [upperIntegral_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hIφ⟩ := hlt
    exact ⟨φ, hφ, hIφ.le⟩
  choose φ hz_le hIφ using hex
  let W : WienerPathSpace → EReal := fun f ↦ ⨅ k : ℕ, (φ k).1 f
  have hW_meas : Measurable W :=
    Measurable.iInf fun k ↦ measurable_of_mem_seqIncClass_wiener (φ k).2
  have hW_lint : (∫⁻ f, (W f).toENNReal ∂wienerDaniellMeasure) = 0 := nonpos_iff_eq_zero.mp <| by
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto hlim (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hφk_ntop : seqIntegral wienerInitialIntegral (φ k) ≠ ⊤ :=
      ((hIφ k).trans_lt (EReal.coe_lt_top _)).ne
    obtain ⟨hm, hIm⟩ := mem_integrableClass_of_mem_seqIncClass_of_ne_top
      isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral (φ k) hφk_ntop
    have hφk_nn : 0 ≤ (φ k).1 := fun f ↦ (hz0 f).trans (hz_le k f)
    have hD_le : ENNReal.ofReal (wienerDaniellIntegral ⟨(φ k).1, hm⟩) ≤
        ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
      refine ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp ?_)
      have hle := hIφ k
      rw [← hIm] at hle
      simpa [one_div] using hle
    have h_eq : (∫⁻ f, ((φ k).1 f).toENNReal ∂wienerDaniellMeasure) =
        ENNReal.ofReal (wienerDaniellIntegral ⟨(φ k).1, hm⟩) := by
      have hI_eq : wienerDaniellIntegral ⟨(φ k).1, hm⟩ =
          ∫ f, ((φ k).1 f).toReal ∂wienerDaniellMeasure := by
        rw [wienerDaniellMeasure_def]
        exact daniellIntegral_eq_integral isExtendedVectorLattice_wienerInitialSet
          isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener ⟨(φ k).1, hm⟩
      have hmu := (isDaniellMuIntegrable_iff isExtendedVectorLattice_wienerInitialSet
        isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener).mp
        ((mem_integrableClass_iff_isDaniellMuIntegrable isExtendedVectorLattice_wienerInitialSet
          isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener).mp hm)
      rw [← wienerDaniellMeasure_def] at hmu
      have hae_fin : ∀ᵐ f ∂wienerDaniellMeasure, fnAbs (φ k).1 f ≠ ⊤ := hmu.2.1
      have hae_eq : (fun f ↦ ((φ k).1 f).toENNReal) =ᵐ[wienerDaniellMeasure]
          fun f ↦ ENNReal.ofReal (((φ k).1 f).toReal) := by
        filter_upwards [hae_fin] with f hf
        have hnt : (φ k).1 f ≠ ⊤ := fun ht ↦ hf (by simp [ht])
        exact EReal.toENNReal_of_ne_top hnt
      have hint_r : Integrable (fun f ↦ ((φ k).1 f).toReal) wienerDaniellMeasure := hmu.2.2
      rw [lintegral_congr_ae hae_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_r
        (Eventually.of_forall fun f ↦ EReal.toReal_nonneg (hφk_nn f))]
      congr 1
      exact hI_eq.symm
    calc (∫⁻ f, (W f).toENNReal ∂wienerDaniellMeasure)
        ≤ ∫⁻ f, ((φ k).1 f).toENNReal ∂wienerDaniellMeasure :=
          lintegral_mono fun f ↦ EReal.toENNReal_le_toENNReal (iInf_le (fun m ↦ (φ m).1 f) k)
      _ = ENNReal.ofReal (wienerDaniellIntegral ⟨(φ k).1, hm⟩) := h_eq
      _ ≤ ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := hD_le
  let N : Set WienerPathSpace := {f | (W f).toENNReal ≠ 0}
  have hN_borel : MeasurableSet N :=
    (hW_meas.ereal_toENNReal (measurableSet_singleton 0)).compl
  have hWD_meas : @Measurable WienerPathSpace ℝ≥0∞ wienerDaniellMeasurableSpace _
      (fun f ↦ (W f).toENNReal) :=
    hW_meas.ereal_toENNReal.mono borel_le_wienerDaniellMeasurableSpace le_rfl
  have hND0 : wienerDaniellMeasure N = 0 := by
    have hae := (@lintegral_eq_zero_iff WienerPathSpace wienerDaniellMeasurableSpace
      wienerDaniellMeasure _ hWD_meas).mp hW_lint
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hae
    exact hae
  have hNS0 : stdWienerPathMeasure N = 0 := by
    rwa [← wienerDaniellMeasure_eq_stdWienerPathMeasure hN_borel]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun f (hf : z f ≠ 0) ↦ show f ∈ N from fun hW0 ↦ hf ?_) hNS0
  exact le_antisymm ((le_iInf fun k ↦ hz_le k f).trans (EReal.toENNReal_eq_zero_iff.mp hW0)) (hz0 f)

/-- Exact characterization of `daniellMeasurableSets wienerInitialIntegral` as the
`stdWienerPathMeasure`-null-measurable sets. -/
theorem mem_daniellMeasurableSets_wiener_iff_nullMeasurableSet {E : Set WienerPathSpace} :
    E ∈ daniellMeasurableSets wienerInitialIntegral ↔
      NullMeasurableSet E stdWienerPathMeasure := by
  constructor
  · intro hE
    have hE_int : erealIndicator E ∈ wienerIntegrableClass :=
      (erealIndicator_mem_integrableClass_iff_measure_lt_top
        isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral
        isDaniellMeasurableFn_univ_wiener hE).mpr
        (by rw [← wienerDaniellMeasure_def]; exact measure_lt_top _ _)
    let φ₁ : seqIncClass wienerInitialSet :=
      ⟨erealIndicator Set.univ, subset_seqIncClass wienerInitialSet
        erealIndicator_univ_mem_wienerInitialSet⟩
    obtain ⟨y, hy, z, hz0, hzn, heq, _⟩ := exists_seqDecClass_fnSub_of_le_ne_top
      isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral hE_int φ₁
      (fun f ↦ by simpa [φ₁] using erealIndicator_le_one E f)
      (fun f ↦ by simpa [φ₁] using erealIndicator_ne_top Set.univ f)
    obtain ⟨φ, _, hφ_dec⟩ := exists_seqIncClass_ne_top_dec_of_mem_seqDecClass
      isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral hy
    have hy_meas : Measurable y := by
      obtain ⟨_, hinf⟩ := tendstoDec_iff_iInf_eq.mp hφ_dec
      rw [show y = fun f ↦ ⨅ n, (φ n).1 f from funext fun f ↦ by rw [← hinf, iInf_apply]]
      exact Measurable.iInf fun n ↦ measurable_of_mem_seqIncClass_wiener (φ n).2
    have hae : erealIndicator E =ᵐ[stdWienerPathMeasure] y := by
      filter_upwards [nullFn_wiener_ae_zero hz0 hzn] with f hzf
      have hz0' : z f = 0 := hzf
      rw [heq, fnSub_apply, hz0', erealSub_def, neg_zero, erealAdd_zero]
    have hpre := (hy_meas.nullMeasurable.congr hae.symm) (measurableSet_singleton (1 : EReal))
    rwa [show erealIndicator E ⁻¹' {(1 : EReal)} = E by
      ext f; by_cases hf : f ∈ E <;> simp [hf]] at hpre
  · intro hE
    obtain ⟨s, hsE, hsm, hsae⟩ := hE.exists_measurable_subset_ae_eq
    obtain ⟨t, hEt, htm, htae⟩ := hE.exists_measurable_superset_ae_eq
    have hts_null : stdWienerPathMeasure (t \ s) = 0 := by
      rw [measure_sdiff (hsE.trans hEt) hsm.nullMeasurableSet (measure_ne_top _ _),
        measure_congr (htae.trans hsae.symm), tsub_self]
    have hts_A : t \ s ∈ daniellMeasurableSets wienerInitialIntegral :=
      (measurableSet_wienerDaniellMeasurableSpace_iff).mp
        (borel_le_wienerDaniellMeasurableSpace _ (htm.diff hsm))
    have hts_D0 : wienerDaniellMeasure (t \ s) = 0 :=
      (wienerDaniellMeasure_eq_stdWienerPathMeasure (htm.diff hsm)).trans hts_null
    have hEs_A := (subset_daniellMeasurableSets_of_measure_zero
      isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral
      isDaniellMeasurableFn_univ_wiener hts_A hts_D0 (Set.sdiff_subset_sdiff_left hEt)).1
    have hs_A : s ∈ daniellMeasurableSets wienerInitialIntegral :=
      (measurableSet_wienerDaniellMeasurableSpace_iff).mp
        (borel_le_wienerDaniellMeasurableSpace _ hsm)
    rw [← Set.union_sdiff_cancel hsE]
    exact (isSigmaAlgebra_daniellMeasurableSets isExtendedVectorLattice_wienerInitialSet
      isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener).isSigmaRing.union_mem
      hs_A hEs_A

/-- Exact equality of `σ`-algebras between `wienerDaniellMeasurableSpace` and the
`stdWienerPathMeasure`-completion `NullMeasurableSpace WienerPathSpace stdWienerPathMeasure`. -/
theorem wienerDaniellMeasurableSpace_eq :
    wienerDaniellMeasurableSpace =
      @NullMeasurableSpace.instMeasurableSpace WienerPathSpace inferInstance
        stdWienerPathMeasure := by
  ext E
  rw [measurableSet_wienerDaniellMeasurableSpace_iff,
    mem_daniellMeasurableSets_wiener_iff_nullMeasurableSet]
  rfl

/-- `wienerDaniellMeasure` coincides with `stdWienerPathMeasure.completion` setwise on every
subset of `WienerPathSpace`. -/
theorem wienerDaniellMeasure_eq_completion (E : Set WienerPathSpace) :
    wienerDaniellMeasure E = stdWienerPathMeasure.completion E := by
  rw [Measure.completion_apply]
  refine le_antisymm ?_ ?_
  · obtain ⟨t, hEt, htm, htv⟩ := MeasureTheory.exists_measurable_superset stdWienerPathMeasure E
    exact (measure_mono hEt).trans_eq ((wienerDaniellMeasure_eq_stdWienerPathMeasure htm).trans htv)
  · obtain ⟨t, hEt, htm, htd⟩ :=
      @MeasureTheory.exists_measurable_superset WienerPathSpace wienerDaniellMeasurableSpace
        wienerDaniellMeasure E
    rw [measurableSet_wienerDaniellMeasurableSpace_iff,
      mem_daniellMeasurableSets_wiener_iff_nullMeasurableSet] at htm
    obtain ⟨s, hst, hsm, hsae⟩ := htm.exists_measurable_subset_ae_eq
    obtain ⟨u, htu, hum, huae⟩ := htm.exists_measurable_superset_ae_eq
    have hsu_eq : stdWienerPathMeasure s = stdWienerPathMeasure u :=
      measure_congr (hsae.trans huae.symm)
    have hDt_eq : wienerDaniellMeasure t = stdWienerPathMeasure t := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono htu).trans_eq
          ((wienerDaniellMeasure_eq_stdWienerPathMeasure hum).trans (measure_congr huae))
      · calc stdWienerPathMeasure t = stdWienerPathMeasure s := measure_congr hsae.symm
          _ = wienerDaniellMeasure s := (wienerDaniellMeasure_eq_stdWienerPathMeasure hsm).symm
          _ ≤ wienerDaniellMeasure t := measure_mono hst
    exact (measure_mono hEt).trans_eq (hDt_eq.symm.trans htd)

/-- Unconditional Daniell–Stone equivalence for real-valued functionals on `WienerPathSpace`:
`realToERealFn f ∈ wienerIntegrableClass` if and only if `Integrable f stdWienerPathMeasure`. -/
theorem realToERealFn_mem_wienerIntegrableClass_iff_integrable (f : WienerPathSpace → ℝ) :
    realToERealFn f ∈ wienerIntegrableClass ↔ Integrable f stdWienerPathMeasure := by
  rw [realToERealFn_mem_integrableClass_iff_integrable
    isExtendedVectorLattice_wienerInitialSet isIIntegral_wienerInitialIntegral
    isDaniellMeasurableFn_univ_wiener]
  have htrim := wienerDaniellMeasure_trim_eq_stdWienerPathMeasure
  constructor
  · intro hf
    obtain ⟨g, hg_sm, hfg⟩ := hf.aestronglyMeasurable
    borelize ℝ
    have hg_meas : @Measurable WienerPathSpace ℝ wienerDaniellMeasurableSpace _ g :=
      @StronglyMeasurable.measurable WienerPathSpace ℝ _ wienerDaniellMeasurableSpace _ _ _ _ hg_sm
    have hg_null : NullMeasurable g stdWienerPathMeasure := fun _ hs ↦ by
      have hpre := hg_meas hs
      rwa [measurableSet_wienerDaniellMeasurableSpace_iff,
        mem_daniellMeasurableSets_wiener_iff_nullMeasurableSet] at hpre
    have hfg' : f =ᵐ[stdWienerPathMeasure] g := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hfg ⊢
      exact (wienerDaniellMeasure_eq_completion _).symm.trans
        ((Measure.completion_apply _ _).symm.trans hfg)
    have hsm := (hg_null.congr hfg'.symm).aemeasurable.aestronglyMeasurable
    have hg_int : @Integrable ℝ _ _ WienerPathSpace wienerDaniellMeasurableSpace (hsm.mk f)
        wienerDaniellMeasure :=
      hf.congr <| by
        rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
        have heq := hsm.ae_eq_mk
        rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at heq
        exact (wienerDaniellMeasure_eq_completion _).trans
          ((Measure.completion_apply _ _).trans heq)
    have hg0 := MeasureTheory.Integrable.trim borel_le_wienerDaniellMeasurableSpace hg_int
      hsm.stronglyMeasurable_mk
    rw [htrim] at hg0
    exact hg0.congr hsm.ae_eq_mk.symm
  · intro hf
    rw [← htrim] at hf
    exact MeasureTheory.integrable_of_integrable_trim borel_le_wienerDaniellMeasurableSpace hf

/-- For every Wiener Daniell-integrable real-valued functional `f : WienerPathSpace → ℝ`,
`wienerDaniellIntegral ⟨realToERealFn f, hf⟩` coincides with `∫ x, f x ∂stdWienerPathMeasure`. -/
theorem wienerDaniellIntegral_realToERealFn_eq_integral (f : WienerPathSpace → ℝ)
    (hf : realToERealFn f ∈ wienerIntegrableClass) :
    wienerDaniellIntegral ⟨realToERealFn f, hf⟩ = ∫ x, f x ∂stdWienerPathMeasure := by
  dsimp only [wienerDaniellIntegral]
  rw [daniellIntegral_realToERealFn_eq_integral isExtendedVectorLattice_wienerInitialSet
    isIIntegral_wienerInitialIntegral isDaniellMeasurableFn_univ_wiener hf]
  have htrim := wienerDaniellMeasure_trim_eq_stdWienerPathMeasure
  have hint := (realToERealFn_mem_wienerIntegrableClass_iff_integrable f).mp hf
  have hsm_trim : AEStronglyMeasurable f
      (wienerDaniellMeasure.trim borel_le_wienerDaniellMeasurableSpace) := by
    rw [htrim]; exact hint.aestronglyMeasurable
  have h := integral_trim_ae borel_le_wienerDaniellMeasurableSpace hsm_trim
  rwa [htrim] at h

/-- Exact identification of Wiener Daniell integrability and integral for path functionals
`F : C([0, 1], ℝ) → ℝ` with `ProbabilityTheory.stdWienerMeasure`. -/
theorem wienerDaniellIntegral_comp_val_eq_integral_stdWienerMeasure
    (F : C(unitInterval, ℝ) → ℝ) :
    (realToERealFn (F ∘ Subtype.val) ∈ wienerIntegrableClass ↔
      Integrable F (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ))) ∧
    ∀ hf : realToERealFn (F ∘ Subtype.val) ∈ wienerIntegrableClass,
      wienerDaniellIntegral ⟨realToERealFn (F ∘ Subtype.val), hf⟩ =
        ∫ γ, F γ ∂(ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  have hEmb : MeasurableEmbedding (Subtype.val : WienerPathSpace → C(unitInterval, ℝ)) :=
    MeasurableEmbedding.subtype_coe
      ((measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 0))
  have hmap : stdWienerPathMeasure.map Subtype.val =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    rw [← wienerDaniellMeasure_trim_eq_stdWienerPathMeasure]
    exact wienerDaniellMeasure_trim_map_val_eq_stdWienerMeasure
  have heq : (realToERealFn (F ∘ Subtype.val) ∈ wienerIntegrableClass ↔
      Integrable F (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ))) := by
    rw [realToERealFn_mem_wienerIntegrableClass_iff_integrable, ← hmap]
    exact hEmb.integrable_map_iff.symm
  refine ⟨heq, fun hf ↦ ?_⟩
  rw [wienerDaniellIntegral_realToERealFn_eq_integral (F ∘ Subtype.val) hf, ← hmap]
  have hint : Integrable F (stdWienerPathMeasure.map Subtype.val) := hmap.symm ▸ heq.mp hf
  exact (integral_map measurable_subtype_coe.aemeasurable hint.aestronglyMeasurable).symm

end WienerMeasureIdentification

/-! ### Non-vacuity Witness via Integrated Brownian Paths -/

section NonVacuity

/-- The continuous path-integral functional `f ↦ ∫₀¹ f(t) dt` on `WienerPathSpace`. -/
@[expose] def wienerUnitIntegralFn (f : WienerPathSpace) : ℝ :=
  ContinuousMap.unitIntegral f.1

theorem wienerUnitIntegralFn_def (f : WienerPathSpace) :
    wienerUnitIntegralFn f = ContinuousMap.unitIntegral f.1 := rfl

private theorem exists_bound_of_mem_wienerInitialSpan {g : WienerPathSpace → ℝ}
    (hg : g ∈ wienerInitialSpan) : ∃ M : ℝ, ∀ f : WienerPathSpace, |g f| ≤ M := by
  refine ringSimpleSpan_induction (fun h ↦ ∃ M : ℝ, ∀ f : WienerPathSpace, |h f| ≤ M) hg
    (fun R _ _ ↦ ⟨1, fun f ↦ by by_cases hf : f ∈ R <;> simp [hf]⟩)
    ⟨0, fun _ ↦ by simp⟩
    (fun g₁ g₂ _ _ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ↦ ⟨M₁ + M₂, fun f ↦
      (abs_add_le (g₁ f) (g₂ f)).trans (add_le_add (hM₁ f) (hM₂ f))⟩)
    (fun a g _ ⟨M, hM⟩ ↦ ⟨|a| * M, fun f ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM f) (abs_nonneg a)⟩)

/-- Non-vacuity witness on `WienerPathSpace`: the time-integral functional `f ↦ ∫₀¹ f(t) dt`
and its square are not cylinder simple functions in `wienerInitialSet`, yet both belong to
`wienerIntegrableClass` (`ℒ_W`) with Wiener Daniell integrals `0` and `1 / 3`. -/
theorem wienerUnitIntegral_mem_wienerIntegrableClass_not_mem_initial :
    realToERealFn wienerUnitIntegralFn ∉ wienerInitialSet ∧
      realToERealFn (fun f ↦ (wienerUnitIntegralFn f) ^ 2) ∉ wienerInitialSet ∧
      ∃ (hf₁ : realToERealFn wienerUnitIntegralFn ∈ wienerIntegrableClass)
        (hf₂ : realToERealFn (fun f ↦ (wienerUnitIntegralFn f) ^ 2) ∈ wienerIntegrableClass),
        wienerDaniellIntegral ⟨realToERealFn wienerUnitIntegralFn, hf₁⟩ = 0 ∧
        wienerDaniellIntegral
          ⟨realToERealFn (fun f ↦ (wienerUnitIntegralFn f) ^ 2), hf₂⟩ = 1 / 3 := by
  let γ₀ : C(unitInterval, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩
  let uHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hγ₀_pos : 0 < γ₀.unitIntegral := by
    have hlow : (Set.Ici uHalf).indicator (fun _ : unitInterval ↦ (1 / 2 : ℝ)) ≤ γ₀ := fun t ↦ by
      by_cases ht : t ∈ Set.Ici uHalf
      · rw [Set.indicator_of_mem ht]
        exact ht
      · rw [Set.indicator_of_notMem ht]
        exact t.2.1
    have hint_low : (∫ t : unitInterval,
        (Set.Ici uHalf).indicator (fun _ : unitInterval ↦ (1 / 2 : ℝ)) t) = 1 / 4 := by
      rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
        Measure.real_def, unitInterval.volume_Ici,
        ENNReal.toReal_ofReal (by change 0 ≤ 1 - (1 / 2 : ℝ); norm_num)]
      change (1 - (1 / 2 : ℝ)) * (1 / 2) = 1 / 4
      norm_num
    have hint_le := integral_mono
      ((integrable_const (1 / 2 : ℝ) (μ := (volume : Measure unitInterval))).indicator
        measurableSet_Ici)
      (γ₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hlow
    rw [hint_low, ← ContinuousMap.unitIntegral_def γ₀] at hint_le
    linarith
  have hnot₁ : realToERealFn wienerUnitIntegralFn ∉ wienerInitialSet := by
    intro hmem
    obtain ⟨g, hg, hEq⟩ := mem_wienerInitialSet_iff.mp hmem
    have hg_eq : g = wienerUnitIntegralFn := realToERealFn_injective hEq
    obtain ⟨M, hM⟩ := exists_bound_of_mem_wienerInitialSpan (hg_eq ▸ hg)
    let c : ℝ := (|M| + 1) / γ₀.unitIntegral
    let f : WienerPathSpace := ⟨c • γ₀, by change c * (0 : ℝ) = 0; ring⟩
    have hval : wienerUnitIntegralFn f = |M| + 1 := by
      change (c • γ₀).unitIntegral = |M| + 1
      rw [ContinuousMap.unitIntegral_smul]
      dsimp only [c]
      field_simp [hγ₀_pos.ne']
    have hle := hM f
    rw [hval, abs_of_pos (by positivity)] at hle
    linarith [le_abs_self M]
  have hnot₂ : realToERealFn (fun f ↦ (wienerUnitIntegralFn f) ^ 2) ∉ wienerInitialSet := by
    intro hmem
    obtain ⟨g, hg, hEq⟩ := mem_wienerInitialSet_iff.mp hmem
    have hg_eq : g = fun f ↦ (wienerUnitIntegralFn f) ^ 2 := realToERealFn_injective hEq
    obtain ⟨M, hM⟩ := exists_bound_of_mem_wienerInitialSpan (hg_eq ▸ hg)
    let c : ℝ := (√(|M| + 1)) / γ₀.unitIntegral
    let f : WienerPathSpace := ⟨c • γ₀, by change c * (0 : ℝ) = 0; ring⟩
    have hval : wienerUnitIntegralFn f = √(|M| + 1) := by
      change (c • γ₀).unitIntegral = √(|M| + 1)
      rw [ContinuousMap.unitIntegral_smul]
      dsimp only [c]
      field_simp [hγ₀_pos.ne']
    have hle := hM f
    rw [hval, Real.sq_sqrt (by positivity), abs_of_pos (by positivity)] at hle
    linarith [le_abs_self M]
  have hlaw : (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
      ContinuousMap.unitIntegral = gaussianReal 0 (1 / 3) :=
    ProbabilityTheory.map_unitIntegral_stdWienerMeasure
  have hmem1 : MemLp id (1 : ℝ≥0) (gaussianReal (0 : ℝ) (1 / 3)) :=
    ProbabilityTheory.memLp_id_gaussianReal 1
  have hint_id : Integrable id (gaussianReal (0 : ℝ) (1 / 3)) := by
    rwa [← memLp_one_iff_integrable]
  have hmem2 : MemLp id (2 : ℝ≥0) (gaussianReal (0 : ℝ) (1 / 3)) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (0 : ℝ) (1 / 3)) := by
    simpa [id_eq] using hmem2.integrable_sq
  have hcomp1 := wienerDaniellIntegral_comp_val_eq_integral_stdWienerMeasure
    ContinuousMap.unitIntegral
  have hcomp2 := wienerDaniellIntegral_comp_val_eq_integral_stdWienerMeasure
    (fun γ ↦ (ContinuousMap.unitIntegral γ) ^ 2)
  have hF1_int : Integrable ContinuousMap.unitIntegral
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    have hmem_map : Integrable id
        ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          ContinuousMap.unitIntegral) := hlaw.symm ▸ hint_id
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      ContinuousMap.measurable_unitIntegral.aemeasurable).mp hmem_map
  have hF2_int : Integrable (fun γ : C(unitInterval, ℝ) ↦ (ContinuousMap.unitIntegral γ) ^ 2)
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    have hmem_map : Integrable (fun x : ℝ ↦ x ^ 2)
        ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          ContinuousMap.unitIntegral) := hlaw.symm ▸ hint_sq
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      ContinuousMap.measurable_unitIntegral.aemeasurable).mp hmem_map
  have hfn1 : wienerUnitIntegralFn = ContinuousMap.unitIntegral ∘ Subtype.val := rfl
  have hfn2 : (fun f ↦ (wienerUnitIntegralFn f) ^ 2) =
      (fun γ ↦ (ContinuousMap.unitIntegral γ) ^ 2) ∘ Subtype.val := rfl
  have hf₁ : realToERealFn wienerUnitIntegralFn ∈ wienerIntegrableClass :=
    hfn1 ▸ hcomp1.1.mpr hF1_int
  have hf₂ : realToERealFn (fun f ↦ (wienerUnitIntegralFn f) ^ 2) ∈ wienerIntegrableClass :=
    hfn2 ▸ hcomp2.1.mpr hF2_int
  refine ⟨hnot₁, hnot₂, hf₁, hf₂, ?_, ?_⟩
  · rw [show (⟨realToERealFn wienerUnitIntegralFn, hf₁⟩ : wienerIntegrableClass) =
        ⟨realToERealFn (ContinuousMap.unitIntegral ∘ Subtype.val), hfn1 ▸ hf₁⟩ from rfl,
      hcomp1.2]
    change ∫ γ, id (ContinuousMap.unitIntegral γ)
      ∂(ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) = 0
    rw [← integral_map ContinuousMap.measurable_unitIntegral.aemeasurable
      measurable_id.aestronglyMeasurable, hlaw]
    simp only [id_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  · rw [show (⟨realToERealFn fun f ↦ (wienerUnitIntegralFn f) ^ 2, hf₂⟩ :
          wienerIntegrableClass) =
        ⟨realToERealFn ((fun γ ↦ (ContinuousMap.unitIntegral γ) ^ 2) ∘ Subtype.val),
          hfn2 ▸ hf₂⟩ from rfl,
      hcomp2.2]
    change ∫ γ, (fun x : ℝ ↦ x ^ 2) (ContinuousMap.unitIntegral γ)
      ∂(ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) = 1 / 3
    rw [← integral_map ContinuousMap.measurable_unitIntegral.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, hlaw]
    have hvar : Var[fun x : ℝ ↦ x; gaussianReal (0 : ℝ) (1 / 3)] = ((1 / 3 : ℝ≥0) : ℝ) :=
      ProbabilityTheory.variance_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal] at hvar
    simpa using hvar

end NonVacuity

end Papers.arxiv_2211_14964
