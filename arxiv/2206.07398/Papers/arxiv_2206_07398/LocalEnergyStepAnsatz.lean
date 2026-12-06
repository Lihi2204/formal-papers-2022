module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v1),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2206_07398.ModelAndLinearStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# Local-Limit Energy Functional, Step-Density Ansatz, and Zero-Self-Interaction Minima

Formalization of Section 4, Section 4.1, and Section 4.2 of Giunta,
Hillen, Lewis, and Potts (`arXiv:2206.07398v1`) under standard Lean axioms, re-exporting
`ModelAndLinearStability`.

## Main declarations

- **Local-limit free energy, zero-dissipation constancy, and step-density ansatz**:
  `localEnergyFunctional`, `local_zero_dissipation_dichotomy`,
  `exists_const_localPotential_of_deriv_eq_zero`, `multiStepProfile`,
  `multiStepProfile_apply_of_mem`, `speciesMass_multiStepProfile`, `stepProfile`,
  `speciesMass_stepProfile`, `stepProfile_bounds_of_mass`, `localEnergyFunctional_stepProfile`.
- **Support-overlap Fréchet bounds and torus interval attainment**:
  `setMeasure_inter_bounds`, `torusIntervalSet`, `measurableSet_torusIntervalSet`,
  `torusIntervalSet_inter`, `setMeasure_torusIntervalSet`, `exists_sets_minimal_overlap`,
  `exists_sets_maximal_overlap`.
- **Mutual avoidance**:
  `admissibleHeights`, `stepAvoidanceEnergy`, `segregationPoint`, `homogeneousPoint`,
  `mem_admissibleHeights_homogeneousPoint`, `mem_admissibleHeights_segregationPoint`,
  `segregationPoint_sum_inv_eq`, `stepAvoidanceEnergy_le_localEnergyFunctional`,
  `exists_stepProfile_eq_stepAvoidanceEnergy`,
  `stepAvoidanceEnergy_segregationPoint_lt_of_disjoint`,
  `not_isLocalMinOn_stepAvoidanceEnergy_of_lt`, `eq_homogeneousPoint_of_isLocalMinOn_gt`,
  `isLocalMinOn_stepAvoidanceEnergy_homogeneousPoint`,
  `isLocalMinOn_stepAvoidanceEnergy_segregationPoint_iff`,
  `localMinima_stepAvoidanceEnergy_of_lt`, `localMinima_stepAvoidanceEnergy_of_gt`,
  `unit_avoidance_bistability_window`.
- **Mutual attraction**:
  `stepAttractionEnergy`, `stepAttractionEnergy_le_localEnergyFunctional`,
  `exists_stepProfile_eq_stepAttractionEnergy`, `tendsto_stepAttractionEnergy_atBot`,
  `exists_stepProfile_tendsto_localEnergyFunctional_atBot`,
  `eq_homogeneousPoint_of_isLocalMinOn_stepAttractionEnergy`,
  `isLocalMinOn_stepAttractionEnergy_homogeneousPoint_iff`, `am_gm_attraction_threshold_lt`,
  `isLocalMinOn_homogeneousPoint_of_linear_stable`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v1`):
  - Section 4 (lines 481–593: local energy functional on line 501 and step-ansatz steady-state
    relations on lines 537–565).
  - Section 4.1 & 4.1.1 (lines 594–745: zero self-interaction mutual-avoidance step ansatz,
    energy reduction, and boundary minima on lines 600–718).
  - Section 4.2 & 4.2.1 (lines 770–898: zero self-interaction mutual-attraction nested-support
    step ansatz and blow-down on lines 776–792).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2206_07398
open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Real Matrix

section LocalEnergyAndStepAnsatz

/-- Local-limit free-energy functional on `PeriodicTorus L`. -/
def localEnergyFunctional {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)] (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → PeriodicTorus L → ℝ) : ℝ :=
  ∫ x : PeriodicTorus L, ∑ i : Fin N,
    u i x * (D i * Real.log (u i x) + (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * u j x)
theorem localEnergyFunctional_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)] (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → PeriodicTorus L → ℝ) :
    localEnergyFunctional D γ u = ∫ x : PeriodicTorus L, ∑ i : Fin N,
      u i x * (D i * Real.log (u i x) + (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * u j x) := by rfl

/-- Pointwise dichotomy for vanishing one-dimensional local energy dissipation density. -/
theorem local_zero_dissipation_dichotomy {N : ℕ} (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    u i x * (deriv (fun y ↦ D i * Real.log (u i y) + ∑ j : Fin N, γ i j * u j y) x) ^ 2 = 0 ↔
      u i x = 0 ∨ deriv (fun y ↦ D i * Real.log (u i y) + ∑ j : Fin N, γ i j * u j y) x = 0 := by
  rw [mul_eq_zero, sq_eq_zero_iff]

/-- Constancy of the local chemical potential where $u_i > 0$ and dissipation vanishes. -/
theorem exists_const_localPotential_of_deriv_eq_zero {N : ℕ} (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) {u : Fin N → ℝ → ℝ} {i : Fin N} {a b : ℝ}
    (hu_diff : ∀ j, DifferentiableOn ℝ (u j) (Set.Ioo a b)) (hu_pos : ∀ x ∈ Set.Ioo a b, 0 < u i x)
    (hdiss : ∀ x ∈ Set.Ioo a b,
      u i x * (deriv (fun y ↦ D i * Real.log (u i y) + ∑ j : Fin N, γ i j * u j y) x) ^ 2 = 0) :
    ∃ c : ℝ, ∀ x ∈ Set.Ioo a b, D i * Real.log (u i x) + ∑ j : Fin N, γ i j * u j x = c := by
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ ((((hu_diff i x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).log
      (hu_pos x hx).ne').differentiableWithinAt.const_mul (D i)).add
        (DifferentiableWithinAt.fun_sum fun j _ ↦ (hu_diff j x hx).const_mul (γ i j)))
    fun x hx ↦ ((local_zero_dissipation_dichotomy D γ u i x).mp (hdiss x hx)).resolve_left
      (hu_pos x hx).ne'

/-- Multi-step piecewise-constant density profile on `PeriodicTorus ![L]`. -/
def multiStepProfile {L : ℝ} {N h : ℕ} (uVal : Fin N → Fin h → ℝ)
    (S : Fin N → Fin h → Set (PeriodicTorus ![L])) (i : Fin N) (x : PeriodicTorus ![L]) : ℝ :=
  ∑ l : Fin h, Set.indicator (S i l) (fun _ ↦ uVal i l) x
theorem multiStepProfile_def {L : ℝ} {N h : ℕ} (uVal : Fin N → Fin h → ℝ)
    (S : Fin N → Fin h → Set (PeriodicTorus ![L])) (i : Fin N) (x : PeriodicTorus ![L]) :
    multiStepProfile uVal S i x = ∑ l : Fin h, Set.indicator (S i l) (fun _ ↦ uVal i l) x := by rfl

/-- Pointwise value of `multiStepProfile` on a pairwise-disjoint piece `S i l`. -/
theorem multiStepProfile_apply_of_mem {L : ℝ} {N h : ℕ} (uVal : Fin N → Fin h → ℝ)
    {S : Fin N → Fin h → Set (PeriodicTorus ![L])} {i : Fin N}
    (hdisj : Pairwise (Function.onFun Disjoint (S i))) {l : Fin h} {x : PeriodicTorus ![L]}
    (hx : x ∈ S i l) : multiStepProfile uVal S i x = uVal i l := by
  rw [multiStepProfile_def, Finset.sum_eq_single l (fun m _ hml ↦
    Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hml.symm) hx) _)
    (fun hl ↦ absurd (Finset.mem_univ l) hl), Set.indicator_of_mem hx]

/-- Total mass of `multiStepProfile` as a weighted sum of piece measures. -/
theorem speciesMass_multiStepProfile {L : ℝ} [Fact (0 < L)] {N h : ℕ} (uVal : Fin N → Fin h → ℝ)
    {S : Fin N → Fin h → Set (PeriodicTorus ![L])} {i : Fin N} (hS : ∀ l, MeasurableSet (S i l)) :
    speciesMass (multiStepProfile uVal S) i = ∑ l : Fin h, uVal i l * setMeasure (S i l) := by
  rw [speciesMass_def, show multiStepProfile uVal S i =
      fun x ↦ ∑ l : Fin h, Set.indicator (S i l) (fun _ ↦ uVal i l) x from rfl,
    integral_finsetSum _ fun l _ ↦ (integrable_const (uVal i l)).indicator (hS l)]; exact (
    Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_indicator (hS l), setIntegral_const, smul_eq_mul, ← setMeasure_def, mul_comm])

/-- Two-species single-step indicator profile on `PeriodicTorus ![L]`. -/
def stepProfile {L : ℝ} (uC : Fin 2 → ℝ) (S : Fin 2 → Set (PeriodicTorus ![L])) (i : Fin 2)
    (x : PeriodicTorus ![L]) : ℝ := Set.indicator (S i) (fun _ ↦ uC i) x
theorem stepProfile_def {L : ℝ} (uC : Fin 2 → ℝ) (S : Fin 2 → Set (PeriodicTorus ![L])) (i : Fin 2)
    (x : PeriodicTorus ![L]) : stepProfile uC S i x = Set.indicator (S i) (fun _ ↦ uC i) x := by rfl
@[simp, grind =] theorem stepProfile_apply {L : ℝ} (uC : Fin 2 → ℝ)
    (S : Fin 2 → Set (PeriodicTorus ![L])) (i : Fin 2) (x : PeriodicTorus ![L]) :
    stepProfile uC S i x = Set.indicator (S i) (fun _ ↦ uC i) x := by rfl

/-- Total mass of a single-step `stepProfile`. -/
theorem speciesMass_stepProfile {L : ℝ} [Fact (0 < L)] (uC : Fin 2 → ℝ)
    {S : Fin 2 → Set (PeriodicTorus ![L])} {i : Fin 2} (hS : MeasurableSet (S i)) :
    speciesMass (stepProfile uC S) i = uC i * setMeasure (S i) := by
  rw [speciesMass_def, show stepProfile uC S i = Set.indicator (S i) (fun _ ↦ uC i) from rfl,
    integral_indicator hS, setIntegral_const, smul_eq_mul, ← setMeasure_def, mul_comm]

private lemma setMeasure_le_period {L : ℝ} [Fact (0 < L)] (S : Set (PeriodicTorus ![L])) :
    setMeasure S ≤ L := by
  rw [setMeasure_def]
  exact (measureReal_mono (Set.subset_univ S)).trans_eq (by
    rw [← setMeasure_def, setMeasure_univ_periodicTorus, torusVolume_def, Fin.prod_univ_one,
      Matrix.cons_val_zero])

/-- Positivity and height bounds implied by $u_i^c |S_i| = p_i > 0$ on `PeriodicTorus ![L]`. -/
theorem stepProfile_bounds_of_mass {L : ℝ} [hL : Fact (0 < L)] {uC p : Fin 2 → ℝ}
    {S : Fin 2 → Set (PeriodicTorus ![L])} {i : Fin 2} (hmass : uC i * setMeasure (S i) = p i)
    (hp : 0 < p i) :
    0 < setMeasure (S i) ∧ setMeasure (S i) ≤ L ∧ 0 < uC i ∧ p i / L ≤ uC i := by
  have hnn : 0 ≤ setMeasure (S i) := by rw [setMeasure_def]; exact measureReal_nonneg
  have hS_pos := lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0, mul_zero] at hmass; linarith
  have hu_pos := pos_of_mul_pos_left (hmass ▸ hp) hnn; exact ⟨hS_pos,
    setMeasure_le_period (S i), hu_pos, (div_le_iff₀ hL.out).mpr
      (by rw [← hmass]; exact mul_le_mul_of_nonneg_left (setMeasure_le_period (S i)) hu_pos.le)⟩

/-- Exact evaluation of `localEnergyFunctional` on a symmetric two-species `stepProfile`. -/
theorem localEnergyFunctional_stepProfile {L : ℝ} [Fact (0 < L)] (D p uC : Fin 2 → ℝ)
    (γ : Matrix (Fin 2) (Fin 2) ℝ) {S : Fin 2 → Set (PeriodicTorus ![L])} (hγ : γ 0 1 = γ 1 0)
    (hS0 : MeasurableSet (S 0)) (hS1 : MeasurableSet (S 1))
    (hmass : ∀ i, uC i * setMeasure (S i) = p i) :
    localEnergyFunctional D γ (stepProfile uC S) =
      (∑ i : Fin 2, p i * (D i * Real.log (uC i) + (1 / 2 : ℝ) * γ i i * uC i)) +
        γ 0 1 * uC 0 * uC 1 * setMeasure (S 0 ∩ S 1) := by
  let c : Fin 2 → ℝ := fun i ↦ uC i * (D i * Real.log (uC i) + (1 / 2 : ℝ) * γ i i * uC i)
  let f₀ := (S 0).indicator (fun _ : PeriodicTorus ![L] ↦ c 0)
  let f₁ := (S 1).indicator (fun _ : PeriodicTorus ![L] ↦ c 1)
  let f₁₂ := (S 0 ∩ S 1).indicator (fun _ : PeriodicTorus ![L] ↦ γ 0 1 * uC 0 * uC 1)
  have hpt : ∀ x, (∑ i : Fin 2, stepProfile uC S i x * (D i * Real.log (stepProfile uC S i x) +
      (1 / 2 : ℝ) * ∑ j : Fin 2, γ i j * stepProfile uC S j x)) = (f₀ x + f₁ x) + f₁₂ x := by
    intro x; simp only [Fin.sum_univ_two, stepProfile_apply, f₀, f₁, f₁₂, c, ← hγ]
    by_cases h0 : x ∈ S 0 <;> by_cases h1 : x ∈ S 1 <;>
      simp only [h0, h1, Set.mem_inter_iff, Set.indicator_of_mem, Set.indicator_of_notMem,
        not_false_eq_true, and_self, and_false, false_and, mul_zero, zero_mul, add_zero,
        zero_add] <;> ring
  have hf0 : Integrable f₀ volume := (integrable_const _).indicator hS0
  have hf1 : Integrable f₁ volume := (integrable_const _).indicator hS1
  rw [localEnergyFunctional_def, funext hpt, integral_add (f := fun x ↦ f₀ x + f₁ x) (g := f₁₂)
    (hf0.add hf1) ((integrable_const _).indicator (hS0.inter hS1)), integral_add hf0 hf1]; simp only
    [f₀, f₁, f₁₂, c, integral_indicator hS0, integral_indicator hS1,
      integral_indicator (hS0.inter hS1), setIntegral_const, smul_eq_mul, ← setMeasure_def,
      Fin.sum_univ_two]
  linear_combination (D 0 * Real.log (uC 0) + (1 / 2 : ℝ) * γ 0 0 * uC 0) * hmass 0 +
    (D 1 * Real.log (uC 1) + (1 / 2 : ℝ) * γ 1 1 * uC 1) * hmass 1

end LocalEnergyAndStepAnsatz
section SupportOverlap

/-- Fréchet intersection-measure bounds on `PeriodicTorus ![L]`. -/
theorem setMeasure_inter_bounds {L : ℝ} [Fact (0 < L)] {S₀ S₁ : Set (PeriodicTorus ![L])}
    (hS₁ : MeasurableSet S₁) :
    max 0 (setMeasure S₀ + setMeasure S₁ - L) ≤ setMeasure (S₀ ∩ S₁) ∧
      setMeasure (S₀ ∩ S₁) ≤ min (setMeasure S₀) (setMeasure S₁) := by
  have hadd : setMeasure (S₀ ∪ S₁) + setMeasure (S₀ ∩ S₁) = setMeasure S₀ + setMeasure S₁ := by
    simp only [setMeasure_def, Measure.real_def]; rw [
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_union_add_inter S₀ hS₁]
  have hsup : setMeasure (S₀ ∪ S₁) ≤ L := setMeasure_le_period (S₀ ∪ S₁)
  simp only [setMeasure_def] at hadd hsup ⊢
  exact ⟨max_le measureReal_nonneg (by linarith),
    le_min (measureReal_mono Set.inter_subset_left) (measureReal_mono Set.inter_subset_right)⟩

/-- Quotient image of a real subset `J ⊆ [0, L)` in `PeriodicTorus ![L]`. -/
def torusIntervalSet (L : ℝ) (J : Set ℝ) : Set (PeriodicTorus ![L]) :=
  {x | x 0 ∈ ((↑) : ℝ → AddCircle L) '' J}
theorem torusIntervalSet_def (L : ℝ) (J : Set ℝ) :
    torusIntervalSet L J = {x | x 0 ∈ ((↑) : ℝ → AddCircle L) '' J} := by rfl

private lemma mem_coe_image_iff_equivIco {L : ℝ} [Fact (0 < L)] {J : Set ℝ}
    (hsub : J ⊆ Set.Ico 0 L) (u : AddCircle L) :
    u ∈ ((↑) : ℝ → AddCircle L) '' J ↔ (AddCircle.equivIco L 0 u : ℝ) ∈ J :=
  ⟨fun ⟨_, hy, hu⟩ ↦ hu ▸ (by rwa [AddCircle.equivIco_coe_of_mem (by simpa using hsub hy)]),
   fun hu ↦ ⟨(AddCircle.equivIco L 0 u : ℝ), hu, AddCircle.coe_equivIco (p := L) (a := 0)⟩⟩

private lemma measurableSet_coe_image {L : ℝ} [Fact (0 < L)] {J : Set ℝ} (hJ : MeasurableSet J)
    (hsub : J ⊆ Set.Ico 0 L) : MeasurableSet (((↑) : ℝ → AddCircle L) '' J) := by
  rw [show ((↑) : ℝ → AddCircle L) '' J =
    (fun u : AddCircle L ↦ (AddCircle.measurableEquivIco L 0 u : ℝ)) ⁻¹' J from
      Set.ext (mem_coe_image_iff_equivIco hsub)]; exact (
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco L 0).measurable) hJ)

/-- Measurability of `torusIntervalSet L J` for measurable `J ⊆ [0, L)`. -/
theorem measurableSet_torusIntervalSet {L : ℝ} [Fact (0 < L)] {J : Set ℝ} (hJ : MeasurableSet J)
    (hsub : J ⊆ Set.Ico 0 L) : MeasurableSet (torusIntervalSet L J) :=
  (measurableSet_coe_image hJ hsub).preimage (measurable_pi_apply 0)

/-- Intersection of two `torusIntervalSet`s inside `[0, L)`. -/
theorem torusIntervalSet_inter {L : ℝ} [Fact (0 < L)] {J₁ J₂ : Set ℝ} (h₁ : J₁ ⊆ Set.Ico 0 L)
    (h₂ : J₂ ⊆ Set.Ico 0 L) :
    torusIntervalSet L J₁ ∩ torusIntervalSet L J₂ = torusIntervalSet L (J₁ ∩ J₂) := by
  ext x; let u : AddCircle L := x 0
  change u ∈ ((↑) : ℝ → AddCircle L) '' J₁ ∧ u ∈ ((↑) : ℝ → AddCircle L) '' J₂ ↔
    u ∈ ((↑) : ℝ → AddCircle L) '' (J₁ ∩ J₂)
  rw [mem_coe_image_iff_equivIco h₁, mem_coe_image_iff_equivIco h₂,
    mem_coe_image_iff_equivIco (Set.inter_subset_left.trans h₁), Set.mem_inter_iff]

/-- Measure of `torusIntervalSet L J` equals `volume.real J` for measurable `J ⊆ [0, L)`. -/
theorem setMeasure_torusIntervalSet {L : ℝ} [Fact (0 < L)] {J : Set ℝ} (hJ : MeasurableSet J)
    (hsub : J ⊆ Set.Ico 0 L) : setMeasure (torusIntervalSet L J) = volume.real J := by
  let U : Set (AddCircle L) := ((↑) : ℝ → AddCircle L) '' J
  have hU := measurableSet_coe_image hJ hsub
  have hvol := (volume_preserving_piUnique
    (fun j : Fin 1 ↦ AddCircle (![L] j))).measure_preimage hU.nullMeasurableSet
  have hIoo : ((↑) : ℝ → AddCircle L) ⁻¹' U ∩ Set.Ioo 0 L = J ∩ Set.Ioo 0 L := Set.ext fun y ↦
    and_congr_left fun hy ↦ by rw [Set.mem_preimage, mem_coe_image_iff_equivIco hsub,
      AddCircle.equivIco_coe_of_mem ⟨hy.1.le, by simpa using hy.2⟩]
  have hv (A : Set ℝ) (hA : A ⊆ Set.Icc 0 L) : volume A = volume (A ∩ Set.Ioo 0 L) := by
    rw [← measure_sdiff_null (measure_union_null (Real.volume_singleton (a := 0))
      (Real.volume_singleton (a := L)))]
    congr 1; ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_inter_iff, Set.mem_Ioo]; exact ⟨fun ⟨hy, hn⟩ ↦ ⟨hy,
        lt_of_le_of_ne (hA hy).1 (Ne.symm (mt Or.inl hn)),
        lt_of_le_of_ne (hA hy).2 (mt Or.inr hn)⟩,
        fun ⟨hy, h0, h1⟩ ↦ ⟨hy, fun h ↦ h.elim h0.ne' h1.ne⟩⟩
  rw [setMeasure_def, Measure.real_def, Measure.real_def, show volume (torusIntervalSet L J) =
    volume U from hvol, AddCircle.add_projection_respects_measure L 0 hU,
    hv (((↑) : ℝ → AddCircle L) ⁻¹' U ∩ Set.Ioc 0 (0 + L))
      (fun y hy ↦ ⟨hy.2.1.le, by linarith [hy.2.2]⟩), Set.inter_assoc,
    show Set.Ioc 0 (0 + L) ∩ Set.Ioo 0 L = Set.Ioo 0 L from Set.inter_eq_right.mpr fun _ h ↦
      ⟨h.1, by linarith [h.2]⟩, hIoo, ← hv J (fun y hy ↦ ⟨(hsub hy).1, (hsub hy).2.le⟩)]

private lemma setMeasure_torusInterval_Ico (L a b : ℝ) [Fact (0 < L)] (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ L) : Set.Ico a b ⊆ Set.Ico 0 L ∧ MeasurableSet (torusIntervalSet L (Set.Ico a b)) ∧
      setMeasure (torusIntervalSet L (Set.Ico a b)) = b - a := by
  have hsub : Set.Ico a b ⊆ Set.Ico 0 L := fun _ hy ↦ ⟨ha.trans hy.1, lt_of_lt_of_le hy.2 hb⟩
  exact ⟨hsub, measurableSet_torusIntervalSet measurableSet_Ico hsub, by
    rw [setMeasure_torusIntervalSet measurableSet_Ico hsub, Real.volume_real_Ico_of_le hab]⟩

/-- Minimal-overlap attainment on `PeriodicTorus ![L]`. -/
theorem exists_sets_minimal_overlap {L : ℝ} [Fact (0 < L)] {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 L)
    (hs₁ : s₁ ∈ Set.Icc 0 L) : ∃ S₀ S₁ : Set (PeriodicTorus ![L]), MeasurableSet S₀ ∧
      MeasurableSet S₁ ∧ setMeasure S₀ = s₀ ∧ setMeasure S₁ = s₁ ∧
      setMeasure (S₀ ∩ S₁) = max 0 (s₀ + s₁ - L) := by
  obtain ⟨h0, m0, v0⟩ := setMeasure_torusInterval_Ico L 0 s₀ le_rfl hs₀.1 hs₀.2
  obtain ⟨h1, m1, v1⟩ := setMeasure_torusInterval_Ico L (L - s₁) L (by linarith [hs₁.2])
    (by linarith [hs₁.1]) le_rfl
  refine ⟨_, _, m0, m1, by linarith, by linarith, ?_⟩; rw [torusIntervalSet_inter h0 h1,
    setMeasure_torusIntervalSet (measurableSet_Ico.inter measurableSet_Ico)
      (Set.inter_subset_left.trans h0), Set.Ico_inter_Ico, max_eq_right (by linarith [hs₁.2]),
    min_eq_left hs₀.2]
  by_cases hle : L - s₁ ≤ s₀
  · rw [Real.volume_real_Ico_of_le hle, max_eq_right (by linarith)]; ring
  · rw [Set.Ico_eq_empty_of_le (not_le.mp hle).le, measureReal_empty, max_eq_left (by linarith)]

/-- Maximal-overlap attainment on `PeriodicTorus ![L]`. -/
theorem exists_sets_maximal_overlap {L : ℝ} [Fact (0 < L)] {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 L)
    (hs₁ : s₁ ∈ Set.Icc 0 L) : ∃ S₀ S₁ : Set (PeriodicTorus ![L]), MeasurableSet S₀ ∧
      MeasurableSet S₁ ∧ setMeasure S₀ = s₀ ∧ setMeasure S₁ = s₁ ∧
      setMeasure (S₀ ∩ S₁) = min s₀ s₁ := by
  obtain ⟨h0, m0, v0⟩ := setMeasure_torusInterval_Ico L 0 s₀ le_rfl hs₀.1 hs₀.2
  obtain ⟨h1, m1, v1⟩ := setMeasure_torusInterval_Ico L 0 s₁ le_rfl hs₁.1 hs₁.2
  refine ⟨_, _, m0, m1, by linarith, by linarith, ?_⟩; rw [torusIntervalSet_inter h0 h1,
    setMeasure_torusIntervalSet (measurableSet_Ico.inter measurableSet_Ico)
      (Set.inter_subset_left.trans h0), Set.Ico_inter_Ico, max_self,
    Real.volume_real_Ico_of_le (le_min hs₀.1 hs₁.1), sub_zero]

end SupportOverlap
section MutualAvoidance

/-- Admissible height quadrant $\{u \in \mathbb{R}^2 : u_i \ge p_i / L\}$. -/
def admissibleHeights (L : ℝ) (p : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {u | p 0 / L ≤ u 0 ∧ p 1 / L ≤ u 1}
theorem admissibleHeights_def (L : ℝ) (p : Fin 2 → ℝ) :
    admissibleHeights L p = {u | p 0 / L ≤ u 0 ∧ p 1 / L ≤ u 1} := by rfl
@[simp, grind =] theorem mem_admissibleHeights_iff (L : ℝ) (p u : Fin 2 → ℝ) :
    u ∈ admissibleHeights L p ↔ p 0 / L ≤ u 0 ∧ p 1 / L ≤ u 1 := Iff.rfl

private lemma admissible_bounds {L : ℝ} {p u : Fin 2 → ℝ} (hL : 0 < L) (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hu : u ∈ admissibleHeights L p) (i : Fin 2) :
    0 < p i ∧ 0 < u i ∧ 0 < p i / u i ∧ p i / u i ≤ L := by
  have hp : 0 < p i := by fin_cases i <;> assumption
  have hle : p i / L ≤ u i := by fin_cases i <;> [exact hu.1; exact hu.2]
  have hu_pos := (div_pos hp hL).trans_le hle
  exact ⟨hp, hu_pos, div_pos hp hu_pos,
    (div_le_iff₀ hu_pos).mpr (by linarith [(div_le_iff₀ hL).mp hle])⟩

/-- Reduced step-ansatz energy for mutual avoidance ($\gamma_{12} > 0$). -/
def stepAvoidanceEnergy (L : ℝ) (p D : Fin 2 → ℝ) (γ₁₁ γ₁₂ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (∑ i : Fin 2, p i * (D i * Real.log (u i) + (1 / 2 : ℝ) * γ₁₁ * u i)) +
    if p 0 / u 0 + p 1 / u 1 ≤ L then 0 else γ₁₂ * u 0 * u 1 * (p 0 / u 0 + p 1 / u 1 - L)
theorem stepAvoidanceEnergy_def (L : ℝ) (p D : Fin 2 → ℝ) (γ₁₁ γ₁₂ : ℝ) (u : Fin 2 → ℝ) :
    stepAvoidanceEnergy L p D γ₁₁ γ₁₂ u =
      (∑ i : Fin 2, p i * (D i * Real.log (u i) + (1 / 2 : ℝ) * γ₁₁ * u i)) +
        if p 0 / u 0 + p 1 / u 1 ≤ L then 0
        else γ₁₂ * u 0 * u 1 * (p 0 / u 0 + p 1 / u 1 - L) := by rfl

private lemma stepAvoidance0_of_le {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (h : p 0 / u 0 + p 1 / u 1 ≤ L) : stepAvoidanceEnergy L p D 0 γ₁₂ u =
      p 0 * D 0 * Real.log (u 0) + p 1 * D 1 * Real.log (u 1) := by
  rw [stepAvoidanceEnergy_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  simp only [Fin.sum_univ_two, mul_zero, zero_mul, add_zero]; ring

private lemma stepAvoidance0_of_gt {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₂ : ℝ} (hu0 : 0 < u 0)
    (hu1 : 0 < u 1) (h : L < p 0 / u 0 + p 1 / u 1) : stepAvoidanceEnergy L p D 0 γ₁₂ u =
      p 0 * D 0 * Real.log (u 0) + p 1 * D 1 * Real.log (u 1) +
        γ₁₂ * (p 0 * u 1 + p 1 * u 0 - L * u 0 * u 1) := by
  rw [stepAvoidanceEnergy_def, ite_eq_right_iff.mpr fun hc ↦ absurd h (not_lt.mpr hc)]
  simp only [Fin.sum_univ_two]; field_simp [hu0.ne', hu1.ne']; ring

/-- Segregated boundary candidate $\mathcal{M}_S$. -/
def segregationPoint (L : ℝ) (p D : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p 0 * D 0 + p 1 * D 1) / (D 0 * L), (p 0 * D 0 + p 1 * D 1) / (D 1 * L)]
theorem segregationPoint_def (L : ℝ) (p D : Fin 2 → ℝ) : segregationPoint L p D =
    ![(p 0 * D 0 + p 1 * D 1) / (D 0 * L), (p 0 * D 0 + p 1 * D 1) / (D 1 * L)] := by rfl

/-- Homogeneous candidate $\mathcal{M}_H = (p_1 / L, p_2 / L)$. -/
def homogeneousPoint (L : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 0 / L, p 1 / L]
theorem homogeneousPoint_def (L : ℝ) (p : Fin 2 → ℝ) :
    homogeneousPoint L p = ![p 0 / L, p 1 / L] := by rfl

/-- `homogeneousPoint L p` belongs to `admissibleHeights L p`. -/
theorem mem_admissibleHeights_homogeneousPoint (L : ℝ) (p : Fin 2 → ℝ) :
    homogeneousPoint L p ∈ admissibleHeights L p := by simp [homogeneousPoint_def]

/-- `segregationPoint L p D` belongs to `admissibleHeights L p`. -/
theorem mem_admissibleHeights_segregationPoint {L : ℝ} {p D : Fin 2 → ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) :
    segregationPoint L p D ∈ admissibleHeights L p := by
  rw [mem_admissibleHeights_iff, segregationPoint_def]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one]; exact ⟨(div_le_div_iff₀ hL (mul_pos hD0 hL)).mpr
      (by nlinarith [mul_pos hp1 hD1]),
      (div_le_div_iff₀ hL (mul_pos hD1 hL)).mpr (by nlinarith [mul_pos hp0 hD0])⟩

/-- Support measures at `segregationPoint L p D` sum to `L`. -/
theorem segregationPoint_sum_inv_eq {L : ℝ} {p D : Fin 2 → ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) :
    p 0 / segregationPoint L p D 0 + p 1 / segregationPoint L p D 1 = L := by
  rw [segregationPoint_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : 0 < p 0 * D 0 + p 1 * D 1 := by positivity
  field_simp [hL.ne', hD0.ne', hD1.ne', hsum.ne']

private lemma sum_diag_eq {p D uC : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ00 : γ 0 0 = γ 1 1) :
    (∑ i : Fin 2, p i * (D i * Real.log (uC i) + (1 / 2 : ℝ) * γ i i * uC i)) =
      ∑ i : Fin 2, p i * (D i * Real.log (uC i) + (1 / 2 : ℝ) * γ 0 0 * uC i) := by
  simp [Fin.sum_univ_two, hγ00]

/-- Lower bound connecting `stepAvoidanceEnergy` to `localEnergyFunctional`. -/
theorem stepAvoidanceEnergy_le_localEnergyFunctional {L : ℝ} [Fact (0 < L)] {p D uC : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} {S : Fin 2 → Set (PeriodicTorus ![L])} (hγ00 : γ 0 0 = γ 1 1)
    (hγ01 : γ 0 1 = γ 1 0) (hγ12 : 0 ≤ γ 0 1) (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hS0 : MeasurableSet (S 0)) (hS1 : MeasurableSet (S 1))
    (hmass : ∀ i, uC i * setMeasure (S i) = p i) :
    stepAvoidanceEnergy L p D (γ 0 0) (γ 0 1) uC ≤
      localEnergyFunctional D γ (stepProfile uC S) := by
  have hb0 := stepProfile_bounds_of_mass (hmass 0) hp0
  have hb1 := stepProfile_bounds_of_mass (hmass 1) hp1
  have hfr := (setMeasure_inter_bounds (S₀ := S 0) hS1).1
  have hs0 : setMeasure (S 0) = p 0 / uC 0 := (eq_div_iff hb0.2.2.1.ne').mpr (by linarith [hmass 0])
  have hs1 : setMeasure (S 1) = p 1 / uC 1 := (eq_div_iff hb1.2.2.1.ne').mpr (by linarith [hmass 1])
  rw [hs0, hs1] at hfr
  rw [localEnergyFunctional_stepProfile D p uC γ hγ01 hS0 hS1 hmass, sum_diag_eq hγ00,
    stepAvoidanceEnergy_def]
  have hnn := mul_nonneg (mul_nonneg hγ12 hb0.2.2.1.le) hb1.2.2.1.le
  have hs01 : 0 ≤ setMeasure (S 0 ∩ S 1) := by rw [setMeasure_def]; exact measureReal_nonneg
  gcongr; split_ifs <;> [exact mul_nonneg hnn hs01;
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hfr) hnn]

private lemma stepProfile_exists_with_overlap {L : ℝ} [hL : Fact (0 < L)] {p D uC : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} {ov : ℝ} (hγ00 : γ 0 0 = γ 1 1) (hγ01 : γ 0 1 = γ 1 0)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hu : uC ∈ admissibleHeights L p)
    (hex : ∃ S₀ S₁ : Set (PeriodicTorus ![L]), MeasurableSet S₀ ∧ MeasurableSet S₁ ∧
      setMeasure S₀ = p 0 / uC 0 ∧ setMeasure S₁ = p 1 / uC 1 ∧ setMeasure (S₀ ∩ S₁) = ov) :
    ∃ S : Fin 2 → Set (PeriodicTorus ![L]), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, speciesMass (stepProfile uC S) i = p i) ∧ localEnergyFunctional D γ (stepProfile uC S) =
        (∑ i : Fin 2, p i * (D i * Real.log (uC i) + (1 / 2 : ℝ) * γ 0 0 * uC i)) +
          γ 0 1 * uC 0 * uC 1 * ov := by
  have hb := admissible_bounds hL.out hp0 hp1 hu
  obtain ⟨S₀, S₁, hS0, hS1, hm0, hm1, hinter⟩ := hex
  let S : Fin 2 → Set (PeriodicTorus ![L]) := ![S₀, S₁]
  have hS : ∀ i, MeasurableSet (S i) := fun i ↦ by fin_cases i <;> assumption
  have hmass : ∀ i, uC i * setMeasure (S i) = p i := fun i ↦ by fin_cases i <;> [
    (change uC 0 * setMeasure S₀ = p 0; rw [hm0]; field_simp [(hb 0).2.1.ne']);
    (change uC 1 * setMeasure S₁ = p 1; rw [hm1]; field_simp [(hb 1).2.1.ne'])]
  refine ⟨S, hS, fun i ↦ (speciesMass_stepProfile uC (hS i)).trans (hmass i), ?_⟩
  rw [localEnergyFunctional_stepProfile D p uC γ hγ01 (hS 0) (hS 1) hmass, sum_diag_eq hγ00]
  change _ + γ 0 1 * uC 0 * uC 1 * setMeasure (S₀ ∩ S₁) = _; rw [hinter]

/-- Attainment of `stepAvoidanceEnergy` by an explicit measurable `stepProfile`. -/
theorem exists_stepProfile_eq_stepAvoidanceEnergy {L : ℝ} [hL : Fact (0 < L)] {p D uC : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hγ00 : γ 0 0 = γ 1 1) (hγ01 : γ 0 1 = γ 1 0) (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hu : uC ∈ admissibleHeights L p) :
    ∃ S : Fin 2 → Set (PeriodicTorus ![L]), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, speciesMass (stepProfile uC S) i = p i) ∧
      localEnergyFunctional D γ (stepProfile uC S) =
        stepAvoidanceEnergy L p D (γ 0 0) (γ 0 1) uC := by
  have hb := admissible_bounds hL.out hp0 hp1 hu
  obtain ⟨S, hS, hm, hE⟩ := stepProfile_exists_with_overlap (D := D) hγ00 hγ01 hp0 hp1 hu
    (exists_sets_minimal_overlap ⟨(hb 0).2.2.1.le, (hb 0).2.2.2⟩ ⟨(hb 1).2.2.1.le, (hb 1).2.2.2⟩)
  refine ⟨S, hS, hm, hE.trans ?_⟩; rw [stepAvoidanceEnergy_def]; congr 1; split_ifs with hle
  · rw [max_eq_left (by linarith), mul_zero]
  · rw [max_eq_right (by linarith)]

private lemma log_lt_sub_one_of_pos_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    Real.log x < x - 1 :=
  lt_of_le_of_ne (Real.log_le_sub_one_of_pos hx) fun heq ↦ hne <| by
    have hexp : Real.exp (x - 1) = x := by rw [← heq, Real.exp_log hx]
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]

private lemma log_one_add_ge_div {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) :
    x / (1 + c) ≤ Real.log (1 + x) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [(show 1 + x ≠ 0 by linarith)]; ring
  linarith [div_le_div_of_nonneg_left hx (show 0 < 1 + x by linarith) (by linarith : 1 + x ≤ 1 + c)]

private lemma log_midpoint_strict_concave {x δ : ℝ} (hδ : 0 < δ) (hδx : δ < x) :
    Real.log (x + δ) + Real.log (x - δ) < 2 * Real.log x := by
  rw [← Real.log_mul (by linarith) (by linarith),
    show 2 * Real.log x = Real.log (x ^ 2) by rw [Real.log_pow]; ring]
  exact Real.log_lt_log (mul_pos (by linarith) (by linarith)) (by nlinarith)

private lemma not_isLocalMinOn_of_path {f : (Fin 2 → ℝ) → ℝ} {S : Set (Fin 2 → ℝ)} {u : Fin 2 → ℝ}
    (path : ℝ → Fin 2 → ℝ) (h0 : path 0 = u) (hcont : ContinuousAt path 0)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ S)
    (hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (path t) < f u) : ¬ IsLocalMinOn f S u := fun hmin ↦ by
  have htend : Tendsto path (𝓝[>] 0) (𝓝[S] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨(h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds, hmem⟩
  obtain ⟨_, h1, h2⟩ := ((htend.eventually hmin).and hlt).exists; exact not_lt_of_ge h1 h2

private lemma not_isLocalMinOn_log_affine {f : (Fin 2 → ℝ) → ℝ} {S : Set (Fin 2 → ℝ)}
    {u : Fin 2 → ℝ} (path : ℝ → Fin 2 → ℝ) {c x : ℝ} {g : ℝ → ℝ} (hc : 0 < c) (hx : 0 < x)
    (h0 : path 0 = u) (hcont : ContinuousAt path 0)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ S ∧ path (-t) ∈ S)
    (hg : ∀ t, g t + g (-t) = 2 * g 0)
    (hloc : ∀ᶠ t in 𝓝 (0 : ℝ), f (path t) = c * Real.log (x + t) + g t) :
    ¬ IsLocalMinOn f S u := fun hmin ↦ by
  have h0_eq : f u = c * Real.log x + g 0 := by simpa [h0] using hloc.self_of_nhds
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto (0 : ℝ)
  have hp : Tendsto path (𝓝[>] 0) (𝓝[S] u) := tendsto_nhdsWithin_iff.mpr
    ⟨(h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds, hmem.mono fun _ h ↦ h.1⟩
  have hm : Tendsto (fun t ↦ path (-t)) (𝓝[>] 0) (𝓝[S] u) := tendsto_nhdsWithin_iff.mpr
    ⟨((h0 ▸ hcont.tendsto).comp hneg).mono_left nhdsWithin_le_nhds, hmem.mono fun _ h ↦ h.2⟩
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (path t) + f (path (-t)) < 2 * f u := by
    filter_upwards [eventually_nhdsWithin_of_forall fun _ ht ↦ ht,
      nhdsWithin_le_nhds (Iio_mem_nhds hx), nhdsWithin_le_nhds hloc,
      (hneg.eventually hloc).filter_mono nhdsWithin_le_nhds] with t ht0 htx hP hM
    rw [hP, hM, h0_eq, show x + -t = x - t by ring]
    linarith [hg t, mul_lt_mul_of_pos_left (log_midpoint_strict_concave ht0 htx) hc]
  obtain ⟨_, ⟨h1, h2⟩, h3⟩ := (((hp.eventually hmin).and (hm.eventually hmin)).and hlt).exists
  linarith

private lemma not_isLocalMinOn_coord0_concave {f : (Fin 2 → ℝ) → ℝ} {L : ℝ} {p u : Fin 2 → ℝ}
    {c : ℝ} {g : ℝ → ℝ} (hc : 0 < c) (hp0 : 0 < p 0) (hL : 0 < L) (hgt0 : p 0 / L < u 0)
    (hu : u ∈ admissibleHeights L p) (hg : ∀ t, g t + g (-t) = 2 * g 0)
    (hloc : ∀ᶠ t in 𝓝 (0 : ℝ), f ![u 0 + t, u 1] = c * Real.log (u 0 + t) + g t) :
    ¬ IsLocalMinOn f (admissibleHeights L p) u :=
  not_isLocalMinOn_log_affine (fun t ↦ ![u 0 + t, u 1]) hc ((div_pos hp0 hL).trans hgt0)
    (by ext i; fin_cases i <;> simp) (continuousAt_pi.mpr fun i ↦ by fin_cases i <;> fun_prop)
    (((eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hgt0)))).mono fun t ⟨ht0, htu⟩ ↦ by
        have ht0' : 0 < t := ht0
        exact ⟨⟨by simp; linarith [hu.1], hu.2⟩, ⟨by simp; linarith, hu.2⟩⟩) hg hloc

private lemma isLocalMinOn_swap_admissible {f g : (Fin 2 → ℝ) → ℝ} {L : ℝ} {p u : Fin 2 → ℝ}
    (hfg : ∀ v : Fin 2 → ℝ, g v = f ![v 1, v 0])
    (hmin : IsLocalMinOn f (admissibleHeights L p) u) :
    IsLocalMinOn g (admissibleHeights L ![p 1, p 0]) ![u 1, u 0] := by
  have hsw : (![![u 1, u 0] 1, ![u 1, u 0] 0] : Fin 2 → ℝ) = u := by ext i; fin_cases i <;> rfl
  have hcont : Continuous (fun v : Fin 2 → ℝ ↦ ![v 1, v 0]) :=
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hmem : ∀ᶠ v in 𝓝[admissibleHeights L ![p 1, p 0]] ![u 1, u 0],
      ![v 1, v 0] ∈ admissibleHeights L p :=
    eventually_nhdsWithin_of_forall fun _ hv ↦ ⟨hv.2, hv.1⟩
  exact ((tendsto_nhdsWithin_iff.mpr ⟨(hsw ▸ hcont.continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds, hmem⟩).eventually hmin).mono fun v hv ↦ by rw [hfg, hfg, hsw]; exact hv

private lemma isLocalMinOn_homogeneousPoint_of_rel {f : (Fin 2 → ℝ) → ℝ} {L c : ℝ} {p : Fin 2 → ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hc : 0 < c)
    (hbd : ∀ α β, 0 ≤ α → α < c → 0 ≤ β → β < c →
      f (homogeneousPoint L p) ≤ f ![p 0 / L * (1 + α), p 1 / L * (1 + β)]) :
    IsLocalMinOn f (admissibleHeights L p) (homogeneousPoint L p) := by
  have hr0 := div_pos hp0 hL; have hr1 := div_pos hp1 hL
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [(continuous_apply 0).continuousAt.eventually
      (Iio_mem_nhds (by simp [homogeneousPoint_def]; nlinarith :
        homogeneousPoint L p 0 < p 0 / L * (1 + c))),
    (continuous_apply 1).continuousAt.eventually
      (Iio_mem_nhds (by simp [homogeneousPoint_def]; nlinarith :
        homogeneousPoint L p 1 < p 1 / L * (1 + c)))] with u hu0_lt hu1_lt hu
  set α := (u 0 - p 0 / L) / (p 0 / L); set β := (u 1 - p 1 / L) / (p 1 / L)
  have hu_eq : u = ![p 0 / L * (1 + α), p 1 / L * (1 + β)] := by ext i; fin_cases i <;> [
    (change u 0 = p 0 / L * (1 + α); simp only [α]; field_simp [hL.ne', hp0.ne']; ring);
    (change u 1 = p 1 / L * (1 + β); simp only [β]; field_simp [hL.ne', hp1.ne']; ring)]
  rw [hu_eq]; exact hbd α β (div_nonneg (sub_nonneg.mpr hu.1) hr0.le)
    ((div_lt_iff₀ hr0).mpr (by linarith [Set.mem_Iio.mp hu0_lt]))
    (div_nonneg (sub_nonneg.mpr hu.2) hr1.le)
    ((div_lt_iff₀ hr1).mpr (by linarith [Set.mem_Iio.mp hu1_lt]))

private lemma segregation_log_sub {L : ℝ} {p D u : Fin 2 → ℝ} (hL : 0 < L) (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    (p 0 * D 0 * Real.log (segregationPoint L p D 0) +
        p 1 * D 1 * Real.log (segregationPoint L p D 1)) -
      (p 0 * D 0 * Real.log (u 0) + p 1 * D 1 * Real.log (u 1)) -
      ((p 0 * D 0 + p 1 * D 1) / L) * (p 0 / u 0 + p 1 / u 1 - L) =
      p 0 * D 0 * (Real.log (segregationPoint L p D 0 / u 0) -
        (segregationPoint L p D 0 / u 0 - 1)) +
      p 1 * D 1 * (Real.log (segregationPoint L p D 1 / u 1) -
        (segregationPoint L p D 1 / u 1 - 1)) := by
  have hlin : p 0 * D 0 * (segregationPoint L p D 0 / u 0 - 1) +
      p 1 * D 1 * (segregationPoint L p D 1 / u 1 - 1) =
      ((p 0 * D 0 + p 1 * D 1) / L) * (p 0 / u 0 + p 1 / u 1 - L) := by
    simp only [segregationPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hL.ne', hD0.ne', hD1.ne', hu0.ne', hu1.ne']; ring
  have hM0 : 0 < segregationPoint L p D 0 := div_pos (by positivity) (mul_pos hD0 hL)
  have hM1 : 0 < segregationPoint L p D 1 := div_pos (by positivity) (mul_pos hD1 hL)
  rw [← hlin, Real.log_div hM0.ne' hu0.ne', Real.log_div hM1.ne' hu1.ne']; ring

private lemma segregation_log_diff_le {L : ℝ} {p D u : Fin 2 → ℝ} (hL : 0 < L) (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    (p 0 * D 0 * Real.log (segregationPoint L p D 0) +
        p 1 * D 1 * Real.log (segregationPoint L p D 1)) -
      (p 0 * D 0 * Real.log (u 0) + p 1 * D 1 * Real.log (u 1)) ≤
      ((p 0 * D 0 + p 1 * D 1) / L) * (p 0 / u 0 + p 1 / u 1 - L) := by
  have hM0 : 0 < segregationPoint L p D 0 := div_pos (by positivity) (mul_pos hD0 hL)
  have hM1 : 0 < segregationPoint L p D 1 := div_pos (by positivity) (mul_pos hD1 hL)
  have h0 := sub_nonpos.mpr (Real.log_le_sub_one_of_pos (div_pos hM0 hu0))
  have h1 := sub_nonpos.mpr (Real.log_le_sub_one_of_pos (div_pos hM1 hu1))
  linarith [segregation_log_sub hL hp0 hp1 hD0 hD1 hu0 hu1,
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hp0 hD0).le h0,
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hp1 hD1).le h1]

/-- On $p_1 / u_1 + p_2 / u_2 \le L$ with $\gamma_{11} = 0$, `segregationPoint L p D` is the
unique strict global minimum of `stepAvoidanceEnergy`. -/
theorem stepAvoidanceEnergy_segregationPoint_lt_of_disjoint {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hu : u ∈ admissibleHeights L p) (hdisj : p 0 / u 0 + p 1 / u 1 ≤ L)
    (hne : u ≠ segregationPoint L p D) :
    stepAvoidanceEnergy L p D 0 γ₁₂ (segregationPoint L p D) <
      stepAvoidanceEnergy L p D 0 γ₁₂ u := by
  by_contra! hge; apply hne; have hb := admissible_bounds hL hp0 hp1 hu
  rw [stepAvoidance0_of_le (segregationPoint_sum_inv_eq hL hp0 hp1 hD0 hD1).le,
    stepAvoidance0_of_le hdisj] at hge
  have hsub := segregation_log_sub hL hp0 hp1 hD0 hD1 (hb 0).2.1 (hb 1).2.1
  have hr0 : 0 < segregationPoint L p D 0 / u 0 :=
    div_pos (div_pos (by positivity) (mul_pos hD0 hL)) (hb 0).2.1
  have hr1 : 0 < segregationPoint L p D 1 / u 1 :=
    div_pos (div_pos (by positivity) (mul_pos hD1 hL)) (hb 1).2.1
  have hnp : ((p 0 * D 0 + p 1 * D 1) / L) * (p 0 / u 0 + p 1 / u 1 - L) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hl0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp0 hD0).le
    (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hr0))
  have hl1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp1 hD1).le
    (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hr1))
  ext i; fin_cases i <;> [exact ((div_eq_one_iff_eq (hb 0).2.1.ne').mp (by
      by_contra h0; linarith [mul_lt_mul_of_pos_left
        (log_lt_sub_one_of_pos_ne_one hr0 h0) (mul_pos hp0 hD0)])).symm;
    exact ((div_eq_one_iff_eq (hb 1).2.1.ne').mp (by
      by_contra h1; linarith [mul_lt_mul_of_pos_left
        (log_lt_sub_one_of_pos_ne_one hr1 h1) (mul_pos hp1 hD1)])).symm]

/-- No local minimum of `stepAvoidanceEnergy` exists in $p_1 / u_1 + p_2 / u_2 < L$. -/
theorem not_isLocalMinOn_stepAvoidanceEnergy_of_lt {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₁ γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hu : u ∈ admissibleHeights L p)
    (hlt : p 0 / u 0 + p 1 / u 1 < L) :
    ¬ IsLocalMinOn (stepAvoidanceEnergy L p D γ₁₁ γ₁₂) (admissibleHeights L p) u := by
  have hb := admissible_bounds hL hp0 hp1 hu
  have hgt0 := (div_lt_iff₀ hL).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ (hb 0).2.1).mp
      (lt_of_lt_of_le (by linarith [(hb 1).2.2.1]) hlt.le))
  refine not_isLocalMinOn_coord0_concave (c := p 0 * D 0)
    (g := fun t ↦ p 0 * ((1 / 2 : ℝ) * γ₁₁ * (u 0 + t)) +
      p 1 * (D 1 * Real.log (u 1) + (1 / 2 : ℝ) * γ₁₁ * u 1))
    (mul_pos hp0 hD0) hp0 hL hgt0 hu (by intro _; ring) ?_
  filter_upwards [((continuousAt_const.div (continuousAt_const.add continuousAt_id)
    (by simpa using (hb 0).2.1.ne')).add continuousAt_const).eventually
    (Iio_mem_nhds (by simpa using hlt))] with t ht
  rw [stepAvoidanceEnergy_def, ite_eq_left_iff.mpr fun hc ↦ absurd (by simpa using ht.le) hc]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma not_coord0_gt_of_isLocalMinOn_gt {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₁ γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hu : u ∈ admissibleHeights L p)
    (hgt : L < p 0 / u 0 + p 1 / u 1)
    (hmin : IsLocalMinOn (stepAvoidanceEnergy L p D γ₁₁ γ₁₂) (admissibleHeights L p) u) :
    ¬ (p 0 / L < u 0) := fun hgt0 ↦ by
  have hb := admissible_bounds hL hp0 hp1 hu
  refine not_isLocalMinOn_coord0_concave (c := p 0 * D 0)
    (g := fun t ↦ p 0 * ((1 / 2 : ℝ) * γ₁₁ * (u 0 + t)) +
      p 1 * (D 1 * Real.log (u 1) + (1 / 2 : ℝ) * γ₁₁ * u 1) +
      γ₁₂ * (p 0 * u 1 + (p 1 - L * u 1) * (u 0 + t)))
    (mul_pos hp0 hD0) hp0 hL hgt0 hu (by intro _; ring) ?_ hmin
  filter_upwards [((continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by simpa using (hb 0).2.1.ne')).add continuousAt_const).eventually
      (Ioi_mem_nhds (by simpa using hgt)),
    (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds (by simpa using (hb 0).2.1))]
    with t ht hpos
  have hpos' : 0 < u 0 + t := hpos
  rw [stepAvoidanceEnergy_def,
    ite_eq_right_iff.mpr fun hc ↦ absurd (by simpa using ht) (not_lt.mpr hc)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hpos'.ne', (hb 1).2.1.ne']; ring

/-- On $p_1 / u_1 + p_2 / u_2 > L$, the only possible local minimum is `homogeneousPoint L p`. -/
theorem eq_homogeneousPoint_of_isLocalMinOn_gt {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₁ γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hu : u ∈ admissibleHeights L p) (hgt : L < p 0 / u 0 + p 1 / u 1)
    (hmin : IsLocalMinOn (stepAvoidanceEnergy L p D γ₁₁ γ₁₂) (admissibleHeights L p) u) :
    u = homogeneousPoint L p := by
  have hnot0 := not_coord0_gt_of_isLocalMinOn_gt hL hp0 hp1 hD0 hu hgt hmin
  have hmin_sw := isLocalMinOn_swap_admissible
    (g := stepAvoidanceEnergy L ![p 1, p 0] ![D 1, D 0] γ₁₁ γ₁₂) (fun v ↦ by
      rw [stepAvoidanceEnergy_def, stepAvoidanceEnergy_def]; split_ifs with h1 h2 h2
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · exact absurd (by simpa [add_comm] using h1) h2
      · exact absurd (by simpa [add_comm] using h2) h1
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring) hmin
  have hnot1 := not_coord0_gt_of_isLocalMinOn_gt hL (p := ![p 1, p 0]) (D := ![D 1, D 0])
    (u := ![u 1, u 0]) hp1 hp0 hD1 ⟨hu.2, hu.1⟩ (by simpa [add_comm] using hgt) hmin_sw
  ext i; fin_cases i <;> [exact le_antisymm (not_lt.mp hnot0) hu.1;
    exact le_antisymm (not_lt.mp hnot1) hu.2]

/-- When $\gamma_{11} = 0$, `homogeneousPoint L p` is a local minimum of `stepAvoidanceEnergy`. -/
theorem isLocalMinOn_stepAvoidanceEnergy_homogeneousPoint {L : ℝ} {p D : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) :
    IsLocalMinOn (stepAvoidanceEnergy L p D 0 γ₁₂) (admissibleHeights L p)
      (homogeneousPoint L p) := by
  let r₀ := p 0 / L; let r₁ := p 1 / L; let P := p 0 * p 1 / L
  have hr0 := div_pos hp0 hL; have hr1 := div_pos hp1 hL; have hP := div_pos (mul_pos hp0 hp1) hL
  set ε : ℝ := min (1 / 2) (p 0 * D 0 / (3 * (|γ₁₂| * P + 1)))
  refine isLocalMinOn_homogeneousPoint_of_rel (c := ε) hL hp0 hp1
    (lt_min (by norm_num) (by positivity)) fun α β hα_nn hα_ε hβ_nn hβ_ε ↦ ?_
  have hH_gt : L < p 0 / homogeneousPoint L p 0 + p 1 / homogeneousPoint L p 1 := by
    rw [homogeneousPoint_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hL.ne', hp0.ne', hp1.ne']; linarith
  have hu_gt : L < p 0 / (r₀ * (1 + α)) + p 1 / (r₁ * (1 + β)) := by
    have h0 : 2 * L / 3 ≤ p 0 / (r₀ * (1 + α)) := (le_div_iff₀ (mul_pos hr0 (by linarith))).mpr
      (by nlinarith [div_mul_cancel₀ (p 0) hL.ne', hα_ε.le.trans (min_le_left _ _)])
    have h1 : 2 * L / 3 ≤ p 1 / (r₁ * (1 + β)) := (le_div_iff₀ (mul_pos hr1 (by linarith))).mpr
      (by nlinarith [div_mul_cancel₀ (p 1) hL.ne', hβ_ε.le.trans (min_le_left _ _)])
    linarith
  rw [stepAvoidance0_of_gt hr0 hr1 hH_gt,
    stepAvoidance0_of_gt (mul_pos hr0 (by linarith)) (mul_pos hr1 (by linarith))
      (by simpa using hu_gt)]; simp only [homogeneousPoint_def, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change p 0 * D 0 * Real.log r₀ + p 1 * D 1 * Real.log r₁ +
      γ₁₂ * (p 0 * r₁ + p 1 * r₀ - L * r₀ * r₁) ≤ _
  rw [Real.log_mul hr0.ne' (by linarith), Real.log_mul hr1.ne' (by linarith)]
  have hl0 := mul_le_mul_of_nonneg_left
    (log_one_add_ge_div hα_nn (hα_ε.le.trans (min_le_left _ _))) (mul_pos hp0 hD0).le
  have hl1 := mul_le_mul_of_nonneg_left (Real.log_nonneg (by linarith : 1 ≤ 1 + β))
    (mul_pos hp1 hD1).le
  have hquad : γ₁₂ * (p 0 * (r₁ * (1 + β)) + p 1 * (r₀ * (1 + α)) -
        L * (r₀ * (1 + α)) * (r₁ * (1 + β))) -
      γ₁₂ * (p 0 * r₁ + p 1 * r₀ - L * r₀ * r₁) = -(γ₁₂ * P) * α * β := by
    dsimp [r₀, r₁, P]; field_simp [hL.ne']; ring
  have habs : |γ₁₂ * P * α * β| ≤ (p 0 * D 0 / 3) * α := by
    have hβ_le : β ≤ p 0 * D 0 / (3 * (|γ₁₂| * P + 1)) := hβ_ε.le.trans (min_le_right _ _)
    have hβ_mul : β * (3 * (|γ₁₂| * P + 1)) ≤ p 0 * D 0 := (le_div_iff₀ (by positivity)).mp hβ_le
    have hγb : |γ₁₂ * P| * β ≤ p 0 * D 0 / 3 := by
      rw [abs_mul, abs_of_pos hP]; nlinarith [abs_nonneg γ₁₂]
    calc |γ₁₂ * P * α * β| = (|γ₁₂ * P| * β) * α := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hβ_nn]; ring
      _ ≤ (p 0 * D 0 / 3) * α := mul_le_mul_of_nonneg_right hγb hα_nn
  dsimp only [r₀, r₁] at hquad ⊢
  have h23 : p 0 * D 0 * (α / (1 + (1 / 2 : ℝ))) = 2 * ((p 0 * D 0 / 3) * α) := by ring
  have hα_pos_term : 0 ≤ (p 0 * D 0 / 3) * α := by positivity
  linarith [hl0, hl1, hquad, (abs_le.mp habs).2, h23, hα_pos_term]

/-- Exact threshold characterization for `segregationPoint L p D` to be a local minimum of
`stepAvoidanceEnergy L p D 0 γ₁₂` on `admissibleHeights L p`. -/
theorem isLocalMinOn_stepAvoidanceEnergy_segregationPoint_iff {L : ℝ} {p D : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) :
    IsLocalMinOn (stepAvoidanceEnergy L p D 0 γ₁₂) (admissibleHeights L p)
      (segregationPoint L p D) ↔ D 0 * D 1 * L / (p 0 * D 0 + p 1 * D 1) < γ₁₂ := by
  let S : ℝ := p 0 * D 0 + p 1 * D 1; have hS : 0 < S := by positivity
  have hMsum := segregationPoint_sum_inv_eq hL hp0 hp1 hD0 hD1; let M := segregationPoint L p D
  have hM0 : 0 < M 0 := div_pos hS (mul_pos hD0 hL)
  have hM1 : 0 < M 1 := div_pos hS (mul_pos hD1 hL)
  have hM01 : M 0 * M 1 = S ^ 2 / (D 0 * D 1 * L ^ 2) := by
    simp only [M, segregationPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one, S]
    field_simp [hL.ne', hD0.ne', hD1.ne']
  constructor
  · intro hmin; by_contra! hle
    let path : ℝ → Fin 2 → ℝ := fun t i ↦ (1 - t) * M i; have hc : Continuous path := by fun_prop
    have hM0_gt : p 0 / L < M 0 :=
      (div_lt_div_iff₀ hL (mul_pos hD0 hL)).mpr (by nlinarith [mul_pos (mul_pos hp1 hD1) hL])
    have hM1_gt : p 1 / L < M 1 :=
      (div_lt_div_iff₀ hL (mul_pos hD1 hL)).mpr (by nlinarith [mul_pos (mul_pos hp0 hD0) hL])
    refine not_isLocalMinOn_of_path (S := admissibleHeights L p) path (by ext i; simp [path, M])
      hc.continuousAt (by
        filter_upwards [nhdsWithin_le_nhds (((continuous_apply 0).comp hc).continuousAt.eventually
            (Ioi_mem_nhds (by simpa [path] using hM0_gt))),
          nhdsWithin_le_nhds (((continuous_apply 1).comp hc).continuousAt.eventually
            (Ioi_mem_nhds (by simpa [path] using hM1_gt)))] with _ h0 h1
        exact ⟨le_of_lt h0, le_of_lt h1⟩) ?_ hmin
    filter_upwards [eventually_nhdsWithin_of_forall fun _ ht ↦ ht,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
    have ht0' : 0 < t := ht0; have ht1' : 0 < 1 - t := sub_pos.mpr ht1
    have hgt : L < p 0 / path t 0 + p 1 / path t 1 := by
      dsimp [path]; rw [mul_comm (1 - t) (M 0), mul_comm (1 - t) (M 1), ← div_div, ← div_div,
        ← add_div, hMsum, lt_div_iff₀ ht1']; nlinarith
    rw [stepAvoidance0_of_gt (mul_pos ht1' hM0) (mul_pos ht1' hM1) hgt,
      stepAvoidance0_of_le hMsum.le]
    dsimp [path]; rw [Real.log_mul ht1'.ne' hM0.ne', Real.log_mul ht1'.ne' hM1.ne']
    have hover : p 0 * ((1 - t) * M 1) + p 1 * ((1 - t) * M 0) -
        L * ((1 - t) * M 0) * ((1 - t) * M 1) = L * (M 0 * M 1) * (1 - t) * t := by
      have hMs : p 0 / M 0 + p 1 / M 1 = L := hMsum
      have := congrArg (· * (M 0 * M 1)) hMs
      field_simp [hM0.ne', hM1.ne'] at this; linear_combination (1 - t) * this
    rw [hover, hM01, show γ₁₂ * (L * (S ^ 2 / (D 0 * D 1 * L ^ 2)) * (1 - t) * t) =
      (γ₁₂ * (S ^ 2 / (D 0 * D 1 * L))) * (1 - t) * t by field_simp [hL.ne']]
    have hγ_le : γ₁₂ * (S ^ 2 / (D 0 * D 1 * L)) ≤ S := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [(le_div_iff₀ hS).mp hle]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_le ht1'.le) ht0'.le
    change _ < p 0 * D 0 * Real.log (M 0) + p 1 * D 1 * Real.log (M 1)
    nlinarith [log_lt_sub_one_of_pos_ne_one ht1' (by linarith), mul_pos hS (sq_pos_of_pos ht0')]
  · intro hγ_gt
    have hc_gt : S / L < γ₁₂ * M 0 * M 1 := by
      rw [mul_assoc, hM01, ← mul_div_assoc, div_lt_div_iff₀ hL (by positivity)]
      nlinarith [(div_lt_iff₀ hS).mp hγ_gt, mul_pos hS hL]
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [((continuousAt_const.mul (continuous_apply 0).continuousAt).mul
      (continuous_apply 1).continuousAt).eventually (Ioi_mem_nhds hc_gt)] with u hγu hu
    by_cases hdisj : p 0 / u 0 + p 1 / u 1 ≤ L
    · exact if heq : u = segregationPoint L p D then heq ▸ le_rfl else
        (stepAvoidanceEnergy_segregationPoint_lt_of_disjoint hL hp0 hp1 hD0 hD1 hu hdisj heq).le
    · push Not at hdisj; have hb := admissible_bounds hL hp0 hp1 hu
      have hγu' : S / L < γ₁₂ * u 0 * u 1 := hγu
      rw [stepAvoidance0_of_le hMsum.le, stepAvoidanceEnergy_def,
        ite_eq_right_iff.mpr fun hc ↦ absurd hdisj (not_lt.mpr hc)]
      simp only [Fin.sum_univ_two, mul_zero, zero_mul, add_zero]
      change p 0 * D 0 * Real.log (M 0) + p 1 * D 1 * Real.log (M 1) ≤ _
      nlinarith [segregation_log_diff_le hL hp0 hp1 hD0 hD1 (hb 0).2.1 (hb 1).2.1,
        mul_le_mul_of_nonneg_right hγu'.le (sub_nonneg.mpr hdisj.le)]

private lemma log_div_combo_le {p u M t : ℝ} (hp : 0 < p) (hu : 0 < u) (hM : 0 < M)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log (p / ((1 - t) * (p / u) + t * (p / M))) ≤
      (1 - t) * Real.log u + t * Real.log M := by
  let s := p / u; let m := p / M; let d := (1 - t) * s + t * m
  have hs := div_pos hp hu; have hm := div_pos hp hM; have hd : 0 < d := by dsimp [d]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs hd))
    (sub_pos.mpr ht1).le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hd)) ht0.le
  rw [Real.log_div hs.ne' hd.ne'] at h1; rw [Real.log_div hm.ne' hd.ne'] at h2
  have h3 : (1 - t) * (s / d - 1) + t * (m / d - 1) = 0 := by
    field_simp [hd.ne']; dsimp [d]; ring
  have hl_lhs : Real.log (p / d) = Real.log p - Real.log d := Real.log_div hp.ne' hd.ne'
  have hl_u : Real.log u = Real.log p - Real.log s := by
    rw [← div_div_cancel₀ hp.ne' (b := u)]; exact Real.log_div hp.ne' hs.ne'
  have hl_M : Real.log M = Real.log p - Real.log m := by
    rw [← div_div_cancel₀ hp.ne' (b := M)]; exact Real.log_div hp.ne' hm.ne'
  change Real.log (p / d) ≤ (1 - t) * Real.log u + t * Real.log M
  rw [hl_lhs, hl_u, hl_M]
  have hring : ((1 - t) * (Real.log p - Real.log s) + t * (Real.log p - Real.log m)) -
      (Real.log p - Real.log d) =
      -((1 - t) * (Real.log s - Real.log d) + t * (Real.log m - Real.log d)) := by ring
  linarith

private lemma eq_segregationPoint_of_isLocalMinOn_boundary {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hu : u ∈ admissibleHeights L p) (heq : p 0 / u 0 + p 1 / u 1 = L)
    (hmin : IsLocalMinOn (stepAvoidanceEnergy L p D 0 γ₁₂) (admissibleHeights L p) u) :
    u = segregationPoint L p D := by
  by_contra hne
  have hltM := stepAvoidanceEnergy_segregationPoint_lt_of_disjoint (γ₁₂ := γ₁₂)
    hL hp0 hp1 hD0 hD1 hu heq.le hne
  let M := segregationPoint L p D; have hMsum := segregationPoint_sum_inv_eq hL hp0 hp1 hD0 hD1
  have hU := admissible_bounds hL hp0 hp1 hu
  have hM := admissible_bounds hL hp0 hp1
    (mem_admissibleHeights_segregationPoint hL hp0 hp1 hD0 hD1)
  let path : ℝ → Fin 2 → ℝ := fun t i ↦ p i / ((1 - t) * (p i / u i) + t * (p i / M i))
  have h01 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  refine not_isLocalMinOn_of_path (S := admissibleHeights L p) path
    (by ext i; dsimp [path]; rw [sub_zero, one_mul, zero_mul, add_zero,
          div_div_cancel₀ (hU i).1.ne'])
    (continuousAt_pi.mpr fun i ↦ continuousAt_const.div (by fun_prop)
      (by dsimp; rw [sub_zero, one_mul, zero_mul, add_zero]; exact (hU i).2.2.1.ne'))
    (h01.mono fun t ⟨_, _⟩ ↦ ⟨div_le_div_of_nonneg_left hp0.le
      (by nlinarith [(hU 0).2.2.1, (hM 0).2.2.1]) (by nlinarith [(hU 0).2.2.2, (hM 0).2.2.2]),
      div_le_div_of_nonneg_left hp1.le (by nlinarith [(hU 1).2.2.1, (hM 1).2.2.1])
      (by nlinarith [(hU 1).2.2.2, (hM 1).2.2.2])⟩) ?_ hmin
  filter_upwards [h01] with t ⟨ht0, ht1⟩
  have hpsum : p 0 / path t 0 + p 1 / path t 1 = L := by
    dsimp [path]; rw [div_div_cancel₀ hp0.ne', div_div_cancel₀ hp1.ne']
    linear_combination (1 - t) * heq + t * hMsum
  rw [stepAvoidance0_of_le hpsum.le, stepAvoidance0_of_le heq.le]
  rw [stepAvoidance0_of_le hMsum.le, stepAvoidance0_of_le heq.le] at hltM
  nlinarith [mul_le_mul_of_nonneg_left
      (log_div_combo_le hp0 (hU 0).2.1 (hM 0).2.1 ht0 ht1) (mul_pos hp0 hD0).le,
    mul_le_mul_of_nonneg_left
      (log_div_combo_le hp1 (hU 1).2.1 (hM 1).2.1 ht0 ht1) (mul_pos hp1 hD1).le]

private lemma eq_hom_or_seg_of_isLocalMinOn {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hu : u ∈ admissibleHeights L p)
    (hmin : IsLocalMinOn (stepAvoidanceEnergy L p D 0 γ₁₂) (admissibleHeights L p) u) :
    u = homogeneousPoint L p ∨ u = segregationPoint L p D := by
  rcases lt_trichotomy (p 0 / u 0 + p 1 / u 1) L with hlt | heq | hgt
  · exact absurd hmin (not_isLocalMinOn_stepAvoidanceEnergy_of_lt hL hp0 hp1 hD0 hu hlt)
  · exact Or.inr (eq_segregationPoint_of_isLocalMinOn_boundary hL hp0 hp1 hD0 hD1 hu heq hmin)
  · exact Or.inl (eq_homogeneousPoint_of_isLocalMinOn_gt hL hp0 hp1 hD0 hD1 hu hgt hmin)

/-- Subcritical classification of local minima of `stepAvoidanceEnergy L p D 0 γ₁₂`. -/
theorem localMinima_stepAvoidanceEnergy_of_lt {L : ℝ} {p D : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hγ : γ₁₂ ≤ D 0 * D 1 * L / (p 0 * D 0 + p 1 * D 1)) (u : Fin 2 → ℝ) :
    u ∈ admissibleHeights L p ∧
      IsLocalMinOn (stepAvoidanceEnergy L p D 0 γ₁₂) (admissibleHeights L p) u ↔
      u = homogeneousPoint L p := by
  refine ⟨fun ⟨hu, hmin⟩ ↦ (eq_hom_or_seg_of_isLocalMinOn hL hp0 hp1 hD0 hD1 hu hmin).resolve_right
    fun hseg ↦ by linarith [(isLocalMinOn_stepAvoidanceEnergy_segregationPoint_iff
      hL hp0 hp1 hD0 hD1).mp (hseg ▸ hmin)],
    fun h ↦ h ▸ ⟨mem_admissibleHeights_homogeneousPoint L p,
      isLocalMinOn_stepAvoidanceEnergy_homogeneousPoint hL hp0 hp1 hD0 hD1⟩⟩

/-- Supercritical classification of local minima of `stepAvoidanceEnergy L p D 0 γ₁₂`. -/
theorem localMinima_stepAvoidanceEnergy_of_gt {L : ℝ} {p D : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hγ : D 0 * D 1 * L / (p 0 * D 0 + p 1 * D 1) < γ₁₂) (u : Fin 2 → ℝ) :
    u ∈ admissibleHeights L p ∧
      IsLocalMinOn (stepAvoidanceEnergy L p D 0 γ₁₂) (admissibleHeights L p) u ↔
      u = homogeneousPoint L p ∨ u = segregationPoint L p D := by
  refine ⟨fun ⟨hu, hmin⟩ ↦ eq_hom_or_seg_of_isLocalMinOn hL hp0 hp1 hD0 hD1 hu hmin, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨mem_admissibleHeights_homogeneousPoint L p,
      isLocalMinOn_stepAvoidanceEnergy_homogeneousPoint hL hp0 hp1 hD0 hD1⟩
  · exact ⟨mem_admissibleHeights_segregationPoint hL hp0 hp1 hD0 hD1,
      (isLocalMinOn_stepAvoidanceEnergy_segregationPoint_iff hL hp0 hp1 hD0 hD1).mpr hγ⟩

/-- Unit-parameter bistability window ($p = D = (1, 1)$, $L = 1$, $1/2 < \gamma_{12} < 1$). -/
theorem unit_avoidance_bistability_window {γ₁₂ : ℝ} (hlo : (1 / 2 : ℝ) < γ₁₂) (hhi : γ₁₂ < 1) :
    IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] 0 γ₁₂) (admissibleHeights 1 ![1, 1])
        ![1, 1] ∧
      IsLocalMinOn (stepAvoidanceEnergy 1 ![1, 1] ![1, 1] 0 γ₁₂) (admissibleHeights 1 ![1, 1])
        ![2, 2] ∧
      dispersionEigenvaluePlus ![1, 1] ![1, 1]
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else γ₁₂) 1 < 0 := by
  have hH : homogeneousPoint 1 ![1, 1] = ![1, 1] := by
    ext i; fin_cases i <;> simp [homogeneousPoint_def]
  have hS : segregationPoint 1 ![1, 1] ![1, 1] = ![2, 2] := by
    ext i; fin_cases i <;> (simp [segregationPoint_def]; norm_num)
  have hminH := isLocalMinOn_stepAvoidanceEnergy_homogeneousPoint (L := 1) (p := ![1, 1])
    (D := ![1, 1]) (γ₁₂ := γ₁₂) zero_lt_one (by simp) (by simp) (by simp) (by simp)
  rw [hH] at hminH
  have hminS := (isLocalMinOn_stepAvoidanceEnergy_segregationPoint_iff (L := 1) (p := ![1, 1])
    (D := ![1, 1]) (γ₁₂ := γ₁₂) zero_lt_one (by simp) (by simp) (by simp) (by simp)).mpr
    (by simp; linarith)
  rw [hS] at hminS
  exact ⟨hminH, hminS, (dispersionEigenvaluePlus_neg_iff_local (D := ![1, 1]) (uBar := ![1, 1])
    (γ := Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else γ₁₂)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).mpr
    (by simpa [abs_of_pos (by linarith : 0 < γ₁₂)] using hhi)⟩

end MutualAvoidance
section MutualAttraction

/-- Reduced step-ansatz energy for mutual attraction ($\gamma_{12} < 0$). -/
def stepAttractionEnergy (p D : Fin 2 → ℝ) (γ₁₁ γ₁₂ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (∑ i : Fin 2, p i * (D i * Real.log (u i) + (1 / 2 : ℝ) * γ₁₁ * u i)) +
    γ₁₂ * min (p 0 * u 1) (p 1 * u 0)
theorem stepAttractionEnergy_def (p D : Fin 2 → ℝ) (γ₁₁ γ₁₂ : ℝ) (u : Fin 2 → ℝ) :
    stepAttractionEnergy p D γ₁₁ γ₁₂ u =
      (∑ i : Fin 2, p i * (D i * Real.log (u i) + (1 / 2 : ℝ) * γ₁₁ * u i)) +
        γ₁₂ * min (p 0 * u 1) (p 1 * u 0) := by rfl

private lemma stepAttraction0_eq (p D : Fin 2 → ℝ) (γ₁₂ : ℝ) (u : Fin 2 → ℝ) :
    stepAttractionEnergy p D 0 γ₁₂ u =
      p 0 * D 0 * Real.log (u 0) + p 1 * D 1 * Real.log (u 1) +
        γ₁₂ * min (p 0 * u 1) (p 1 * u 0) := by
  rw [stepAttractionEnergy_def]; simp only [Fin.sum_univ_two, mul_zero, zero_mul, add_zero]; ring

/-- Lower bound connecting `stepAttractionEnergy` to `localEnergyFunctional`. -/
theorem stepAttractionEnergy_le_localEnergyFunctional {L : ℝ} [Fact (0 < L)] {p D uC : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} {S : Fin 2 → Set (PeriodicTorus ![L])} (hγ00 : γ 0 0 = γ 1 1)
    (hγ01 : γ 0 1 = γ 1 0) (hγ12 : γ 0 1 ≤ 0) (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hS0 : MeasurableSet (S 0)) (hS1 : MeasurableSet (S 1))
    (hmass : ∀ i, uC i * setMeasure (S i) = p i) :
    stepAttractionEnergy p D (γ 0 0) (γ 0 1) uC ≤
      localEnergyFunctional D γ (stepProfile uC S) := by
  have hb0 := stepProfile_bounds_of_mass (hmass 0) hp0
  have hb1 := stepProfile_bounds_of_mass (hmass 1) hp1
  have hmin_eq : uC 0 * uC 1 * min (setMeasure (S 0)) (setMeasure (S 1)) =
      min (p 0 * uC 1) (p 1 * uC 0) := by
    rw [mul_min_of_nonneg _ _ (mul_pos hb0.2.2.1 hb1.2.2.1).le]
    exact congrArg₂ min (by linear_combination uC 1 * hmass 0)
      (by linear_combination uC 0 * hmass 1)
  rw [localEnergyFunctional_stepProfile D p uC γ hγ01 hS0 hS1 hmass, sum_diag_eq hγ00,
    stepAttractionEnergy_def]
  have hprod : uC 0 * uC 1 * setMeasure (S 0 ∩ S 1) ≤ min (p 0 * uC 1) (p 1 * uC 0) := by
    rw [← hmin_eq]; exact mul_le_mul_of_nonneg_left (setMeasure_inter_bounds (S₀ := S 0) hS1).2
      (mul_pos hb0.2.2.1 hb1.2.2.1).le
  linarith [mul_le_mul_of_nonpos_left hprod hγ12]

/-- Attainment of `stepAttractionEnergy` by an explicit nested-support measurable `stepProfile`. -/
theorem exists_stepProfile_eq_stepAttractionEnergy {L : ℝ} [hL : Fact (0 < L)] {p D uC : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hγ00 : γ 0 0 = γ 1 1) (hγ01 : γ 0 1 = γ 1 0) (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hu : uC ∈ admissibleHeights L p) :
    ∃ S : Fin 2 → Set (PeriodicTorus ![L]), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, speciesMass (stepProfile uC S) i = p i) ∧
      localEnergyFunctional D γ (stepProfile uC S) =
        stepAttractionEnergy p D (γ 0 0) (γ 0 1) uC := by
  have hb := admissible_bounds hL.out hp0 hp1 hu
  obtain ⟨S, hS, hm, hE⟩ := stepProfile_exists_with_overlap (D := D) hγ00 hγ01 hp0 hp1 hu
    (exists_sets_maximal_overlap ⟨(hb 0).2.2.1.le, (hb 0).2.2.2⟩ ⟨(hb 1).2.2.1.le, (hb 1).2.2.2⟩)
  refine ⟨S, hS, hm, hE.trans ?_⟩; rw [stepAttractionEnergy_def]; congr 1
  rw [show γ 0 1 * uC 0 * uC 1 * min (p 0 / uC 0) (p 1 / uC 1) =
    γ 0 1 * ((uC 0 * uC 1) * min (p 0 / uC 0) (p 1 / uC 1)) by ring]
  congr 1; rw [mul_min_of_nonneg _ _ (mul_pos (hb 0).2.1 (hb 1).2.1).le]
  exact congrArg₂ min (by field_simp [(hb 0).2.1.ne']) (by field_simp [(hb 1).2.1.ne'])

/-- Unboundedness below ($\mathcal{S}_A^\infty$) of `stepAttractionEnergy` along
$M \mapsto (M / p_2, M / p_1)$ for any $\gamma_{12} < 0$. -/
theorem tendsto_stepAttractionEnergy_atBot {p D : Fin 2 → ℝ} {γ₁₂ : ℝ} (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) (hγ12 : γ₁₂ < 0) :
    Tendsto (fun M : ℝ ↦ stepAttractionEnergy p D 0 γ₁₂ ![M / p 1, M / p 0]) atTop atBot := by
  have hS : 0 < p 0 * D 0 + p 1 * D 1 := by positivity
  set C : ℝ := -(p 0 * D 0 * Real.log (p 1) + p 1 * D 1 * Real.log (p 0))
  set α : ℝ := (-γ₁₂) / (2 * (p 0 * D 0 + p 1 * D 1))
  have hα : 0 < α := div_pos (neg_pos.mpr hγ12) (by positivity)
  refine tendsto_atBot_mono' atTop ?_
    ((Tendsto.const_mul_atTop_of_neg (by linarith : γ₁₂ / 2 < 0) tendsto_id).atBot_add
      (tendsto_const_nhds (x := C - (p 0 * D 0 + p 1 * D 1) * (Real.log α + 1))))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [stepAttraction0_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hp1.ne', min_self]
  rw [Real.log_div hM.ne' hp1.ne', Real.log_div hM.ne' hp0.ne']
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hα hM); rw [Real.log_mul hα.ne' hM.ne'] at h1
  have hαS : (p 0 * D 0 + p 1 * D 1) * α = -γ₁₂ / 2 := by dsimp [α]; field_simp [hS.ne']
  dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left h1 hS.le]

/-- Genuine nested-support `stepProfile` densities on `PeriodicTorus ![L]` realizing
`localEnergyFunctional → -∞` ($\mathcal{S}_A^\infty$) when $\gamma_{11} = \gamma_{22} = 0$. -/
theorem exists_stepProfile_tendsto_localEnergyFunctional_atBot {L : ℝ} [hL : Fact (0 < L)]
    {p D : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ} (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hD0 : 0 < D 0) (hD1 : 0 < D 1) (hγ00 : γ 0 0 = 0) (hγ11 : γ 1 1 = 0) (hγ01 : γ 0 1 = γ 1 0)
    (hγ12 : γ 0 1 < 0) :
    ∃ (uC : ℝ → Fin 2 → ℝ) (S : ℝ → Fin 2 → Set (PeriodicTorus ![L])),
      (∀ M ≥ p 0 * p 1 / L + 1, (∀ i, MeasurableSet (S M i)) ∧
        (∀ i, speciesMass (stepProfile (uC M) (S M)) i = p i)) ∧
      Tendsto (fun M : ℝ ↦ localEnergyFunctional D γ (stepProfile (uC M) (S M))) atTop atBot := by
  let uC : ℝ → Fin 2 → ℝ := fun M ↦ ![M / p 1, M / p 0]
  have hadm : ∀ {M}, p 0 * p 1 / L + 1 ≤ M → uC M ∈ admissibleHeights L p := fun {M} hM ↦ by
    have hle := (div_le_iff₀ hL.out).mp (by linarith : p 0 * p 1 / L ≤ M)
    exact ⟨(div_le_div_iff₀ hL.out hp1).mpr (by linarith),
      (div_le_div_iff₀ hL.out hp0).mpr (by linarith)⟩
  have hex : ∀ M, p 0 * p 1 / L + 1 ≤ M → ∃ S : Fin 2 → Set (PeriodicTorus ![L]),
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, speciesMass (stepProfile (uC M) S) i = p i) ∧
      localEnergyFunctional D γ (stepProfile (uC M) S) =
        stepAttractionEnergy p D 0 (γ 0 1) (uC M) := fun M hM ↦ by
    simpa [hγ00] using exists_stepProfile_eq_stepAttractionEnergy (D := D) (γ := γ)
      (hγ00.trans hγ11.symm) hγ01 hp0 hp1 (hadm hM)
  let S : ℝ → Fin 2 → Set (PeriodicTorus ![L]) := fun M ↦
    if hM : p 0 * p 1 / L + 1 ≤ M then (hex M hM).choose else fun _ ↦ ∅
  refine ⟨uC, S, fun M hM ↦ ?_, (tendsto_stepAttractionEnergy_atBot hp0 hp1 hD0 hD1 hγ12).congr' ?_⟩
  · simp only [S, hM, ↓reduceDIte]; exact ⟨(hex M hM).choose_spec.1, (hex M hM).choose_spec.2.1⟩
  · filter_upwards [eventually_ge_atTop (p 0 * p 1 / L + 1)] with M hM
    simp only [S, hM, ↓reduceDIte]; exact (hex M hM).choose_spec.2.2.symm

private lemma not_isLocalMinOn_stepAttractionEnergy_of_lt {L : ℝ} {p D u : Fin 2 → ℝ} {γ₁₁ γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hu : u ∈ admissibleHeights L p)
    (hlt : p 0 * u 1 < p 1 * u 0) :
    ¬ IsLocalMinOn (stepAttractionEnergy p D γ₁₁ γ₁₂) (admissibleHeights L p) u := by
  have hmul : p 1 * (p 0 / L) < p 1 * u 0 := calc
    p 1 * (p 0 / L) = p 0 * (p 1 / L) := by ring
    _ ≤ p 0 * u 1 := mul_le_mul_of_nonneg_left hu.2 hp0.le
    _ < p 1 * u 0 := hlt
  have hgt0 : p 0 / L < u 0 := lt_of_mul_lt_mul_left hmul hp1.le
  refine not_isLocalMinOn_coord0_concave (c := p 0 * D 0)
    (g := fun t ↦ p 0 * ((1 / 2 : ℝ) * γ₁₁ * (u 0 + t)) +
      p 1 * (D 1 * Real.log (u 1) + (1 / 2 : ℝ) * γ₁₁ * u 1) + γ₁₂ * (p 0 * u 1))
    (mul_pos hp0 hD0) hp0 hL hgt0 hu (by intro _; ring) ?_
  filter_upwards [(continuousAt_const.mul (continuousAt_const.add continuousAt_id)).eventually
    (Ioi_mem_nhds (by simpa using hlt))] with t ht
  have ht' : p 0 * u 1 ≤ p 1 * (u 0 + t) := by dsimp at ht; linarith
  rw [stepAttractionEnergy_def]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, min_eq_left ht']; ring

/-- Exhaustiveness for mutual attraction: every local minimum of `stepAttractionEnergy` in
`admissibleHeights L p` is `homogeneousPoint L p`. -/
theorem eq_homogeneousPoint_of_isLocalMinOn_stepAttractionEnergy {L : ℝ} {p D u : Fin 2 → ℝ}
    {γ₁₁ γ₁₂ : ℝ} (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hu : u ∈ admissibleHeights L p)
    (hmin : IsLocalMinOn (stepAttractionEnergy p D γ₁₁ γ₁₂) (admissibleHeights L p) u) :
    u = homogeneousPoint L p := by
  have hb := admissible_bounds hL hp0 hp1 hu
  rcases lt_trichotomy (p 0 * u 1) (p 1 * u 0) with hlt | heq | hgt
  · exact absurd hmin (not_isLocalMinOn_stepAttractionEnergy_of_lt hL hp0 hp1 hD0 hu hlt)
  · by_contra hH
    have hgt0 : p 0 / L < u 0 := lt_of_le_of_ne hu.1 fun h0 ↦ hH (by
      ext i; fin_cases i <;> [exact h0.symm;
        (change u 1 = p 1 / L; exact mul_left_cancel₀ hp0.ne' (by rw [heq, ← h0]; ring))])
    have hgt1 : p 1 / L < u 1 := lt_of_mul_lt_mul_left
      (by linarith [show p 1 * (p 0 / L) < p 0 * u 1 from heq ▸ mul_lt_mul_of_pos_left hgt0 hp1,
        show p 1 * (p 0 / L) = p 0 * (p 1 / L) by ring]) hp0.le
    let path : ℝ → Fin 2 → ℝ := fun s i ↦ (1 + s) * u i
    have hneg : Continuous (fun s : ℝ ↦ path (-s)) := by fun_prop
    refine not_isLocalMinOn_log_affine (S := admissibleHeights L p) path
      (c := p 0 * D 0 + p 1 * D 1) (x := 1)
      (g := fun s ↦ p 0 * D 0 * Real.log (u 0) + p 1 * D 1 * Real.log (u 1) +
        (1 + s) * ((1 / 2 : ℝ) * γ₁₁ * (p 0 * u 0 + p 1 * u 1) + γ₁₂ * (p 1 * u 0)))
      (by positivity) one_pos (by ext i; simp [path]) (by fun_prop)
      (by filter_upwards [eventually_nhdsWithin_of_forall fun _ hs ↦ hs,
            nhdsWithin_le_nhds (((continuous_apply 0).comp hneg).continuousAt.eventually
              (Ioi_mem_nhds (by simpa [path] using hgt0))),
            nhdsWithin_le_nhds (((continuous_apply 1).comp hneg).continuousAt.eventually
              (Ioi_mem_nhds (by simpa [path] using hgt1)))] with s hs0 h0 h1
          have hs0' : 0 < s := hs0
          exact ⟨⟨by dsimp [path]; nlinarith [hu.1, (hb 0).2.1],
              by dsimp [path]; nlinarith [hu.2, (hb 1).2.1]⟩, ⟨le_of_lt h0, le_of_lt h1⟩⟩)
      (by intro _; ring) ?_ hmin
    filter_upwards [(continuousAt_const.add continuousAt_id).eventually
      (Ioi_mem_nhds (by simp : (0 : ℝ) < 1 + 0))] with s hs
    have hs' : 0 < 1 + s := hs; rw [stepAttractionEnergy_def]
    simp only [Fin.sum_univ_two, path, show p 0 * ((1 + s) * u 1) = (1 + s) * (p 0 * u 1) by ring,
      show p 1 * ((1 + s) * u 0) = (1 + s) * (p 1 * u 0) by ring, heq, min_self,
      Real.log_mul hs'.ne' (hb 0).2.1.ne', Real.log_mul hs'.ne' (hb 1).2.1.ne']; ring
  · have hmin_sw := isLocalMinOn_swap_admissible
      (g := stepAttractionEnergy ![p 1, p 0] ![D 1, D 0] γ₁₁ γ₁₂) (fun v ↦ by
        simp only [stepAttractionEnergy_def, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, min_comm (p 1 * v 1)]; ring) hmin
    exact absurd hmin_sw (not_isLocalMinOn_stepAttractionEnergy_of_lt hL (p := ![p 1, p 0])
      (D := ![D 1, D 0]) (u := ![u 1, u 0]) hp1 hp0 hD1 ⟨hu.2, hu.1⟩ (by simpa using hgt))

/-- Exact threshold characterization for `homogeneousPoint L p` to be a local minimum of
`stepAttractionEnergy p D 0 γ₁₂` on `admissibleHeights L p` when $\gamma_{12} < 0$. -/
theorem isLocalMinOn_stepAttractionEnergy_homogeneousPoint_iff {L : ℝ} {p D : Fin 2 → ℝ} {γ₁₂ : ℝ}
    (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1)
    (hγ12 : γ₁₂ < 0) :
    IsLocalMinOn (stepAttractionEnergy p D 0 γ₁₂) (admissibleHeights L p) (homogeneousPoint L p) ↔
      -L * (p 0 * D 0 + p 1 * D 1) / (p 0 * p 1) < γ₁₂ := by
  let S : ℝ := p 0 * D 0 + p 1 * D 1; have hS : 0 < S := by positivity
  let P : ℝ := p 0 * p 1 / L; have hP := div_pos (mul_pos hp0 hp1) hL
  have hr0 := div_pos hp0 hL; have hr1 := div_pos hp1 hL
  have hm_ab : ∀ α β : ℝ, min (p 0 * (p 1 / L * (1 + β))) (p 1 * (p 0 / L * (1 + α))) =
      (1 + min α β) * P := fun α β ↦ by
    rw [show p 0 * (p 1 / L * (1 + β)) = (1 + β) * P by dsimp [P]; ring,
      show p 1 * (p 0 / L * (1 + α)) = (1 + α) * P by dsimp [P]; ring,
      ← min_mul_of_nonneg _ _ hP.le, min_comm, ← add_min]
  have hdiff : ∀ α β, -1 < α → -1 < β →
      stepAttractionEnergy p D 0 γ₁₂ ![p 0 / L * (1 + α), p 1 / L * (1 + β)] -
        stepAttractionEnergy p D 0 γ₁₂ (homogeneousPoint L p) =
        p 0 * D 0 * Real.log (1 + α) + p 1 * D 1 * Real.log (1 + β) + γ₁₂ * P * min α β := by
    intro α β hα hβ; rw [stepAttraction0_eq, stepAttraction0_eq, homogeneousPoint_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm_ab α β,
      show min (p 0 * (p 1 / L)) (p 1 * (p 0 / L)) = P by simpa using hm_ab 0 0]
    rw [Real.log_mul hr0.ne' (by linarith : 1 + α ≠ 0),
      Real.log_mul hr1.ne' (by linarith : 1 + β ≠ 0)]; ring
  constructor
  · intro hmin; by_contra! hle
    let path : ℝ → Fin 2 → ℝ := fun t ↦ ![p 0 / L * (1 + t), p 1 / L * (1 + t)]
    refine not_isLocalMinOn_of_path (S := admissibleHeights L p) path
      (by ext i; fin_cases i <;> simp [path, homogeneousPoint_def]) (by fun_prop)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ⟨by simp [path]; nlinarith [Set.mem_Ioi.mp ht],
         by simp [path]; nlinarith [Set.mem_Ioi.mp ht]⟩) ?_ hmin
    filter_upwards [eventually_nhdsWithin_of_forall fun _ ht ↦ ht] with t ht
    have ht' : 0 < t := ht; have hd := hdiff t t (by linarith) (by linarith); rw [min_self] at hd
    have hγP : γ₁₂ * P ≤ -S := by dsimp [P, S]; rw [← mul_div_assoc, div_le_iff₀ hL]; linarith [
      (le_div_iff₀ (mul_pos hp0 hp1)).mp hle]
    nlinarith [log_lt_sub_one_of_pos_ne_one (by linarith : 0 < 1 + t) (by linarith),
      show p 0 * D 0 + p 1 * D 1 = S from rfl]
  · intro hγ_gt
    have hgap : 0 < S + γ₁₂ * P := by
      have h1 := (div_lt_iff₀ (mul_pos hp0 hp1)).mp hγ_gt
      linarith [(lt_div_iff₀ hL).mpr (by linarith : -S * L < γ₁₂ * (p 0 * p 1)),
        show γ₁₂ * P = γ₁₂ * (p 0 * p 1) / L by dsimp [P]; ring]
    have hγP_neg : γ₁₂ * P < 0 := mul_neg_of_neg_of_pos hγ12 hP
    let c : ℝ := (S + γ₁₂ * P) / (-2 * γ₁₂ * P); have hc : 0 < c := div_pos hgap (by linarith)
    refine isLocalMinOn_homogeneousPoint_of_rel (c := c) hL hp0 hp1 hc
      fun α β hα_nn hα_lt hβ_nn hβ_lt ↦ ?_
    have hd := hdiff α β (by linarith) (by linarith)
    let m : ℝ := min α β; have hm_nn : 0 ≤ m := le_min hα_nn hβ_nn
    have h0 := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (min_le_left α β)
      (by linarith)).trans (log_one_add_ge_div hα_nn hα_lt.le)) (mul_pos hp0 hD0).le
    have h1 := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (min_le_right α β)
      (by linarith)).trans (log_one_add_ge_div hβ_nn hβ_lt.le)) (mul_pos hp1 hD1).le
    have hcoef : (-γ₁₂ * P) * (1 + c) ≤ S := by
      have hc_def : c * (-2 * γ₁₂ * P) = S + γ₁₂ * P :=
        div_mul_cancel₀ _ (by linarith : -2 * γ₁₂ * P ≠ 0)
      have heq : (-γ₁₂ * P) * (1 + c) = (S - γ₁₂ * P) / 2 := by linear_combination hc_def / 2
      linarith
    have hm_le := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith)).mpr hcoef) hm_nn
    dsimp [S] at hm_le; nlinarith [show p 0 * D 0 * (m / (1 + c)) + p 1 * D 1 * (m / (1 + c)) =
      ((p 0 * D 0 + p 1 * D 1) / (1 + c)) * m by ring]

/-- Strict AM-GM comparison between the linear-stability and step-ansatz attraction thresholds. -/
theorem am_gm_attraction_threshold_lt {L : ℝ} {p D : Fin 2 → ℝ} (hL : 0 < L) (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) (hD0 : 0 < D 0) (hD1 : 0 < D 1) :
    L * Real.sqrt (D 0 * D 1 / (p 0 * p 1)) < L * (p 0 * D 0 + p 1 * D 1) / (p 0 * p 1) := by
  rw [mul_div_assoc L]; refine mul_lt_mul_of_pos_left ?_ hL; have h1 := mul_pos hp0 hp1
  rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ h1, div_pow, div_mul_eq_mul_div,
    lt_div_iff₀ (pow_pos h1 2)]
  nlinarith [sq_nonneg (p 0 * D 0 - p 1 * D 1), mul_pos (mul_pos hp0 hD0) (mul_pos hp1 hD1)]

/-- Local-limit linear stability implies step-ansatz local minimality of `homogeneousPoint L p`
under mutual attraction ($\gamma_{12} < 0$, $\gamma_{11} = \gamma_{22} = 0$). -/
theorem isLocalMinOn_homogeneousPoint_of_linear_stable {L : ℝ} {p D : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hL : 0 < L) (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hD0 : 0 < D 0)
    (hD1 : 0 < D 1) (hγ00 : γ 0 0 = 0) (hγ11 : γ 1 1 = 0) (hγ01 : γ 0 1 = γ 1 0)
    (hγ12 : γ 0 1 < 0) (hstab : dispersionEigenvaluePlus D (fun i ↦ p i / L) γ 1 < 0) :
    IsLocalMinOn (stepAttractionEnergy p D 0 (γ 0 1)) (admissibleHeights L p)
      (homogeneousPoint L p) := by
  have hlin := (dispersionEigenvaluePlus_neg_iff_local hD0 hD1 (div_pos hp0 hL) (div_pos hp1 hL)
    hγ00 hγ11 hγ01).mp hstab
  rw [abs_of_neg hγ12, show D 0 * D 1 / (p 0 / L * (p 1 / L)) = L ^ 2 * (D 0 * D 1 / (p 0 * p 1))
    by field_simp [hL.ne', hp0.ne', hp1.ne'], Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
    at hlin
  refine (isLocalMinOn_stepAttractionEnergy_homogeneousPoint_iff hL hp0 hp1 hD0 hD1 hγ12).mpr ?_
  linarith [am_gm_attraction_threshold_lt hL hp0 hp1 hD0 hD1,
    show -L * (p 0 * D 0 + p 1 * D 1) / (p 0 * p 1) =
      -(L * (p 0 * D 0 + p 1 * D 1) / (p 0 * p 1)) by ring]

end MutualAttraction
end Papers.arxiv_2206_07398
