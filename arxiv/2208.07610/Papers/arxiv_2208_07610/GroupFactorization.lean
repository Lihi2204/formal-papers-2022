module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.Algebra.ProperAction.Basic

import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Bondar Cross-Section Factorization, Bourbaki Reduction, and Wijsman Representation

This module formalizes the topological and measure-theoretic group-action foundations from
Section 3 and Section 2.2 of Pérez-Ortiz, Lardy, de Heide, and Grünwald (arXiv:2208.07610):

1. **Free actions and relatively left-invariant measures (`ass:summary_topological`)**:
   `Papers.«arxiv-2208.07610».IsFreeAction` and
   `Papers.«arxiv-2208.07610».IsRelativelyLeftInvariantMeasure`,
   together with equivalences between pushforward scaling `μ.map (g • ·) = ((χ g : ℝ≥0∞)⁻¹) • μ`
   and image scaling `μ ((g • ·) '' B) = χ g * μ B`.
2. **Bondar's Borel cross-section factorization (`rmk:factorization`, Bondar 1976)**:
   for a free proper action of a locally compact Polish group `G` on a locally compact Polish
   space `X`, the orbit quotient `Q := MulAction.orbitRel.Quotient G X` is Hausdorff, locally
   compact, second-countable, Polish, and standard Borel; the orbit projection admits a Borel
   cross-section via Kuratowski–Ryll-Nardzewski (`TauCeti.exists_measurable_forall_mem`);
   and Lusin–Suslin yields a bimeasurable `G`-equivariant equivalence
   `Papers.«arxiv-2208.07610».bondarEquiv : X ≃ᵐ G × Q`.
3. **Bourbaki multiplier reduction (`rem:dominated_models_left_invariant`) and product measure
   factorization**:
   using `bondarEquiv`, the measurable multiplier cocycle `φ(x) = χ (bondarEquiv x).1` satisfies
   `φ (g • x) = χ g * φ x` and turns any relatively left-invariant measure `μ` into a mutually
   absolutely continuous left-invariant measure `ν = μ.withDensity (fun x ↦ ((φ x : ℝ≥0∞))⁻¹)`;
   furthermore, every σ-finite left-`G`-invariant measure on `G × Q` factors uniquely as
   `λ.prod β` for a σ-finite measure `β` on `Q`.
4. **Wijsman's representation theorem (`eq:papi_wijsman`)**:
   for invariant densities on `G × Q` with respect to `λ.prod β` (and transported to `X` via
   `bondarEquiv`), the ratio of right-Haar integrals equals the maximal-invariant likelihood ratio.

## Main declarations

* `Papers.«arxiv-2208.07610».IsFreeAction`,
  `Papers.«arxiv-2208.07610».IsRelativelyLeftInvariantMeasure`,
  `Papers.«arxiv-2208.07610».isRelativelyLeftInvariantMeasure_iff_image`.
* `Papers.«arxiv-2208.07610».orbitQuotientLocallyCompactSpace`,
  `Papers.«arxiv-2208.07610».orbitQuotientSecondCountableTopology`,
  `Papers.«arxiv-2208.07610».orbitQuotientPolishSpace`,
  `Papers.«arxiv-2208.07610».orbitQuotientStandardBorelSpace`,
  `Papers.«arxiv-2208.07610».exists_borelCrossSection`,
  `Papers.«arxiv-2208.07610».exists_bondarEquiv`,
  `Papers.«arxiv-2208.07610».bondarEquiv`, `Papers.«arxiv-2208.07610».bondarEquiv_smul`.
* `Papers.«arxiv-2208.07610».bourbakiMultiplier`,
  `Papers.«arxiv-2208.07610».bourbakiMultiplier_smul`,
  `Papers.«arxiv-2208.07610».bourbakiLeftInvariantMeasure`,
  `Papers.«arxiv-2208.07610».smulInvariantMeasure_bourbakiLeftInvariantMeasure`,
  `Papers.«arxiv-2208.07610».bourbakiLeftInvariantMeasure_equiv`,
  `Papers.«arxiv-2208.07610».withDensity_bourbaki_eq`,
  `Papers.«arxiv-2208.07610».exists_prod_factorization_of_smulInvariantMeasure`.
* `Papers.«arxiv-2208.07610».marginalDensity`,
  `Papers.«arxiv-2208.07610».map_snd_withDensity_prod`,
  `Papers.«arxiv-2208.07610».wijsman_representation_prod`,
  `Papers.«arxiv-2208.07610».wijsman_representation`.

## Source correspondence

* `HaarPaper.tex`:
  - `ass:summary_topological`: `IsFreeAction`, `IsRelativelyLeftInvariantMeasure`,
    `isRelativelyLeftInvariantMeasure_iff_image`.
  - `rmk:factorization`: `orbitQuotientLocallyCompactSpace`,
    `orbitQuotientSecondCountableTopology`, `orbitQuotientPolishSpace`,
    `orbitQuotientStandardBorelSpace`, `exists_borelCrossSection`, `exists_bondarEquiv`,
    `bondarEquiv`, `bondarEquiv_smul`.
  - `rem:dominated_models_left_invariant`: `bourbakiMultiplier`, `bourbakiMultiplier_smul`,
    `bourbakiLeftInvariantMeasure`, `smulInvariantMeasure_bourbakiLeftInvariantMeasure`,
    `bourbakiLeftInvariantMeasure_equiv`, `withDensity_bourbaki_eq`,
    `exists_prod_factorization_of_smulInvariantMeasure`.
  - `eq:papi_wijsman`: `marginalDensity`, `map_snd_withDensity_prod`,
    `wijsman_representation_prod`, `wijsman_representation`.

-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2208_07610

/-! ### 1. Free actions and relatively left-invariant measures (`ass:summary_topological`) -/

section BasicDefinitions

/-- A group action of `G` on `X` is free if only the identity element fixes any point of `X`. -/
def IsFreeAction (G X : Type*) [Monoid G] [MulAction G X] : Prop :=
  ∀ g : G, ∀ x : X, g • x = x → g = 1

/-- Definitional unfolding of `IsFreeAction`. -/
lemma isFreeAction_def (G X : Type*) [Monoid G] [MulAction G X] :
    IsFreeAction G X = (∀ g : G, ∀ x : X, g • x = x → g = 1) :=
  rfl

/-- Equivalence characterization of `IsFreeAction`. -/
@[simp, grind =]
lemma isFreeAction_iff (G X : Type*) [Monoid G] [MulAction G X] :
    IsFreeAction G X ↔ ∀ g : G, ∀ x : X, g • x = x → g = 1 :=
  Iff.rfl

/-- Under a free group action, `g₁ • x = g₂ • x` implies `g₁ = g₂`. -/
lemma IsFreeAction.smul_left_injective {G X : Type*} [Group G] [MulAction G X]
    (hfree : IsFreeAction G X) (x : X) : Function.Injective (fun g : G ↦ g • x) := by
  intro g₁ g₂ h
  dsimp only at h
  have h1 : (g₂⁻¹ * g₁) • x = x := by
    rw [mul_smul, h, inv_smul_smul]
  have h2 : g₂⁻¹ * g₁ = 1 := hfree (g₂⁻¹ * g₁) x h1
  exact (inv_mul_eq_one.mp h2).symm

/-- Left translation of any group `G` on itself is free. -/
lemma isFreeAction_self (G : Type*) [Group G] : IsFreeAction G G :=
  fun g x h ↦ by simpa using congrArg (· * x⁻¹) h

/-- A measure `μ` on a `G`-space `X` is relatively left-invariant with multiplier `χ : G →* ℝ≥0`
if pushing `μ` forward by `g • ·` rescales `μ` by `(χ g)⁻¹` (equivalently,
`μ ((g • ·) '' B) = χ g * μ B` for measurable sets `B`). -/
def IsRelativelyLeftInvariantMeasure (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (χ : G →* ℝ≥0) : Prop :=
  ∀ g : G, μ.map (g • ·) = ((χ g : ℝ≥0∞)⁻¹) • μ

/-- Definitional unfolding of `IsRelativelyLeftInvariantMeasure`. -/
lemma isRelativelyLeftInvariantMeasure_def (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (χ : G →* ℝ≥0) :
    IsRelativelyLeftInvariantMeasure G μ χ =
      (∀ g : G, μ.map (g • ·) = ((χ g : ℝ≥0∞)⁻¹) • μ) :=
  rfl

/-- Equivalence characterization of `IsRelativelyLeftInvariantMeasure`. -/
@[simp, grind =]
lemma isRelativelyLeftInvariantMeasure_iff (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (χ : G →* ℝ≥0) :
    IsRelativelyLeftInvariantMeasure G μ χ ↔
      ∀ g : G, μ.map (g • ·) = ((χ g : ℝ≥0∞)⁻¹) • μ :=
  Iff.rfl

/-- Every `G`-multiplier valued in `ℝ≥0` takes strictly positive values on `G`. -/
lemma multiplier_pos {G : Type*} [Group G] (χ : G →* ℝ≥0) (g : G) : 0 < χ g := by
  by_contra h
  have h0 : χ g = 0 := le_antisymm (not_lt.mp h) zero_le
  have h1 : (1 : ℝ≥0) = 0 := by
    calc (1 : ℝ≥0) = χ 1 := (map_one χ).symm
      _ = χ (g * g⁻¹) := by rw [mul_inv_cancel]
      _ = χ g * χ g⁻¹ := map_mul χ g g⁻¹
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

/-- Every `G`-multiplier valued in `ℝ≥0` is nonzero when coerced to `ℝ≥0∞`. -/
lemma multiplier_coe_ne_zero {G : Type*} [Group G] (χ : G →* ℝ≥0) (g : G) :
    (χ g : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (multiplier_pos χ g).ne'

/-- Relative left-invariance of `μ` with multiplier `χ` is equivalent to
`μ ((g • ·) '' B) = χ g * μ B` for all `g : G` and measurable sets `B`. -/
theorem isRelativelyLeftInvariantMeasure_iff_image {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] (μ : Measure X) (χ : G →* ℝ≥0) :
    IsRelativelyLeftInvariantMeasure G μ χ ↔
      ∀ (g : G) (B : Set X), MeasurableSet B → μ ((g • ·) '' B) = (χ g : ℝ≥0∞) * μ B := by
  constructor
  · intro h g B hB
    have hinv : (g • ·) '' B = (g⁻¹ • ·) ⁻¹' B := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [inv_smul_smul] using hy
      · intro hx
        exact ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩
    have hg := congrArg (fun ν : Measure X ↦ ν B) (h g⁻¹)
    rw [Measure.map_apply (measurable_const_smul g⁻¹) hB, smul_apply, smul_eq_mul,
      map_inv, ENNReal.coe_inv (multiplier_pos χ g).ne', inv_inv] at hg
    rw [hinv, hg]
  · intro h g
    ext B hB
    have hpre : (g • ·) ⁻¹' B = (g⁻¹ • ·) '' B := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · intro hx
        exact ⟨g • x, hx, inv_smul_smul g x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [smul_inv_smul] using hy
    rw [Measure.map_apply (measurable_const_smul g) hB, hpre, h g⁻¹ B hB,
      smul_apply, smul_eq_mul, map_inv, ENNReal.coe_inv (multiplier_pos χ g).ne']

/-- Relative left-invariance with the trivial multiplier `1` is equivalent to
`SMulInvariantMeasure G X μ`. -/
lemma isRelativelyLeftInvariantMeasure_one_iff {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] (μ : Measure X) :
    IsRelativelyLeftInvariantMeasure G μ 1 ↔ SMulInvariantMeasure G X μ := by
  constructor
  · intro h
    refine ⟨fun g s hs ↦ ?_⟩
    have hg := congrArg (fun ν : Measure X ↦ ν s) (h g)
    simpa [Measure.map_apply (measurable_const_smul g) hs] using hg
  · intro h g
    ext s hs
    rw [Measure.map_apply (measurable_const_smul g) hs]
    simp [h.measure_preimage_smul g hs]

end BasicDefinitions

/-! ### 2. Bondar's Borel cross-section factorization (`rmk:factorization`) -/

section BondarFactorization

private lemma onePoint_secondCountable (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] :
    SecondCountableTopology (OnePoint Y) := by
  let B₀ : Set (Set Y) := TopologicalSpace.countableBasis Y
  have hB₀_count : B₀.Countable := TopologicalSpace.countable_countableBasis Y
  have hB₀_basis : TopologicalSpace.IsTopologicalBasis B₀ :=
    TopologicalSpace.isBasis_countableBasis Y
  let K : CompactExhaustion Y := CompactExhaustion.choice Y
  let BInf : ℕ → Set (OnePoint Y) := fun n ↦ (((↑) : Y → OnePoint Y) '' K n)ᶜ
  let B : Set (Set (OnePoint Y)) :=
    ((fun U : Set Y ↦ ((↑) : Y → OnePoint Y) '' U) '' B₀) ∪ Set.range BInf
  have hB_count : B.Countable :=
    (hB₀_count.image _).union (countable_range BInf)
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W (⟨U, hUB₀, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (hB₀_basis.isOpen hUB₀)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro z W hzW hW
      induction z using OnePoint.rec with
      | infty =>
        have hK_comp : IsCompact (((↑) : Y → OnePoint Y) ⁻¹' W)ᶜ :=
          (OnePoint.isOpen_iff_of_mem hzW).mp hW |>.2
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hK_comp
        refine ⟨BInf n, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
        intro w hw
        induction w using OnePoint.rec with
        | infty => exact hzW
        | coe y =>
          have hyK : y ∉ K n := fun hy ↦ hw ⟨y, hy, rfl⟩
          have hy_compl : y ∉ (((↑) : Y → OnePoint Y) ⁻¹' W)ᶜ := fun hyc ↦ hyK (hn hyc)
          exact not_not.mp hy_compl
      | coe y =>
        have hW_pre : IsOpen (((↑) : Y → OnePoint Y) ⁻¹' W) := hW.2
        obtain ⟨U, hUB₀, hyU, hUW⟩ := hB₀_basis.isOpen_iff.mp hW_pre y hzW
        refine ⟨((↑) : Y → OnePoint Y) '' U, Or.inl ⟨U, hUB₀, rfl⟩, ⟨y, hyU, rfl⟩, ?_⟩
        rintro _ ⟨y', hy'U, rfl⟩
        exact hUW hy'U
  exact ⟨⟨B, hB_count, hB_basis.eq_generateFrom⟩⟩

private lemma polishSpace_of_lch_secondCountable (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] : PolishSpace Y := by
  have _ : SecondCountableTopology (OnePoint Y) := onePoint_secondCountable Y
  let _ : MetricSpace (OnePoint Y) := TopologicalSpace.metrizableSpaceMetric (OnePoint Y)
  have _ : PolishSpace (OnePoint Y) := inferInstance
  have hf := OnePoint.isOpenEmbedding_coe (X := Y)
  have _ : PolishSpace (Set.range ((↑) : Y → OnePoint Y)) := hf.isOpen_range.polishSpace
  exact hf.toHomeomorph.isClosedEmbedding.polishSpace

/-- The orbit quotient of a locally compact space under a continuous group action is locally
compact. -/
theorem orbitQuotientLocallyCompactSpace {G X : Type*} [Group G] [TopologicalSpace X]
    [LocallyCompactSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    LocallyCompactSpace (MulAction.orbitRel.Quotient G X) :=
  (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).locallyCompactSpace

/-- The orbit quotient of a second-countable space under a continuous group action is
second-countable. -/
theorem orbitQuotientSecondCountableTopology {G X : Type*} [Group G] [TopologicalSpace X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X] :
    SecondCountableTopology (MulAction.orbitRel.Quotient G X) :=
  ContinuousConstSMul.secondCountableTopology

/-- The orbit quotient of a locally compact Polish space under a proper group action is a Polish
space. -/
theorem orbitQuotientPolishSpace {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MulAction G X] [ProperSMul G X] :
    PolishSpace (MulAction.orbitRel.Quotient G X) := by
  have _ : LocallyCompactSpace (MulAction.orbitRel.Quotient G X) :=
    orbitQuotientLocallyCompactSpace (G := G) (X := X)
  have _ : SecondCountableTopology (MulAction.orbitRel.Quotient G X) :=
    orbitQuotientSecondCountableTopology (G := G) (X := X)
  exact polishSpace_of_lch_secondCountable _

/-- Equipping the orbit quotient `X / G` with its Borel σ-algebra gives a standard Borel space. -/
theorem orbitQuotientStandardBorelSpace {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MulAction G X] [ProperSMul G X] :
    let _ : MeasurableSpace (MulAction.orbitRel.Quotient G X) := borel _
    StandardBorelSpace (MulAction.orbitRel.Quotient G X) := by
  let _ : MeasurableSpace (MulAction.orbitRel.Quotient G X) := borel _
  have _ : BorelSpace (MulAction.orbitRel.Quotient G X) := ⟨rfl⟩
  have _ : PolishSpace (MulAction.orbitRel.Quotient G X) :=
    orbitQuotientPolishSpace (G := G) (X := X)
  infer_instance

/-- Existence of a Borel-measurable cross-section `σ : X / G → X` of the orbit quotient map
`Quotient.mk (MulAction.orbitRel G X)` for a proper action on a Polish space, proved via
Kuratowski–Ryll-Nardzewski measurable selection (`TauCeti.exists_measurable_forall_mem`). -/
theorem exists_borelCrossSection {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] :
    let _ : MeasurableSpace (MulAction.orbitRel.Quotient G X) := borel _
    ∃ σ : MulAction.orbitRel.Quotient G X → X,
      Measurable σ ∧ ∀ q, Quotient.mk (MulAction.orbitRel G X) (σ q) = q := by
  let _ : MeasurableSpace (MulAction.orbitRel.Quotient G X) := borel _
  have _ : BorelSpace (MulAction.orbitRel.Quotient G X) := ⟨rfl⟩
  have hopen : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) :=
    MulAction.isOpenQuotientMap_quotientMk
  let Φ : MulAction.orbitRel.Quotient G X → Set X :=
    fun q ↦ Quotient.mk (MulAction.orbitRel G X) ⁻¹' {q}
  have hclosed : ∀ q, IsClosed (Φ q) := fun q ↦ by
    obtain ⟨x, rfl⟩ := hopen.surjective q
    have hEq : Φ (Quotient.mk (MulAction.orbitRel G X) x) = MulAction.orbit G x := by
      ext y
      simp only [Φ, mem_preimage, mem_singleton_iff, Quotient.eq, MulAction.orbitRel_apply]
    rw [hEq]
    exact ProperSMul.isClosed_orbit x
  have hne : ∀ q, (Φ q).Nonempty := fun q ↦ by
    obtain ⟨x, hx⟩ := hopen.surjective q
    exact ⟨x, hx⟩
  have hmeas : ∀ U, IsOpen U → MeasurableSet {q | (Φ q ∩ U).Nonempty} := fun U hU ↦ by
    have hEq : {q | (Φ q ∩ U).Nonempty} = Quotient.mk (MulAction.orbitRel G X) '' U := by
      ext q
      simp only [Φ, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_preimage, mem_singleton_iff,
        mem_image]
      exact ⟨fun ⟨x, hqx, hxU⟩ ↦ ⟨x, hxU, hqx⟩, fun ⟨x, hxU, hqx⟩ ↦ ⟨x, hqx, hxU⟩⟩
    rw [hEq]
    exact (hopen.isOpenMap U hU).measurableSet
  obtain ⟨σ, hσ_meas, hσ_mem⟩ := TauCeti.exists_measurable_forall_mem hclosed hne hmeas
  exact ⟨σ, hσ_meas, fun q ↦ hσ_mem q⟩

/-- **Bondar's Borel cross-section factorization (`rmk:factorization`, Bondar 1976 Thm 2)**:
for a free proper action of a Polish group `G` on a locally compact Polish space `X`, there is a
bimeasurable `G`-equivariant equivalence `X ≃ᵐ G × (X / G)` (with the Borel σ-algebra on `X / G`)
whose second coordinate is the orbit projection `Quotient.mk`. -/
theorem exists_bondarEquiv {G X : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X) :
    let _ : MeasurableSpace (MulAction.orbitRel.Quotient G X) := borel _
    ∃ e : X ≃ᵐ G × MulAction.orbitRel.Quotient G X,
      (∀ (g : G) (x : X), e (g • x) = (g * (e x).1, (e x).2)) ∧
      (∀ x : X, (e x).2 = Quotient.mk (MulAction.orbitRel G X) x) := by
  let _ : MeasurableSpace (MulAction.orbitRel.Quotient G X) := borel _
  have _ : BorelSpace (MulAction.orbitRel.Quotient G X) := ⟨rfl⟩
  have _ : PolishSpace (MulAction.orbitRel.Quotient G X) :=
    orbitQuotientPolishSpace (G := G) (X := X)
  have _ : StandardBorelSpace (MulAction.orbitRel.Quotient G X) := inferInstance
  have _ : StandardBorelSpace (G × MulAction.orbitRel.Quotient G X) := inferInstance
  obtain ⟨σ, hσ_meas, hσ_sec⟩ := exists_borelCrossSection (G := G) (X := X)
  let ψ : G × MulAction.orbitRel.Quotient G X → X := fun p ↦ p.1 • σ p.2
  have hψ_meas : Measurable ψ :=
    continuous_smul.measurable.comp (measurable_fst.prodMk (hσ_meas.comp measurable_snd))
  have hmk_smul : ∀ (g : G) (y : X),
      Quotient.mk (MulAction.orbitRel G X) (g • y) = Quotient.mk (MulAction.orbitRel G X) y :=
    fun g y ↦ Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit y g))
  have hψ_inj : Function.Injective ψ := by
    intro ⟨g₁, q₁⟩ ⟨g₂, q₂⟩ h
    have hq : q₁ = q₂ := by
      have hmk : Quotient.mk (MulAction.orbitRel G X) (g₁ • σ q₁) =
          Quotient.mk (MulAction.orbitRel G X) (g₂ • σ q₂) := congrArg _ h
      rw [hmk_smul g₁ (σ q₁), hmk_smul g₂ (σ q₂), hσ_sec q₁, hσ_sec q₂] at hmk
      exact hmk
    subst hq
    have hg : g₁ = g₂ := hfree.smul_left_injective (σ q₁) h
    exact Prod.ext hg rfl
  have hψ_surj : Function.Surjective ψ := by
    intro x
    let q := Quotient.mk (MulAction.orbitRel G X) x
    have hrel : MulAction.orbitRel G X x (σ q) :=
      Quotient.exact (hσ_sec q).symm
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hrel
    exact ⟨(g, q), hg⟩
  have hψ_emb : MeasurableEmbedding ψ := hψ_meas.measurableEmbedding hψ_inj
  let e_inv_equiv : (G × MulAction.orbitRel.Quotient G X) ≃ X :=
    Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let e_inv : (G × MulAction.orbitRel.Quotient G X) ≃ᵐ X :=
    { toEquiv := e_inv_equiv
      measurable_toFun := hψ_meas
      measurable_invFun := fun s hs ↦ by
        have hEq : e_inv_equiv.symm ⁻¹' s = ψ '' s := by
          ext x
          simp only [mem_preimage, mem_image]
          constructor
          · intro hx
            refine ⟨e_inv_equiv.symm x, hx, ?_⟩
            exact e_inv_equiv.apply_symm_apply x
          · rintro ⟨p, hp, rfl⟩
            have hleft : e_inv_equiv.symm (ψ p) = p := e_inv_equiv.symm_apply_apply p
            rw [hleft]
            exact hp
        rw [hEq]
        exact hψ_emb.measurableSet_image' hs }
  refine ⟨e_inv.symm, ?_, ?_⟩
  · intro g x
    apply hψ_inj
    have h1 : ψ (e_inv.symm (g • x)) = g • x := e_inv.apply_symm_apply (g • x)
    have h2 : ψ (e_inv.symm x) = x := e_inv.apply_symm_apply x
    rw [h1]
    dsimp only [ψ]
    rw [mul_smul]
    exact congrArg (g • ·) h2.symm
  · intro x
    have hx : ψ (e_inv.symm x) = x := e_inv.apply_symm_apply x
    have hmk : Quotient.mk (MulAction.orbitRel G X) (ψ (e_inv.symm x)) =
        Quotient.mk (MulAction.orbitRel G X) x := congrArg _ hx
    rw [← hmk]
    dsimp only [ψ]
    rw [hmk_smul, hσ_sec]

/-- Extracted Bondar bimeasurable `G`-equivariant equivalence `X ≃ᵐ G × (X / G)` for a free proper
action of a Polish group `G` on a locally compact Polish space `X` (where `X / G` carries its Borel
σ-algebra `borel _`). -/
noncomputable def bondarEquiv {G X : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X) :
    @MeasurableEquiv X (G × MulAction.orbitRel.Quotient G X) _
      (@Prod.instMeasurableSpace G (MulAction.orbitRel.Quotient G X) _ (borel _)) :=
  (exists_bondarEquiv (G := G) (X := X) hfree).choose

/-- Definitional unfolding of `bondarEquiv`. -/
lemma bondarEquiv_def {G X : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X) :
    bondarEquiv hfree = (exists_bondarEquiv (G := G) (X := X) hfree).choose :=
  rfl

/-- `G`-equivariance of `bondarEquiv`:
`bondarEquiv (g • x) = (g * (bondarEquiv x).1, (bondarEquiv x).2)`. -/
@[grind =]
lemma bondarEquiv_smul {G X : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X) (g : G) (x : X) :
    bondarEquiv hfree (g • x) = (g * (bondarEquiv hfree x).1, (bondarEquiv hfree x).2) :=
  (exists_bondarEquiv (G := G) (X := X) hfree).choose_spec.1 g x

/-- The second coordinate of `bondarEquiv hfree x` is the orbit quotient class `Quotient.mk _ x`. -/
@[grind =]
lemma bondarEquiv_snd {G X : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X) (x : X) :
    (bondarEquiv hfree x).2 = Quotient.mk (MulAction.orbitRel G X) x :=
  (exists_bondarEquiv (G := G) (X := X) hfree).choose_spec.2 x

end BondarFactorization

/-! ### 3. Bourbaki reduction (`rem:dominated_models_left_invariant`) and product factorization -/

section BourbakiAndProductFactorization

/-- Given a measurable `G`-equivariant factorization `e : X ≃ᵐ G × Q` and a multiplier
`χ : G →* ℝ≥0`, the Bourbaki multiplier cocycle is `φ(x) = χ ((e x).1)`. -/
def bourbakiMultiplier {G X Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    [MeasurableSpace Q] (e : X ≃ᵐ G × Q) (χ : G →* ℝ≥0) (x : X) : ℝ≥0 :=
  χ (e x).1

/-- Definitional unfolding of `bourbakiMultiplier`. -/
lemma bourbakiMultiplier_def {G X Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    [MeasurableSpace Q] (e : X ≃ᵐ G × Q) (χ : G →* ℝ≥0) (x : X) :
    bourbakiMultiplier e χ x = χ (e x).1 :=
  rfl

/-- Evaluation of `bourbakiMultiplier`. -/
@[simp, grind =]
lemma bourbakiMultiplier_apply {G X Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    [MeasurableSpace Q] (e : X ≃ᵐ G × Q) (χ : G →* ℝ≥0) (x : X) :
    bourbakiMultiplier e χ x = χ (e x).1 :=
  rfl

/-- `bourbakiMultiplier` is strictly positive everywhere. -/
lemma bourbakiMultiplier_pos {G X Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    [MeasurableSpace Q] (e : X ≃ᵐ G × Q) (χ : G →* ℝ≥0) (x : X) :
    0 < bourbakiMultiplier e χ x :=
  multiplier_pos χ (e x).1

/-- `bourbakiMultiplier` satisfies the cocycle identity `φ (g • x) = χ g * φ x`. -/
lemma bourbakiMultiplier_smul {G X Q : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) (he : ∀ (g : G) (x : X), e (g • x) = (g * (e x).1, (e x).2))
    (χ : G →* ℝ≥0) (g : G) (x : X) :
    bourbakiMultiplier e χ (g • x) = χ g * bourbakiMultiplier e χ x := by
  simp [bourbakiMultiplier_apply, he g x]

/-- Measurability of `bourbakiMultiplier` when `χ` is measurable. -/
lemma measurable_bourbakiMultiplier {G X Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) {χ : G →* ℝ≥0} (hχ : Measurable χ) :
    Measurable (bourbakiMultiplier e χ) :=
  hχ.comp (measurable_fst.comp e.measurable)

/-- The left-invariant measure `dν(x) = dμ(x) / φ(x)` constructed from a relatively
left-invariant measure `μ` via the Bourbaki multiplier `φ = bourbakiMultiplier e χ`. -/
noncomputable def bourbakiLeftInvariantMeasure {G X Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) (μ : Measure X) (χ : G →* ℝ≥0) : Measure X :=
  μ.withDensity (fun x ↦ ((bourbakiMultiplier e χ x : ℝ≥0∞))⁻¹)

/-- Definitional unfolding of `bourbakiLeftInvariantMeasure`. -/
lemma bourbakiLeftInvariantMeasure_def {G X Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) (μ : Measure X) (χ : G →* ℝ≥0) :
    bourbakiLeftInvariantMeasure e μ χ =
      μ.withDensity (fun x ↦ ((bourbakiMultiplier e χ x : ℝ≥0∞))⁻¹) :=
  rfl

/-- **Bourbaki multiplier reduction (`rem:dominated_models_left_invariant`)**: if `μ` is
relatively left-invariant with measurable multiplier `χ`, then
`ν = bourbakiLeftInvariantMeasure e μ χ` is left-invariant (`SMulInvariantMeasure G X ν`). -/
theorem smulInvariantMeasure_bourbakiLeftInvariantMeasure {G X Q : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q] [MeasurableConstSMul G X]
    (e : X ≃ᵐ G × Q) (he : ∀ (g : G) (x : X), e (g • x) = (g * (e x).1, (e x).2))
    (μ : Measure X) {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ) :
    SMulInvariantMeasure G X (bourbakiLeftInvariantMeasure e μ χ) := by
  have hφ_meas : Measurable (fun x : X ↦ ((bourbakiMultiplier e χ x : ℝ≥0∞))⁻¹) :=
    (measurable_coe_nnreal_ennreal.comp (measurable_bourbakiMultiplier e hχ)).inv
  refine ⟨fun g s hs ↦ ?_⟩
  rw [bourbakiLeftInvariantMeasure, withDensity_apply _ (hs.preimage (measurable_const_smul g)),
    withDensity_apply _ hs]
  have hmap : Measure.map (g • ·) μ = ((χ g : ℝ≥0∞)⁻¹) • μ := hμ g
  have hlhs : ∫⁻ x in (g • ·) ⁻¹' s, ((bourbakiMultiplier e χ x : ℝ≥0∞))⁻¹ ∂μ =
      ∫⁻ x, s.indicator (fun y ↦ ((bourbakiMultiplier e χ (g⁻¹ • y) : ℝ≥0∞))⁻¹) (g • x) ∂μ := by
    rw [← lintegral_indicator (hs.preimage (measurable_const_smul g))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : g • x ∈ s
    · simp [hx, inv_smul_smul]
    · simp [hx]
  rw [hlhs]
  have hf_meas : Measurable (s.indicator (fun y ↦ ((bourbakiMultiplier e χ (g⁻¹ • y) : ℝ≥0∞))⁻¹)) :=
    (hφ_meas.comp (measurable_const_smul g⁻¹)).indicator hs
  have hφg_meas : Measurable (fun y : X ↦ ((bourbakiMultiplier e χ (g⁻¹ • y) : ℝ≥0∞))⁻¹) :=
    hφ_meas.comp (measurable_const_smul g⁻¹)
  rw [← lintegral_map hf_meas (measurable_const_smul g), hmap, lintegral_smul_measure,
    lintegral_indicator hs, smul_eq_mul, ← lintegral_const_mul _ hφg_meas]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [bourbakiMultiplier_smul e he χ g⁻¹ y, map_inv, ENNReal.coe_mul,
    ENNReal.coe_inv (multiplier_pos χ g).ne',
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top))
      (Or.inl (ENNReal.inv_ne_top.mpr (multiplier_coe_ne_zero χ g))),
    inv_inv, ← mul_assoc, ENNReal.inv_mul_cancel (multiplier_coe_ne_zero χ g) ENNReal.coe_ne_top,
    one_mul]

/-- The Bourbaki left-invariant measure `ν` is mutually absolutely continuous with `μ`. -/
theorem bourbakiLeftInvariantMeasure_equiv {G X Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) (μ : Measure X) {χ : G →* ℝ≥0} (hχ : Measurable χ) :
    bourbakiLeftInvariantMeasure e μ χ ≪ μ ∧ μ ≪ bourbakiLeftInvariantMeasure e μ χ := by
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  have hφ_meas : Measurable (fun x : X ↦ ((bourbakiMultiplier e χ x : ℝ≥0∞))⁻¹) :=
    (measurable_coe_nnreal_ennreal.comp (measurable_bourbakiMultiplier e hχ)).inv
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [bourbakiLeftInvariantMeasure, withDensity_apply _ hs,
    lintegral_eq_zero_iff hφ_meas] at hνs
  have hzero : ∀ᵐ x ∂(μ.restrict s), False := by
    filter_upwards [hνs] with x hx
    exact (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) hx
  simpa [ae_iff, Measure.restrict_apply_univ] using hzero

/-- Multiplying a `μ`-density `f` by the Bourbaki multiplier `φ` converts it into a density with
respect to the left-invariant measure `ν = bourbakiLeftInvariantMeasure e μ χ`. -/
theorem withDensity_bourbaki_eq {G X Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) (μ : Measure X) {χ : G →* ℝ≥0} (hχ : Measurable χ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (bourbakiLeftInvariantMeasure e μ χ).withDensity
        (fun x ↦ (bourbakiMultiplier e χ x : ℝ≥0∞) * f x) =
      μ.withDensity f := by
  have hφ_meas : Measurable (fun x : X ↦ (bourbakiMultiplier e χ x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_bourbakiMultiplier e hχ)
  have hmul_eq :
      (bourbakiLeftInvariantMeasure e μ χ).withDensity
          (fun x ↦ (bourbakiMultiplier e χ x : ℝ≥0∞) * f x) =
        μ.withDensity
          ((fun x ↦ ((bourbakiMultiplier e χ x : ℝ≥0∞))⁻¹) *
            fun x ↦ (bourbakiMultiplier e χ x : ℝ≥0∞) * f x) :=
    (withDensity_mul μ hφ_meas.inv (hφ_meas.mul hf)).symm
  rw [hmul_eq]
  congr 1
  funext x
  simp only [Pi.mul_apply, ← mul_assoc, bourbakiMultiplier_apply]
  rw [ENNReal.inv_mul_cancel (multiplier_coe_ne_zero χ (e x).1) ENNReal.coe_ne_top, one_mul]

/-- The Bourbaki left-invariant measure inherits σ-finiteness from `μ`. -/
instance sigmaFinite_bourbakiLeftInvariantMeasure {G X Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    (e : X ≃ᵐ G × Q) (μ : Measure X) [SigmaFinite μ] (χ : G →* ℝ≥0) :
    SigmaFinite (bourbakiLeftInvariantMeasure e μ χ) :=
  SigmaFinite.withDensity_of_ne_top' fun x ↦
    ENNReal.inv_ne_top.mpr (multiplier_coe_ne_zero χ (e x).1)

/-- Left action of `G` on `G × Q` acting by left multiplication on the first factor and trivially
on the second factor. -/
scoped instance instMulActionProdLeft (G Q : Type*) [Group G] : MulAction G (G × Q) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g₁ g₂ p := Prod.ext (mul_assoc g₁ g₂ p.1) rfl

/-- Evaluation of the left-factor `G`-action on `G × Q`. -/
@[scoped grind =]
lemma prodLeft_smul_def {G Q : Type*} [Group G] (g : G) (p : G × Q) :
    g • p = (g * p.1, p.2) :=
  rfl

/-- If `G` has measurable left multiplication, then the left action of `G` on `G × Q` has
measurable constant scalar multiplication. -/
scoped instance instMeasurableConstSMulProdLeft (G Q : Type*) [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace Q] :
    MeasurableConstSMul G (G × Q) where
  measurable_const_smul g := (measurable_const_mul g |>.comp measurable_fst).prodMk measurable_snd

/-- Helper: given a measure `ν` on `G × Q` and a measurable set `B ⊆ Q`, the slice measure
`A ↦ ν (A ×ˢ B)` on `G`. -/
private noncomputable def sliceMeasureLeft {G Q : Type*} [MeasurableSpace G] [MeasurableSpace Q]
    (ν : Measure (G × Q)) (B : Set Q) (hB : MeasurableSet B) : Measure G :=
  Measure.ofMeasurable
    (fun A _ ↦ ν (A ×ˢ B))
    (by simp)
    (fun f hf hd ↦ by
      have hEq : (⋃ i, f i) ×ˢ B = ⋃ i, (f i ×ˢ B) := Set.iUnion_prod_const
      rw [hEq, measure_iUnion]
      · intro i j hij
        exact Set.disjoint_left.mpr fun p hpi hpj ↦
          Set.disjoint_left.mp (hd hij) hpi.1 hpj.1
      · intro i
        exact (hf i).prod hB)

private lemma sliceMeasureLeft_apply {G Q : Type*} [MeasurableSpace G] [MeasurableSpace Q]
    (ν : Measure (G × Q)) {B : Set Q} (hB : MeasurableSet B) {A : Set G} (hA : MeasurableSet A) :
    sliceMeasureLeft ν B hB A = ν (A ×ˢ B) :=
  Measure.ofMeasurable_apply _ hA

private lemma isMulLeftInvariant_sliceMeasureLeft {G Q : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace Q]
    (ν : Measure (G × Q)) [SMulInvariantMeasure G (G × Q) ν]
    {B : Set Q} (hB : MeasurableSet B) :
    Measure.IsMulLeftInvariant (sliceMeasureLeft ν B hB) := by
  refine ⟨fun g ↦ ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_const_mul g) hA,
    sliceMeasureLeft_apply ν hB (hA.preimage (measurable_const_mul g)),
    sliceMeasureLeft_apply ν hB hA]
  have hpre : ((g * ·) ⁻¹' A) ×ˢ B = (g • ·) ⁻¹' (A ×ˢ B) := by
    ext ⟨h, q⟩
    simp [prodLeft_smul_def]
  rw [hpre]
  exact SMulInvariantMeasure.measure_preimage_smul g (hA.prod hB)

/-- **Product measure factorization of a σ-finite `G`-invariant measure on `G × Q`**:
let `G` be a locally compact second-countable T2 topological group with a left Haar measure `λ`
(`Measure.IsHaarMeasure λ`), let `Q` be a measurable space, and let `ν` be a σ-finite measure on
`G × Q` invariant under `g • (h, q) = (g * h, q)`. Then there exists a σ-finite measure `β` on `Q`
such that `ν = λ.prod β`. -/
theorem exists_prod_factorization_of_smulInvariantMeasure {G Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Q]
    (lam : Measure G) [Measure.IsHaarMeasure lam]
    (ν : Measure (G × Q)) [SigmaFinite ν] [SMulInvariantMeasure G (G × Q) ν] :
    ∃ β : Measure Q, SigmaFinite β ∧ ν = lam.prod β := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_pos : 0 < lam K :=
    Measure.measure_pos_of_nonempty_interior lam ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  have hK_ne_zero : lam K ≠ 0 := hK_pos.ne'
  have hK_ne_top : lam K ≠ ∞ := hK_comp.measure_lt_top.ne
  let β : Measure Q :=
    Measure.ofMeasurable
      (fun B _ ↦ (lam K)⁻¹ * ν (K ×ˢ B))
      (by simp)
      (fun f hf hd ↦ by
        have hEq : K ×ˢ (⋃ i, f i) = ⋃ i, (K ×ˢ f i) := Set.prod_iUnion
        rw [hEq, measure_iUnion]
        · rw [ENNReal.tsum_mul_left]
        · intro i j hij
          exact Set.disjoint_left.mpr fun p hpi hpj ↦
            Set.disjoint_left.mp (hd hij) hpi.2 hpj.2
        · intro i
          exact hK_meas.prod (hf i))
  have hβ_apply : ∀ {B : Set Q}, MeasurableSet B → β B = (lam K)⁻¹ * ν (K ×ˢ B) :=
    fun hB ↦ Measure.ofMeasurable_apply _ hB
  let S := ν.toFiniteSpanningSetsIn
  obtain ⟨c, hc_pos, hc_sum⟩ :=
    ENNReal.exists_pos_tsum_mul_lt_of_countable ENNReal.top_ne_zero
      (fun n ↦ ν (S.set n)) (fun n ↦ (S.finite n).ne)
  let w : G × Q → ℝ≥0∞ := fun p ↦ ∑' n : ℕ, c n * (S.set n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
  have hw_meas : Measurable w :=
    Measurable.tsum fun n ↦
      measurable_const.mul (measurable_const.indicator (S.set_mem n))
  have hw_pos : ∀ p : G × Q, 0 < w p := fun p ↦ by
    have hp : p ∈ ⋃ n, S.set n := by rw [S.spanning]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    have hle : c n * (S.set n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ≤ w p :=
      le_tsum (fun k : ℕ ↦ (c k : ℝ≥0∞) * (S.set k).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) n
    rw [indicator_of_mem hn, mul_one] at hle
    exact (ENNReal.coe_pos.mpr (hc_pos n)).trans_le hle
  have hw_int : ∫⁻ p, w p ∂ν < ∞ := by
    have hEq : ∫⁻ p, w p ∂ν = ∑' n : ℕ, c n * ν (S.set n) := by
      have hterm_meas : ∀ n : ℕ,
          AEMeasurable (fun p : G × Q ↦ (c n : ℝ≥0∞) * (S.set n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p)
            ν := fun n ↦
        (measurable_const.mul (measurable_const.indicator (S.set_mem n))).aemeasurable
      change ∫⁻ p, ∑' n : ℕ, (c n : ℝ≥0∞) * (S.set n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂ν = _
      rw [lintegral_tsum hterm_meas]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_const_mul _ (measurable_const.indicator (S.set_mem n)),
        lintegral_indicator (S.set_mem n), setLIntegral_one]
    rw [hEq]
    have hcomm : (∑' n : ℕ, c n * ν (S.set n)) = ∑' n : ℕ, ν (S.set n) * c n :=
      tsum_congr fun n ↦ mul_comm _ _
    rw [hcomm]
    exact hc_sum
  let ρ : Measure G := lam.inv
  have hρ_comp_lt_top : ∀ {C : Set G}, IsCompact C → ρ C < ∞ := fun {C} hC ↦ by
    change lam.inv C < ∞
    rw [Measure.inv_def, Measure.map_apply measurable_inv hC.isClosed.measurableSet]
    have hpre : Inv.inv ⁻¹' C = C⁻¹ := rfl
    rw [hpre]
    exact hC.inv.measure_lt_top
  let E : CompactExhaustion G := CompactExhaustion.choice G
  have hEK_comp : ∀ n : ℕ, IsCompact (E n * K⁻¹) := fun n ↦
    (E.isCompact n).mul hK_comp.inv
  have hEK_meas : ∀ n : ℕ, MeasurableSet (E n * K⁻¹) := fun n ↦
    (hEK_comp n).isClosed.measurableSet
  obtain ⟨a, ha_pos, ha_sum⟩ :=
    ENNReal.exists_pos_tsum_mul_lt_of_countable ENNReal.top_ne_zero
      (fun n ↦ ρ (E n * K⁻¹)) (fun n ↦ (hρ_comp_lt_top (hEK_comp n)).ne)
  let r : G → ℝ≥0∞ := fun g ↦ ∑' n : ℕ, a n * (E n * K⁻¹).indicator (fun _ ↦ (1 : ℝ≥0∞)) g
  have hr_meas : Measurable r :=
    Measurable.tsum fun n ↦
      measurable_const.mul (measurable_const.indicator (hEK_meas n))
  have hr_int : ∫⁻ g, r g ∂ρ < ∞ := by
    have hEq : ∫⁻ g, r g ∂ρ = ∑' n : ℕ, ρ (E n * K⁻¹) * a n := by
      have hterm_meas : ∀ n : ℕ,
          AEMeasurable (fun g : G ↦ (a n : ℝ≥0∞) * (E n * K⁻¹).indicator (fun _ ↦ (1 : ℝ≥0∞)) g)
            ρ := fun n ↦
        (measurable_const.mul (measurable_const.indicator (hEK_meas n))).aemeasurable
      change ∫⁻ g, ∑' n : ℕ, (a n : ℝ≥0∞) * (E n * K⁻¹).indicator (fun _ ↦ (1 : ℝ≥0∞)) g ∂ρ = _
      rw [lintegral_tsum hterm_meas]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_const_mul _ (measurable_const.indicator (hEK_meas n)),
        lintegral_indicator (hEK_meas n), setLIntegral_one, mul_comm]
    rw [hEq]
    exact ha_sum
  let W : G × Q → ℝ≥0∞ := fun p ↦ ∫⁻ g, r g * w (g * p.1, p.2) ∂ρ
  have hW_meas_inner : Measurable (fun gp : G × (G × Q) ↦ r gp.1 * w (gp.1 * gp.2.1, gp.2.2)) :=
    (hr_meas.comp measurable_fst).mul
      (hw_meas.comp (((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))
  have hW_int : ∫⁻ p, W p ∂ν < ∞ := by
    have hswap : ∫⁻ p, W p ∂ν = ∫⁻ g, r g * (∫⁻ p, w (g • p) ∂ν) ∂ρ := by
      calc ∫⁻ p, W p ∂ν
          = ∫⁻ p, ∫⁻ g, r g * w (g * p.1, p.2) ∂ρ ∂ν := rfl
        _ = ∫⁻ g, ∫⁻ p, r g * w (g * p.1, p.2) ∂ν ∂ρ :=
            (lintegral_lintegral_swap hW_meas_inner.aemeasurable).symm
        _ = ∫⁻ g, r g * ∫⁻ p, w (g • p) ∂ν ∂ρ := by
            refine lintegral_congr fun g ↦ ?_
            exact lintegral_const_mul _ (hw_meas.comp (measurable_const_smul g))
    rw [hswap]
    have hinv_int : ∀ g : G, ∫⁻ p, w (g • p) ∂ν = ∫⁻ p, w p ∂ν := fun g ↦ by
      have hmp : MeasurePreserving (g • · : G × Q → G × Q) ν ν :=
        measurePreserving_smul g ν
      exact hmp.lintegral_comp_emb (MeasurableEquiv.smul g).measurableEmbedding w
    simp_rw [hinv_int]
    rw [lintegral_mul_const _ hr_meas]
    exact ENNReal.mul_lt_top hr_int hw_int
  let ψ : Q → ℝ≥0∞ := fun q ↦
    ∫⁻ g', (∑' n : ℕ, a n * (E n).indicator (fun _ ↦ (1 : ℝ≥0∞)) g') * w (g', q) ∂ρ
  have hψ_meas_inner :
      Measurable (fun p : G × Q ↦
        (∑' n : ℕ, a n * (E n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) * w p) :=
    ((Measurable.tsum fun n ↦
      measurable_const.mul (measurable_const.indicator (E.isCompact n).isClosed.measurableSet)).comp
      measurable_fst).mul hw_meas
  have hψ_meas : Measurable ψ := hψ_meas_inner.lintegral_prod_left'
  have hψ_pos : ∀ q : Q, 0 < ψ q := fun q ↦ by
    have hρ_ne_zero : ρ ≠ 0 := by
      intro h0
      have hK_inv_pos : 0 < ρ K⁻¹ := by
        change 0 < lam.inv K⁻¹
        rw [Measure.inv_def, Measure.map_apply measurable_inv hK_comp.inv.isClosed.measurableSet]
        have hpre : Inv.inv ⁻¹' K⁻¹ = K := by ext x; simp
        rw [hpre]
        exact hK_pos
      rw [h0] at hK_inv_pos
      simp at hK_inv_pos
    have hfg_pos : ∀ g' : G,
        0 < (∑' n : ℕ, a n * (E n).indicator (fun _ ↦ (1 : ℝ≥0∞)) g') * w (g', q) := fun g' ↦ by
      refine ENNReal.mul_pos ?_ (hw_pos (g', q)).ne'
      have hg' : g' ∈ ⋃ n, E n := by rw [E.iUnion_eq]; trivial
      obtain ⟨n, hn⟩ := mem_iUnion.mp hg'
      have hle : a n * (E n).indicator (fun _ ↦ (1 : ℝ≥0∞)) g' ≤
          ∑' k : ℕ, a k * (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) g' :=
        le_tsum (fun k : ℕ ↦ (a k : ℝ≥0∞) * (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) g') n
      rw [indicator_of_mem hn, mul_one] at hle
      exact ((ENNReal.coe_pos.mpr (ha_pos n)).trans_le hle).ne'
    have h_meas_q :
        Measurable (fun g' : G ↦
          (∑' n : ℕ, a n * (E n).indicator (fun _ ↦ (1 : ℝ≥0∞)) g') * w (g', q)) :=
      hψ_meas_inner.comp (measurable_id.prodMk measurable_const)
    by_contra hle
    have h0 : ψ q = 0 := le_antisymm (not_lt.mp hle) zero_le
    rw [lintegral_eq_zero_iff h_meas_q] at h0
    have hbot : ∀ᵐ g' ∂ρ, False := by
      filter_upwards [h0] with g' hg'
      exact (hfg_pos g').ne' hg'
    exact hρ_ne_zero (Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hbot))
  have hψ_le_W : ∀ (h : G) (q : Q), h ∈ K → ψ q ≤ W (h, q) := fun h q hh ↦ by
    have hW_eq : W (h, q) = ∫⁻ g', r (g' * h⁻¹) * w (g', q) ∂ρ := by
      dsimp only [W]
      rw [← lintegral_mul_right_eq_self (μ := ρ) (fun g ↦ r (g * h⁻¹) * w (g, q)) h]
      refine lintegral_congr fun g ↦ ?_
      simp
    rw [hW_eq]
    refine lintegral_mono fun g' ↦ mul_le_mul_left ?_ _
    refine tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _
    by_cases hgn : g' ∈ E n
    · have hmem : g' * h⁻¹ ∈ E n * K⁻¹ :=
        Set.mul_mem_mul hgn (Set.inv_mem_inv.mpr hh)
      simp [hgn, hmem]
    · simp [hgn]
  let B : ℕ → Set Q := fun m ↦ {q : Q | ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ψ q}
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦
    measurableSet_le measurable_const hψ_meas
  have hB_union : ⋃ m : ℕ, B m = univ := by
    ext q
    simp only [mem_iUnion, mem_univ, iff_true, B, mem_ofPred_eq]
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hψ_pos q).ne'
    refine ⟨m, ?_⟩
    have hle : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ (m : ℝ≥0∞)⁻¹ := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ m)
    exact hle.trans hm.le
  have hKB_fin : ∀ m : ℕ, ν (K ×ˢ B m) < ∞ := fun m ↦ by
    have hpos : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (m + 1))
    have hbound : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ * ν (K ×ˢ B m) ≤ ∫⁻ p, W p ∂ν := by
      calc (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ * ν (K ×ˢ B m)
          = ∫⁻ _ in K ×ˢ B m, (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ∂ν := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ p in K ×ˢ B m, W p ∂ν := by
              refine setLIntegral_mono' (hK_meas.prod (hB_meas m)) fun p hp ↦ ?_
              exact hp.2.trans (hψ_le_W p.1 p.2 hp.1)
        _ ≤ ∫⁻ p, W p ∂ν := setLIntegral_le_lintegral _ _
    have hmul_lt : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ * ν (K ×ˢ B m) < ∞ := hbound.trans_lt hW_int
    by_contra htop
    have hinf : ν (K ×ˢ B m) = ∞ := top_le_iff.mp (not_lt.mp htop)
    rw [hinf, ENNReal.mul_top hpos] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  have hβ_sf : SigmaFinite β := by
    refine ⟨⟨⟨B, fun _ ↦ mem_univ _, fun m ↦ ?_, hB_union⟩⟩⟩
    rw [hβ_apply (hB_meas m)]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hK_pos) (hKB_fin m)
  have hcover : ∃ g : ℕ → G, ⋃ j : ℕ, (g j * ·) '' K = univ := by
    have hU : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩
    obtain ⟨u₀, hu₀⟩ := hU
    have hopen : ∀ x : G, IsOpen ((x * u₀⁻¹ * ·) '' interior K) := fun x ↦
      (Homeomorph.mulLeft (x * u₀⁻¹)).isOpenMap _ isOpen_interior
    have hcov : ⋃ x : G, (x * u₀⁻¹ * ·) '' interior K = univ := by
      ext x
      simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      exact ⟨x, u₀, hu₀, by simp [mul_assoc]⟩
    obtain ⟨s, hs_count, hs_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun x : G ↦ (x * u₀⁻¹ * ·) '' interior K) hopen
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h1 : (1 : G) ∈ (univ : Set G) := trivial
      rw [← hcov, ← hs_cov, hempty] at h1
      simp at h1
    obtain ⟨g, hg_range⟩ := hs_count.exists_eq_range hs_ne
    refine ⟨fun j ↦ g j * u₀⁻¹, ?_⟩
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ ⋃ y ∈ s, (y * u₀⁻¹ * ·) '' interior K := by rw [hs_cov, hcov]; trivial
    rw [hg_range] at hx
    simp only [mem_iUnion, mem_range, exists_prop] at hx
    obtain ⟨_, ⟨j, rfl⟩, y, hy, rfl⟩ := hx
    exact ⟨j, y, interior_subset hy, rfl⟩
  obtain ⟨gcov, hgcov⟩ := hcover
  have hprod_fin : ∀ {A : Set G} {T : Set Q}, MeasurableSet A → MeasurableSet T →
      ν (K ×ˢ T) < ∞ → ν (A ×ˢ T) = lam A * β T := by
    intro A T hA hT hKT
    let μT : Measure G := sliceMeasureLeft ν T hT
    have _ : Measure.IsMulLeftInvariant μT := isMulLeftInvariant_sliceMeasureLeft ν hT
    have _ : SigmaFinite μT := by
      refine ⟨⟨⟨fun j ↦ (gcov j * ·) '' K, fun _ ↦ mem_univ _, fun j ↦ ?_, hgcov⟩⟩⟩
      have hj_meas : MeasurableSet ((gcov j * ·) '' K) :=
        (Homeomorph.mulLeft (gcov j)).isClosedMap _ hK_comp.isClosed |>.measurableSet
      rw [sliceMeasureLeft_apply ν hT hj_meas]
      have hEq : ((gcov j * ·) '' K) ×ˢ T = ((gcov j)⁻¹ • ·) ⁻¹' (K ×ˢ T) := by
        ext ⟨h, q⟩
        simp only [mem_prod, mem_image, mem_preimage, prodLeft_smul_def]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hq⟩
          exact ⟨by simpa using hk, hq⟩
        · rintro ⟨hk, hq⟩
          exact ⟨⟨(gcov j)⁻¹ * h, hk, by simp⟩, hq⟩
      rw [hEq, SMulInvariantMeasure.measure_preimage_smul (gcov j)⁻¹ (hK_meas.prod hT)]
      exact hKT
    have huniq := MeasureTheory.measure_eq_div_smul (μ' := μT) (ν' := lam)
      (s := K) hK_ne_zero hK_ne_top
    have hval := congrArg (fun m : Measure G ↦ m A) huniq
    rw [sliceMeasureLeft_apply ν hT hA, smul_apply, smul_eq_mul,
      sliceMeasureLeft_apply ν hT hK_meas, div_eq_mul_inv, mul_comm (ν (K ×ˢ T)) (lam K)⁻¹,
      ← hβ_apply hT, mul_comm] at hval
    exact hval
  let D : ℕ → Set Q := disjointed B
  have hD_meas : ∀ m, MeasurableSet (D m) := MeasurableSet.disjointed hB_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
  have hD_union : ⋃ m, D m = univ := by rw [iUnion_disjointed, hB_union]
  have hprod_all : ∀ (A : Set G) (T : Set Q), MeasurableSet A → MeasurableSet T →
      ν (A ×ˢ T) = lam A * β T := by
    intro A T hA hT
    have hT_eq : T = ⋃ m, (T ∩ D m) := by
      rw [← Set.inter_iUnion, hD_union, Set.inter_univ]
    have hTD_disj : Pairwise (Function.onFun Disjoint fun m ↦ T ∩ D m) := fun i j hij ↦
      (hD_disj hij).mono inter_subset_right inter_subset_right
    have hATD_disj : Pairwise (Function.onFun Disjoint fun m ↦ A ×ˢ (T ∩ D m)) := fun i j hij ↦
      Set.disjoint_left.mpr fun p hpi hpj ↦
        Set.disjoint_left.mp (hTD_disj hij) hpi.2 hpj.2
    have hlhs : ν (A ×ˢ T) = ∑' m, ν (A ×ˢ (T ∩ D m)) := by
      conv_lhs => rw [hT_eq, Set.prod_iUnion]
      exact measure_iUnion hATD_disj (fun m ↦ hA.prod (hT.inter (hD_meas m)))
    have hrhs : lam A * β T = ∑' m, lam A * β (T ∩ D m) := by
      conv_lhs => rw [hT_eq]
      rw [measure_iUnion hTD_disj (fun m ↦ hT.inter (hD_meas m)), ENNReal.tsum_mul_left]
    rw [hlhs, hrhs]
    refine tsum_congr fun m ↦ hprod_fin hA (hT.inter (hD_meas m)) ?_
    have hsub : K ×ˢ (T ∩ D m) ⊆ K ×ˢ B m :=
      Set.prod_mono Subset.rfl (inter_subset_right.trans (disjointed_subset B m))
    exact (measure_mono hsub).trans_lt (hKB_fin m)
  refine ⟨β, hβ_sf, ?_⟩
  exact (Measure.prod_eq (μ := lam) (ν := β) (μν := ν) hprod_all).symm

end BourbakiAndProductFactorization

/-! ### 4. Wijsman's representation theorem (`eq:papi_wijsman`) -/

section WijsmanRepresentation

/-- The marginal density `p^M(m) = ∫⁻ h, p₁ (h, m) ∂lam` of the second projection on `G × Q`
with respect to the base measure `β` on `Q`. -/
noncomputable def marginalDensity {G Q : Type*} [MeasurableSpace G]
    (lam : Measure G) (p₁ : G × Q → ℝ≥0∞) (m : Q) : ℝ≥0∞ :=
  ∫⁻ h, p₁ (h, m) ∂lam

/-- Definitional unfolding of `marginalDensity`. -/
lemma marginalDensity_def {G Q : Type*} [MeasurableSpace G]
    (lam : Measure G) (p₁ : G × Q → ℝ≥0∞) (m : Q) :
    marginalDensity lam p₁ m = ∫⁻ h, p₁ (h, m) ∂lam :=
  rfl

/-- Evaluation of `marginalDensity`. -/
@[simp, grind =]
lemma marginalDensity_apply {G Q : Type*} [MeasurableSpace G]
    (lam : Measure G) (p₁ : G × Q → ℝ≥0∞) (m : Q) :
    marginalDensity lam p₁ m = ∫⁻ h, p₁ (h, m) ∂lam :=
  rfl

/-- `marginalDensity lam p₁` is measurable whenever `p₁` is measurable and `lam` is s-finite. -/
lemma measurable_marginalDensity {G Q : Type*} [MeasurableSpace G] [MeasurableSpace Q]
    (lam : Measure G) [SFinite lam] {p₁ : G × Q → ℝ≥0∞} (hp₁ : Measurable p₁) :
    Measurable (marginalDensity lam p₁) :=
  hp₁.lintegral_prod_left'

/-- The pushforward of `(lam.prod β).withDensity (fun (h, m) ↦ p₁ (g⁻¹ * h, m))` under `Prod.snd`
is `β.withDensity (marginalDensity lam p₁)`, independent of `g : G`. -/
theorem map_snd_withDensity_prod {G Q : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace Q]
    (lam : Measure G) [SFinite lam] [Measure.IsMulLeftInvariant lam]
    (β : Measure Q) [SFinite β]
    {p₁ : G × Q → ℝ≥0∞} (hp₁ : Measurable p₁) (g : G) :
    ((lam.prod β).withDensity (fun x : G × Q ↦ p₁ (g⁻¹ * x.1, x.2))).map Prod.snd =
      β.withDensity (marginalDensity lam p₁) := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB,
    withDensity_apply _ (hB.preimage measurable_snd),
    withDensity_apply _ hB]
  have hpre : Prod.snd ⁻¹' B = (univ : Set G) ×ˢ B := by ext ⟨h, m⟩; simp
  rw [hpre, ← lintegral_indicator (MeasurableSet.univ.prod hB)]
  have hmeas_ind :
      Measurable ((univ ×ˢ B).indicator (fun x : G × Q ↦ p₁ (g⁻¹ * x.1, x.2))) :=
    (hp₁.comp (((measurable_const_mul g⁻¹).comp measurable_fst).prodMk measurable_snd)).indicator
      (MeasurableSet.univ.prod hB)
  rw [lintegral_prod_symm _ hmeas_ind.aemeasurable, ← lintegral_indicator hB]
  refine lintegral_congr fun m ↦ ?_
  by_cases hm : m ∈ B
  · simp only [indicator_of_mem hm, marginalDensity_apply]
    have hEq : (fun h : G ↦ (univ ×ˢ B).indicator (fun x : G × Q ↦ p₁ (g⁻¹ * x.1, x.2)) (h, m)) =
        (fun h : G ↦ p₁ (g⁻¹ * h, m)) := by
      funext h
      simp [hm]
    rw [hEq]
    exact lintegral_mul_left_eq_self (μ := lam) (fun h ↦ p₁ (h, m)) g⁻¹
  · simp only [indicator_of_notMem hm]
    have hEq : (fun h : G ↦ (univ ×ˢ B).indicator (fun x : G × Q ↦ p₁ (g⁻¹ * x.1, x.2)) (h, m)) =
        fun _ ↦ 0 := by
      funext h
      simp [hm]
    rw [hEq, lintegral_zero]

/-- Right-Haar integral modular identity: for a regular left Haar measure `lam` and its associated
right Haar measure `ρ = lam.inv`,
`∫⁻ g, p₁ (g⁻¹ * h, m) ∂lam.inv = modularCharacterFun h * marginalDensity lam p₁ m`. -/
theorem lintegral_rightHaar_eq_modular_mul_marginalDensity {G Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Q]
    (lam : Measure G) [Measure.IsHaarMeasure lam] [lam.InnerRegular]
    {p₁ : G × Q → ℝ≥0∞} (hp₁ : Measurable p₁) (h : G) (m : Q) :
    ∫⁻ g, p₁ (g⁻¹ * h, m) ∂lam.inv =
      (Measure.modularCharacterFun h : ℝ≥0∞) * marginalDensity lam p₁ m := by
  have hmeas_m : Measurable (fun u : G ↦ p₁ (u, m)) :=
    hp₁.comp (measurable_id.prodMk measurable_const)
  have hmeas_mh : Measurable (fun g : G ↦ p₁ (g⁻¹ * h, m)) :=
    (hmeas_m.comp (measurable_mul_const h)).comp measurable_inv
  rw [Measure.inv_def, lintegral_map hmeas_mh measurable_inv]
  simp_rw [inv_inv]
  rw [← lintegral_map hmeas_m (measurable_mul_const h),
    Measure.map_right_mul_eq_modularCharacterFun_smul lam h,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  rfl

/-- **Wijsman's representation theorem on `G × Q` (`eq:papi_wijsman`)**:
for an invariant pair of densities `p g (h, m) = p₁ (g⁻¹ * h, m)` and
`q g (h, m) = q₁ (g⁻¹ * h, m)` with respect to `lam.prod β`, the ratio of right-Haar integrals
equals the maximal-invariant likelihood ratio `q^M m / p^M m`. -/
theorem wijsman_representation_prod {G Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Q]
    (lam : Measure G) [Measure.IsHaarMeasure lam] [lam.InnerRegular]
    {p₁ q₁ : G × Q → ℝ≥0∞} (hp₁ : Measurable p₁) (hq₁ : Measurable q₁)
    (h : G) (m : Q) :
    (∫⁻ g, q₁ (g⁻¹ * h, m) ∂lam.inv) / (∫⁻ g, p₁ (g⁻¹ * h, m) ∂lam.inv) =
      marginalDensity lam q₁ m / marginalDensity lam p₁ m := by
  rw [lintegral_rightHaar_eq_modular_mul_marginalDensity lam hq₁ h m,
    lintegral_rightHaar_eq_modular_mul_marginalDensity lam hp₁ h m]
  have hΔ_ne_zero : (Measure.modularCharacterFun h : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Measure.modularCharacterFun_pos h).ne'
  exact ENNReal.mul_div_mul_left _ _ hΔ_ne_zero ENNReal.coe_ne_top

/-- **Wijsman's representation theorem transported to `X` via a `G`-equivariant bimeasurable
factorization `e : X ≃ᵐ G × Q` (`eq:papi_wijsman`)**:
for invariant densities `p g x = p₁ (g⁻¹ • x)` and `q g x = q₁ (g⁻¹ • x)` with respect to a
left-invariant measure `ν` transported from `lam.prod β`, the ratio of right-Haar integrals at `x`
equals the ratio of maximal-invariant marginal densities at `(e x).2`. -/
theorem wijsman_representation {G X Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MeasurableSpace Q]
    [MulAction G X]
    (e : X ≃ᵐ G × Q) (he : ∀ (g : G) (x : X), e (g • x) = (g * (e x).1, (e x).2))
    (lam : Measure G) [Measure.IsHaarMeasure lam] [lam.InnerRegular]
    {p₁ q₁ : X → ℝ≥0∞} (hp₁ : Measurable p₁) (hq₁ : Measurable q₁)
    (x : X) :
    (∫⁻ g, q₁ (g⁻¹ • x) ∂lam.inv) / (∫⁻ g, p₁ (g⁻¹ • x) ∂lam.inv) =
      marginalDensity lam (q₁ ∘ e.symm) (e x).2 / marginalDensity lam (p₁ ∘ e.symm) (e x).2 := by
  have heq_q : ∀ g : G, q₁ (g⁻¹ • x) = (q₁ ∘ e.symm) (g⁻¹ * (e x).1, (e x).2) := fun g ↦ by
    simp [Function.comp_apply, ← he g⁻¹ x]
  have heq_p : ∀ g : G, p₁ (g⁻¹ • x) = (p₁ ∘ e.symm) (g⁻¹ * (e x).1, (e x).2) := fun g ↦ by
    simp [Function.comp_apply, ← he g⁻¹ x]
  simp_rw [heq_q, heq_p]
  exact wijsman_representation_prod lam (hp₁.comp e.symm.measurable)
    (hq₁.comp e.symm.measurable) (e x).1 (e x).2

end WijsmanRepresentation

end Papers.arxiv_2208_07610
