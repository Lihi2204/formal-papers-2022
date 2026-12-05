module

public import PaperLib.MeasureTheory.OptimalTransport.AtomlessEquiv
public import Papers.arxiv_2212_14123.LawvereExamples

import TauCeti.MeasureTheory.OptimalTransport.GraphPlanDensity

/-!
# Unit-Square Model Spaces and Weak Graph-Plan Approximation

Formalizes relaxation of the Monge map problem, unit-square and unit-interval model spaces for
non-atomic measure networks (`Lemma 3.2`), invariance of `GW_p` and `GM_p` under passage to model
spaces (`Lemma 3.4`), and weak sequential approximation of couplings by measure-preserving graph
plans (`Lemma 3.5`).

## Main declarations

- `Papers.«arxiv-2212.14123».gmEDist_eq_gwEDist_of_mapDistortion_eq`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.modelSquare`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.strongIsoModelSquare`,
  `Papers.«arxiv-2212.14123».gwEDist_eq_gwEDist_modelSquare`,
  `Papers.«arxiv-2212.14123».gmEDist_eq_gmEDist_modelSquare`,
  `Papers.«arxiv-2212.14123».exists_measurePreserving_tendsto_graphPlan_unitSquare`,
  `Papers.«arxiv-2212.14123».exists_measurePreserving_tendsto_graphPlan`.

## Source correspondence

- Section (`\label{sec:gw_as_gm}`): `\label{prob:gw_equals_gm}`, `\label{lem:model_spaces}`,
  `\label{rmk:square_vs_interval}`, `\label{lem:equality_for_models}`,
  `\label{lem:map_approximation}`, `\label{rmk:dimension_dependence}`.
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### 1. Relaxation of the Monge Map Problem -/

section MongeRelaxation

variable {p : ℝ≥0∞} {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}

/-- If a measure-preserving map `φ : X → Y` has `p`-distortion equal to `GW_p(X, Y)`, then
`GM_p(X, Y) = GW_p(X, Y)`. -/
theorem gmEDist_eq_gwEDist_of_mapDistortion_eq {φ : X → Y} (hφ : MeasurePreserving φ X.mu Y.mu)
    (h : mapDistortion p X Y φ = gwEDist p X Y) :
    gmEDist p X Y = gwEDist p X Y :=
  le_antisymm ((gmEDist_le hφ).trans_eq h) (gwEDist_le_gmEDist p X Y)

/-- If a measure-preserving map `φ : X → Y` realizes `GW_p(X, Y)`, it also realizes `GM_p(X, Y)`. -/
theorem mapDistortion_eq_gmEDist_of_mapDistortion_eq_gwEDist {φ : X → Y}
    (hφ : MeasurePreserving φ X.mu Y.mu) (h : mapDistortion p X Y φ = gwEDist p X Y) :
    mapDistortion p X Y φ = gmEDist p X Y :=
  h.trans (gmEDist_eq_gwEDist_of_mapDistortion_eq hφ h).symm

/-- If `GW_p(X, Y)` is realized by some measure-preserving map `φ : X → Y`, then
`GM_p(X, Y) = GW_p(X, Y)`. -/
theorem gmEDist_eq_gwEDist_of_exists_mapDistortion_eq
    (h : ∃ φ : X → Y, MeasurePreserving φ X.mu Y.mu ∧ mapDistortion p X Y φ = gwEDist p X Y) :
    gmEDist p X Y = gwEDist p X Y := by
  obtain ⟨φ, hφ, hdis⟩ := h
  exact gmEDist_eq_gwEDist_of_mapDistortion_eq hφ hdis

end MongeRelaxation

/-! ### 2. Unit-Square and Unit-Interval Model Spaces for Non-Atomic Measure Networks -/

private theorem nullSingletonClass_volume_unitSquare :
    NullSingletonClass (volume : Measure (unitInterval × unitInterval)) := by
  change NullSingletonClass ((volume : Measure unitInterval).prod (volume : Measure unitInterval))
  infer_instance

namespace MeasureNetwork

/-- Strong isomorphisms of measure networks preserve `p`-size at every exponent `p : ℝ≥0∞`. -/
theorem StrongIso.netSize_eq {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : X.StrongIso Y) (p : ℝ≥0∞) : netSize p X = netSize p Y := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [netSize_top, netSize_top]
    let e : X × X ≃ Y × Y := f.toEquiv.prodCongr f.toEquiv
    rw [← e.iSup_comp (g := fun q : Y × Y ↦ edist (Y.omega q) 0)]
    refine iSup_congr fun ⟨x, x'⟩ ↦ ?_
    change edist (X.omega (x, x')) 0 = edist (Y.omega (f x, f x')) 0
    rw [f.omega_apply]
  · rw [netSize_eq_eLpNorm_of_ne_top hp, netSize_eq_eLpNorm_of_ne_top hp]
    have hcomp : X.omega = Y.omega ∘ Prod.map f f :=
      funext fun ⟨x, x'⟩ ↦ (f.omega_apply x x').symm
    rw [hcomp]
    exact eLpNorm_comp_measurePreserving Y.aestronglyMeasurable_omega
      (f.measurePreserving.prod f.measurePreserving)

/-- Strong isomorphisms of measure networks preserve membership in `N_p` (`HasFiniteSize p`). -/
theorem StrongIso.hasFiniteSize_iff {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : X.StrongIso Y) {p : ℝ≥0∞} : HasFiniteSize p X ↔ HasFiniteSize p Y := by
  rw [Papers.arxiv_2212_14123.hasFiniteSize_iff, Papers.arxiv_2212_14123.hasFiniteSize_iff,
    f.netSize_eq]

/-- A measurable kernel `ω` on `(unitInterval × unitInterval)` defines a measure network over the
unit square `(I², ω, λ²)` equipped with planar Lebesgue measure `volume`. -/
@[expose, reducible]
def ofUnitSquare (ω : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ)
    (hω : Measurable ω) : MeasureNetwork.{0} :=
  have _ : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have _ : (volume : Measure unitInterval).IsOpenPosMeasure := by
    rw [unitInterval.volume_def]
    exact closedUnitIntervalMM.isOpenPosMeasure
  have _ : (volume : Measure (unitInterval × unitInterval)).IsOpenPosMeasure := by
    refine isOpenPosMeasure_of_support_eq_univ ?_
    change ((volume : Measure unitInterval).prod (volume : Measure unitInterval)).support =
      Set.univ
    rw [support_prod, Measure.support_eq_univ, Set.univ_prod_univ]
  { Carrier := unitInterval × unitInterval
    omega := ω
    measurable_omega := hω
    mu := volume }

theorem ofUnitSquare_carrier
    (ω : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ) (hω : Measurable ω) :
    (ofUnitSquare ω hω : Type) = (unitInterval × unitInterval) := rfl

theorem ofUnitSquare_omega
    (ω : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ) (hω : Measurable ω) :
    (ofUnitSquare ω hω).omega = ω := rfl

theorem ofUnitSquare_mu
    (ω : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ) (hω : Measurable ω) :
    (ofUnitSquare ω hω).mu = (volume : Measure (unitInterval × unitInterval)) := rfl

/-- Planar Lebesgue measure on `ofUnitSquare ω hω` is non-atomic. -/
instance instNullSingletonClassOfUnitSquare
    (ω : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ) (hω : Measurable ω) :
    NullSingletonClass (ofUnitSquare ω hω).mu :=
  nullSingletonClass_volume_unitSquare

/-- A measurable kernel `ω` on `unitInterval` defines a measure network over the unit interval
`(I, ω, λ)` equipped with Lebesgue measure `volume`. -/
@[expose, reducible]
def ofUnitInterval (ω : unitInterval × unitInterval → ℝ) (hω : Measurable ω) : MeasureNetwork.{0} :=
  have _ : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have _ : (volume : Measure unitInterval).IsOpenPosMeasure := by
    rw [unitInterval.volume_def]
    exact closedUnitIntervalMM.isOpenPosMeasure
  { Carrier := unitInterval
    omega := ω
    measurable_omega := hω
    mu := volume }

theorem ofUnitInterval_carrier (ω : unitInterval × unitInterval → ℝ) (hω : Measurable ω) :
    (ofUnitInterval ω hω : Type) = unitInterval := rfl

theorem ofUnitInterval_omega (ω : unitInterval × unitInterval → ℝ) (hω : Measurable ω) :
    (ofUnitInterval ω hω).omega = ω := rfl

theorem ofUnitInterval_mu (ω : unitInterval × unitInterval → ℝ) (hω : Measurable ω) :
    (ofUnitInterval ω hω).mu = (volume : Measure unitInterval) := rfl

/-- Lebesgue measure on `ofUnitInterval ω hω` is non-atomic. -/
instance instNullSingletonClassOfUnitInterval
    (ω : unitInterval × unitInterval → ℝ) (hω : Measurable ω) :
    NullSingletonClass (ofUnitInterval ω hω).mu :=
  inferInstanceAs (NullSingletonClass (volume : Measure unitInterval))

/-- Measure-preserving Borel equivalence `τ : I × I ≃ᵐ X` from the unit square `(I², λ²)` onto an
atomless measure network `X`. -/
def equivModelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    (unitInterval × unitInterval) ≃ᵐ X :=
  (Measure.exists_measurableEquiv_measurePreserving_unitInterval_prod X.mu).choose.symm

/-- `equivModelSquare X` pushes planar Lebesgue measure `λ²` forward to `X.mu`. -/
theorem measurePreserving_equivModelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    MeasurePreserving (equivModelSquare X) (volume : Measure (unitInterval × unitInterval)) X.mu :=
  (Measure.exists_measurableEquiv_measurePreserving_unitInterval_prod X.mu).choose_spec.2

/-- `(equivModelSquare X).symm` pushes `X.mu` forward to planar Lebesgue measure `λ²`. -/
theorem measurePreserving_equivModelSquare_symm (X : MeasureNetwork.{u})
    [NullSingletonClass X.mu] :
    MeasurePreserving (equivModelSquare X).symm X.mu
      (volume : Measure (unitInterval × unitInterval)) :=
  (Measure.exists_measurableEquiv_measurePreserving_unitInterval_prod X.mu).choose_spec.1

/-- The canonical unit-square model measure network `I_X = (I², ω_{I²}^X, λ²)` associated to any
measure network `X` with non-atomic probability measure `X.mu`. -/
@[expose]
def modelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] : MeasureNetwork.{0} :=
  ofUnitSquare (fun q ↦ X.omega (equivModelSquare X q.1, equivModelSquare X q.2))
    (X.measurable_omega.comp
      ((equivModelSquare X).measurable.prodMap (equivModelSquare X).measurable))

theorem modelSquare_carrier (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    (X.modelSquare : Type) = (unitInterval × unitInterval) := rfl

theorem modelSquare_mu (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    X.modelSquare.mu = (volume : Measure (unitInterval × unitInterval)) := rfl

/-- The reference measure `λ²` of `X.modelSquare` is non-atomic. -/
instance instNullSingletonClassModelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    NullSingletonClass X.modelSquare.mu :=
  nullSingletonClass_volume_unitSquare

/-- Strong isomorphism from the unit-square model space `X.modelSquare` onto `X`. -/
def strongIsoModelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    X.modelSquare.StrongIso X where
  toEquiv := (equivModelSquare X).toEquiv
  measurePreserving_toFun := measurePreserving_equivModelSquare X
  measurePreserving_invFun := measurePreserving_equivModelSquare_symm X
  omega_eq _ _ := rfl

/-- Every measure network `X` with non-atomic probability measure is strongly isomorphic to its
unit-square model `X.modelSquare = (I², ω_{I²}^X, λ²)`. -/
theorem areStronglyIsomorphic_modelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    X.modelSquare.AreStronglyIsomorphic X :=
  ⟨X.strongIsoModelSquare⟩

/-- Every measure network `X` with non-atomic probability measure admits a measurable kernel `ω` on
`I × I` such that `(I × I, ω, λ²)` is strongly isomorphic to `X`. -/
theorem exists_areStronglyIsomorphic_ofUnitSquare (X : MeasureNetwork.{u})
    [NullSingletonClass X.mu] :
    ∃ (ω : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ)
      (hω : Measurable ω), (ofUnitSquare ω hω).AreStronglyIsomorphic X :=
  ⟨X.modelSquare.omega, X.modelSquare.measurable_omega, X.areStronglyIsomorphic_modelSquare⟩

/-- `X.modelSquare` has the same `p`-size as `X` for every `p : ℝ≥0∞`. -/
@[simp]
theorem netSize_modelSquare (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] (p : ℝ≥0∞) :
    netSize p X.modelSquare = netSize p X :=
  X.strongIsoModelSquare.netSize_eq p

/-- `X.modelSquare` has finite `p`-size if and only if `X` does. -/
theorem hasFiniteSize_modelSquare_iff {X : MeasureNetwork.{u}} [NullSingletonClass X.mu]
    {p : ℝ≥0∞} : HasFiniteSize p X.modelSquare ↔ HasFiniteSize p X :=
  X.strongIsoModelSquare.hasFiniteSize_iff

/-- Measure-preserving Borel equivalence `I ≃ᵐ X` from the unit interval `(I, λ)` onto an atomless
measure network `X`. -/
def equivModelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    unitInterval ≃ᵐ X :=
  (Measure.exists_measurableEquiv_measurePreserving_unitInterval X.mu).choose.symm

/-- `equivModelInterval X` pushes Lebesgue measure `λ` on `I` forward to `X.mu`. -/
theorem measurePreserving_equivModelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    MeasurePreserving (equivModelInterval X) (volume : Measure unitInterval) X.mu :=
  (Measure.exists_measurableEquiv_measurePreserving_unitInterval X.mu).choose_spec.2

/-- `(equivModelInterval X).symm` pushes `X.mu` forward to Lebesgue measure `λ` on `I`. -/
theorem measurePreserving_equivModelInterval_symm (X : MeasureNetwork.{u})
    [NullSingletonClass X.mu] :
    MeasurePreserving (equivModelInterval X).symm X.mu (volume : Measure unitInterval) :=
  (Measure.exists_measurableEquiv_measurePreserving_unitInterval X.mu).choose_spec.1

/-- The canonical unit-interval model measure network `(I, ω_I^X, λ)` associated to any measure
network `X` with non-atomic probability measure `X.mu`. -/
@[expose]
def modelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] : MeasureNetwork.{0} :=
  ofUnitInterval (fun q ↦ X.omega (equivModelInterval X q.1, equivModelInterval X q.2))
    (X.measurable_omega.comp
      ((equivModelInterval X).measurable.prodMap (equivModelInterval X).measurable))

theorem modelInterval_carrier (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    (X.modelInterval : Type) = unitInterval := rfl

theorem modelInterval_mu (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    X.modelInterval.mu = (volume : Measure unitInterval) := rfl

/-- The reference measure `λ` of `X.modelInterval` is non-atomic. -/
instance instNullSingletonClassModelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    NullSingletonClass X.modelInterval.mu :=
  inferInstanceAs (NullSingletonClass (volume : Measure unitInterval))

/-- Strong isomorphism from the unit-interval model space `X.modelInterval` onto `X`. -/
def strongIsoModelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    X.modelInterval.StrongIso X where
  toEquiv := (equivModelInterval X).toEquiv
  measurePreserving_toFun := measurePreserving_equivModelInterval X
  measurePreserving_invFun := measurePreserving_equivModelInterval_symm X
  omega_eq _ _ := rfl

/-- Every measure network `X` with non-atomic probability measure is strongly isomorphic to its
unit-interval model `X.modelInterval = (I, ω_I^X, λ)`. -/
theorem areStronglyIsomorphic_modelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] :
    X.modelInterval.AreStronglyIsomorphic X :=
  ⟨X.strongIsoModelInterval⟩

/-- Every measure network `X` with non-atomic probability measure admits a measurable kernel `ω` on
`I` such that `(I, ω, λ)` is strongly isomorphic to `X`. -/
theorem exists_areStronglyIsomorphic_ofUnitInterval (X : MeasureNetwork.{u})
    [NullSingletonClass X.mu] :
    ∃ (ω : unitInterval × unitInterval → ℝ) (hω : Measurable ω),
      (ofUnitInterval ω hω).AreStronglyIsomorphic X :=
  ⟨X.modelInterval.omega, X.modelInterval.measurable_omega, X.areStronglyIsomorphic_modelInterval⟩

/-- `X.modelInterval` has the same `p`-size as `X` for every `p : ℝ≥0∞`. -/
@[simp]
theorem netSize_modelInterval (X : MeasureNetwork.{u}) [NullSingletonClass X.mu] (p : ℝ≥0∞) :
    netSize p X.modelInterval = netSize p X :=
  X.strongIsoModelInterval.netSize_eq p

/-- `X.modelInterval` has finite `p`-size if and only if `X` does. -/
theorem hasFiniteSize_modelInterval_iff {X : MeasureNetwork.{u}} [NullSingletonClass X.mu]
    {p : ℝ≥0∞} : HasFiniteSize p X.modelInterval ↔ HasFiniteSize p X :=
  X.strongIsoModelInterval.hasFiniteSize_iff

end MeasureNetwork

/-! ### 3. Equality of GW and GM Distances for Model Spaces -/

section EqualityForModels

/-- For non-atomic measure networks `X` and `Y`, `GW_p(X, Y)` agrees with the Gromov-Wasserstein
distance between their unit-square models `X.modelSquare` and `Y.modelSquare`. -/
theorem gwEDist_eq_gwEDist_modelSquare (p : ℝ≥0∞) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) [NullSingletonClass X.mu] [NullSingletonClass Y.mu] :
    gwEDist p X Y = gwEDist p X.modelSquare Y.modelSquare :=
  X.strongIsoModelSquare.symm.gwEDist_congr Y.strongIsoModelSquare.symm p

/-- For non-atomic measure networks `X` and `Y`, `GM_p(X, Y)` agrees with the Gromov-Monge distance
between their unit-square models `X.modelSquare` and `Y.modelSquare`. -/
theorem gmEDist_eq_gmEDist_modelSquare (p : ℝ≥0∞) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) [NullSingletonClass X.mu] [NullSingletonClass Y.mu] :
    gmEDist p X Y = gmEDist p X.modelSquare Y.modelSquare :=
  X.strongIsoModelSquare.symm.gmEDist_congr Y.strongIsoModelSquare.symm p

/-- For non-atomic measure networks `X` and `Y`, `GW_p(X, Y)` agrees with the Gromov-Wasserstein
distance between their unit-interval models `X.modelInterval` and `Y.modelInterval`. -/
theorem gwEDist_eq_gwEDist_modelInterval (p : ℝ≥0∞) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) [NullSingletonClass X.mu] [NullSingletonClass Y.mu] :
    gwEDist p X Y = gwEDist p X.modelInterval Y.modelInterval :=
  X.strongIsoModelInterval.symm.gwEDist_congr Y.strongIsoModelInterval.symm p

/-- For non-atomic measure networks `X` and `Y`, `GM_p(X, Y)` agrees with the Gromov-Monge distance
between their unit-interval models `X.modelInterval` and `Y.modelInterval`. -/
theorem gmEDist_eq_gmEDist_modelInterval (p : ℝ≥0∞) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) [NullSingletonClass X.mu] [NullSingletonClass Y.mu] :
    gmEDist p X Y = gmEDist p X.modelInterval Y.modelInterval :=
  X.strongIsoModelInterval.symm.gmEDist_congr Y.strongIsoModelInterval.symm p

end EqualityForModels

/-! ### 4. Weak Approximation of Couplings by Measure-Preserving Maps -/

section MapApproximation

/-- On Polish spaces `α` and `β`, if `μ` is a non-atomic Borel probability measure on `α`, then
every coupling `π` of `μ` and `ν` is the weak limit in `ProbabilityMeasure (α × β)` of graph plans
`(id × φ_m)_# μ` of measure-preserving maps `φ_m : α → β`. -/
theorem exists_measurePreserving_tendsto_graphPlan
    {α : Type u} {β : Type v} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] [NullSingletonClass μ] {ν : Measure β}
    {π : Measure (α × β)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∃ φ : ℕ → α → β, (∀ m, MeasurePreserving (φ m) μ ν) ∧
      Tendsto (β := ProbabilityMeasure (α × β))
        (fun m ↦ ⟨TauCeti.graphPlan (φ m) μ, inferInstance⟩)
        atTop (nhds (X := ProbabilityMeasure (α × β)) ⟨π, hπ.isProbabilityMeasure⟩) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable α
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable β
  have hε (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  choose φ hφ hdist using fun m : ℕ ↦ TauCeti.exists_graphPlan_levyProkhorovEDist_lt hπ (hε m)
  refine ⟨φ, hφ, ?_⟩
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := α × β)
  let π₀ : ProbabilityMeasure (α × β) := ⟨π, hπ.isProbabilityMeasure⟩
  let ρ : ℕ → ProbabilityMeasure (α × β) := fun m ↦ ⟨TauCeti.graphPlan (φ m) μ, inferInstance⟩
  change Tendsto ρ atTop (𝓝 π₀)
  rw [e.isInducing.tendsto_nhds_iff, tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun m ↦ ?_
  change edist (e (ρ m)) (e π₀) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1))
  rw [edist_comm, LevyProkhorov.edist_probabilityMeasure_def]
  exact (hdist m).le

/-- Every coupling `π ∈ C(λ², λ²)` over the unit square `I × I` is the weak limit of induced graph
plans `(id_{I²} × φ_m)_# λ²` of measure-preserving maps `φ_m : I × I → I × I`. -/
theorem exists_measurePreserving_tendsto_graphPlan_unitSquare
    {π : Measure ((unitInterval × unitInterval) × (unitInterval × unitInterval))}
    (hπ : TauCeti.IsCoupling π (volume : Measure (unitInterval × unitInterval))
      (volume : Measure (unitInterval × unitInterval))) :
    ∃ φ : ℕ → (unitInterval × unitInterval) → (unitInterval × unitInterval),
      (∀ m, MeasurePreserving (φ m) (volume : Measure (unitInterval × unitInterval))
        (volume : Measure (unitInterval × unitInterval))) ∧
      Tendsto
        (β := ProbabilityMeasure ((unitInterval × unitInterval) × (unitInterval × unitInterval)))
        (fun m ↦ ⟨TauCeti.graphPlan (φ m) (volume : Measure (unitInterval × unitInterval)),
          inferInstance⟩)
        atTop (nhds
          (X := ProbabilityMeasure ((unitInterval × unitInterval) × (unitInterval × unitInterval)))
          ⟨π, hπ.isProbabilityMeasure⟩) := by
  have _ : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have _ : NullSingletonClass (volume : Measure (unitInterval × unitInterval)) :=
    nullSingletonClass_volume_unitSquare
  exact exists_measurePreserving_tendsto_graphPlan hπ

/-- Every coupling `π ∈ C(λ, λ)` over the unit interval `I` is the weak limit of induced graph plans
`(id_I × φ_m)_# λ` of measure-preserving maps `φ_m : I → I`. -/
theorem exists_measurePreserving_tendsto_graphPlan_unitInterval
    {π : Measure (unitInterval × unitInterval)}
    (hπ : TauCeti.IsCoupling π (volume : Measure unitInterval) (volume : Measure unitInterval)) :
    ∃ φ : ℕ → unitInterval → unitInterval,
      (∀ m, MeasurePreserving (φ m) (volume : Measure unitInterval)
        (volume : Measure unitInterval)) ∧
      Tendsto (β := ProbabilityMeasure (unitInterval × unitInterval))
        (fun m ↦ ⟨TauCeti.graphPlan (φ m) (volume : Measure unitInterval), inferInstance⟩)
        atTop (nhds (X := ProbabilityMeasure (unitInterval × unitInterval))
          ⟨π, hπ.isProbabilityMeasure⟩) := by
  have _ : PolishSpace unitInterval := isClosed_Icc.polishSpace
  exact exists_measurePreserving_tendsto_graphPlan hπ

end MapApproximation

end Papers.arxiv_2212_14123
