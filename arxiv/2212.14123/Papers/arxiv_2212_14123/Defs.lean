module

public import PaperLib.Geometry.Convex.MeasureNetwork.Basic

/-!
# Measure Networks, Isomorphisms, and Classical Monge Distance

Paper-local aliases and recalls for the core carriers and basic definitions of `arXiv:2212.14123v3`
(`\label{sec:gromov_monge_distances}`), backed by the general library module
`PaperLib.Geometry.Convex.MeasureNetwork.Basic`: Polish measure networks, Polish metric measure
spaces, strong and weak isomorphisms, couplings, transport maps, and classical Monge $p$-distance.

## Main declarations

- `Papers.«arxiv-2212.14123».MeasureNetwork`,
  `Papers.«arxiv-2212.14123».PolishMetricMeasureSpace`,
  `Papers.«arxiv-2212.14123».simpleGraphToMeasureNetwork`:
  measure networks, metric measure spaces, one-point spaces, and standard families.
- `Papers.«arxiv-2212.14123».MeasureNetwork.StrongIso`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.AreStronglyIsomorphic`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.AreWeaklyIsomorphic`:
  strong and weak isomorphism of measure networks.
- `Papers.«arxiv-2212.14123».couplings`, `Papers.«arxiv-2212.14123».transportMaps`,
  `Papers.«arxiv-2212.14123».inducedCouplings`, `Papers.«arxiv-2212.14123».mongeEDist`,
  `wassersteinEDist_top_eq_iInf_iSup_support`:
  couplings, deterministic transport plans, classical Monge $p$-distance, and $L^\infty$
  Wasserstein support-supremum formula.

## Source correspondence

- Section (`\label{sec:gromov_monge_distances}`): `\label{def:measure_network}`,
  `\label{ex:mm-spaces}`, `\label{def:weak_isomorphism}`, `\label{def:couplings}`.
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Measure Networks and Metric Measure Spaces -/

/-- A **measure network** `(X, ω_X, μ_X)`, alias for `MeasureTheory.MeasureNetwork`. -/
abbrev MeasureNetwork : Type (u + 1) := MeasureTheory.MeasureNetwork.{u}

namespace MeasureNetwork

/-- The network function is a.e. strongly measurable with respect to `X.mu.prod X.mu`. -/
theorem aestronglyMeasurable_omega (X : MeasureNetwork.{u}) :
    AEStronglyMeasurable X.omega (X.mu.prod X.mu) :=
  MeasureTheory.MeasureNetwork.aestronglyMeasurable_omega X

theorem support_mu_eq_univ (X : MeasureNetwork.{u}) : X.mu.support = Set.univ :=
  MeasureTheory.MeasureNetwork.support_mu_eq_univ X

section OfSupportEqUniv
variable (α : Type u) [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  (ω : α × α → ℝ) (hω : Measurable ω) (μ : Measure α) [IsProbabilityMeasure μ]
  (hsupp : μ.support = Set.univ)

/-- Construct a `MeasureNetwork` from full-support equality `μ.support = Set.univ`. -/
abbrev ofSupportEqUniv : MeasureNetwork.{u} :=
  MeasureTheory.MeasureNetwork.ofSupportEqUniv α ω hω μ hsupp

theorem ofSupportEqUniv_carrier : (ofSupportEqUniv α ω hω μ hsupp).Carrier = α := rfl
theorem ofSupportEqUniv_omega : (ofSupportEqUniv α ω hω μ hsupp).omega = ω := rfl
theorem ofSupportEqUniv_mu : (ofSupportEqUniv α ω hω μ hsupp).mu = μ := rfl
end OfSupportEqUniv

/-- The canonical one-point measure network `∗` on `ULift Unit` with Dirac measure and zero
network function. -/
abbrev point : MeasureNetwork.{u} := MeasureTheory.MeasureNetwork.point.{u}

theorem point_omega (q : point.{u} × point.{u}) : point.{u}.omega q = 0 := rfl
theorem point_mu : point.{u}.mu = Measure.dirac (ULift.up ()) := rfl

section OfPseudoMetricSpace
variable (α : Type u) [PseudoMetricSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  (μ : Measure α) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- A Polish pseudometric space with a fully supported Borel probability measure defines a measure
network with network function `dist`. -/
abbrev ofPseudoMetricSpace : MeasureNetwork.{u} :=
  MeasureTheory.MeasureNetwork.ofPseudoMetricSpace α μ

theorem ofPseudoMetricSpace_omega : (ofPseudoMetricSpace α μ).omega = fun q ↦ dist q.1 q.2 := rfl
theorem ofPseudoMetricSpace_mu : (ofPseudoMetricSpace α μ).mu = μ := rfl
end OfPseudoMetricSpace

section OfFiniteUniform
variable (V : Type u) [Fintype V] [Nonempty V] [TopologicalSpace V] [DiscreteTopology V]
  [MeasurableSpace V] [BorelSpace V] (K : V × V → ℝ)

/-- Any kernel `K : V × V → ℝ` on a nonempty finite discrete vertex type `V` defines a measure
network under the uniform probability measure on `V`. -/
abbrev ofFiniteUniform : MeasureNetwork.{u} :=
  MeasureTheory.MeasureNetwork.ofFiniteUniform V K

theorem ofFiniteUniform_omega : (ofFiniteUniform V K).omega = K := rfl
theorem ofFiniteUniform_mu :
    (ofFiniteUniform V K).mu = Measure.uniformOfFinset (Finset.univ : Finset V) := rfl
end OfFiniteUniform

end MeasureNetwork

section SimpleGraph
variable {V : Type u} [Fintype V] [Nonempty V] [TopologicalSpace V] [DiscreteTopology V]
  [MeasurableSpace V] [BorelSpace V] (G : SimpleGraph V)

/-- A finite simple graph `G` on a nonempty discrete vertex set `V` defines a measure network with
uniform vertex weights and `{0, 1}`-valued adjacency kernel. -/
abbrev simpleGraphToMeasureNetwork : MeasureNetwork.{u} :=
  MeasureTheory.simpleGraphToMeasureNetwork G

theorem simpleGraphToMeasureNetwork_omega_eq_one_iff (u v : V) :
    (simpleGraphToMeasureNetwork G).omega (u, v) = 1 ↔ G.Adj u v :=
  MeasureTheory.simpleGraphToMeasureNetwork_omega_eq_one_iff G u v

theorem simpleGraphToMeasureNetwork_omega_eq_zero_iff (u v : V) :
    (simpleGraphToMeasureNetwork G).omega (u, v) = 0 ↔ ¬ G.Adj u v :=
  MeasureTheory.simpleGraphToMeasureNetwork_omega_eq_zero_iff G u v
end SimpleGraph

/-- A **metric measure space** `(M, d_M, μ_M)` in the Polish class, alias for
`MeasureTheory.PolishMetricMeasureSpace`. -/
abbrev PolishMetricMeasureSpace : Type (u + 1) := MeasureTheory.PolishMetricMeasureSpace.{u}

namespace PolishMetricMeasureSpace

theorem support_mu_eq_univ (M : PolishMetricMeasureSpace.{u}) : M.mu.support = Set.univ :=
  MeasureTheory.PolishMetricMeasureSpace.support_mu_eq_univ M

section OfSupportEqUniv
variable (α : Type u) [MetricSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  (μ : Measure α) [IsProbabilityMeasure μ] (hsupp : μ.support = Set.univ)

/-- Construct a `PolishMetricMeasureSpace` from full-support equality `μ.support = Set.univ`. -/
abbrev ofSupportEqUniv : PolishMetricMeasureSpace.{u} :=
  MeasureTheory.PolishMetricMeasureSpace.ofSupportEqUniv α μ hsupp

theorem ofSupportEqUniv_carrier : (ofSupportEqUniv α μ hsupp).Carrier = α := rfl
theorem ofSupportEqUniv_mu : (ofSupportEqUniv α μ hsupp).mu = μ := rfl
end OfSupportEqUniv

/-- View a Polish metric measure space `(M, d_M, μ_M)` as a measure network with `ω = dist`. -/
abbrev toMeasureNetwork (M : PolishMetricMeasureSpace.{u}) : MeasureNetwork.{u} :=
  MeasureTheory.PolishMetricMeasureSpace.toMeasureNetwork M

theorem toMeasureNetwork_carrier (M : PolishMetricMeasureSpace.{u}) :
    M.toMeasureNetwork.Carrier = M.Carrier := rfl

theorem toMeasureNetwork_omega (M : PolishMetricMeasureSpace.{u}) :
    M.toMeasureNetwork.omega = fun q ↦ dist q.1 q.2 := rfl

theorem toMeasureNetwork_mu (M : PolishMetricMeasureSpace.{u}) :
    M.toMeasureNetwork.mu = M.mu := rfl

/-- The canonical one-point metric measure space `∗` on `ULift Unit` with Dirac measure. -/
abbrev point : PolishMetricMeasureSpace.{u} := MeasureTheory.PolishMetricMeasureSpace.point.{u}

theorem point_mu : point.{u}.mu = Measure.dirac (ULift.up ()) := rfl

theorem point_toMeasureNetwork_omega (q : point.{u} × point.{u}) :
    point.{u}.toMeasureNetwork.omega q = 0 :=
  MeasureTheory.PolishMetricMeasureSpace.point_toMeasureNetwork_omega q

end PolishMetricMeasureSpace

/-! ### Strong and Weak Isomorphism of Measure Networks -/

namespace MeasureNetwork

/-- A **strong isomorphism** between measure networks `X` and `Y`, alias for
`MeasureTheory.MeasureNetwork.StrongIso`. -/
abbrev StrongIso (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :=
  MeasureTheory.MeasureNetwork.StrongIso X Y

namespace StrongIso
section Basic
variable {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} {Z : MeasureNetwork.{w}}

theorem coe_toEquiv (f : X.StrongIso Y) : (f.toEquiv : X → Y) = f := rfl

theorem ext {f g : X.StrongIso Y} (h : ∀ x, f x = g x) : f = g :=
  MeasureTheory.MeasureNetwork.StrongIso.ext h

/-- A strong isomorphism is measure-preserving. -/
theorem measurePreserving (f : X.StrongIso Y) : MeasurePreserving f X.mu Y.mu :=
  MeasureTheory.MeasureNetwork.StrongIso.measurePreserving f

theorem omega_apply (f : X.StrongIso Y) (x x' : X) :
    Y.omega (f x, f x') = X.omega (x, x') := f.omega_eq x x'

/-- Identity strong isomorphism of a measure network with itself. -/
abbrev refl (X : MeasureNetwork.{u}) : X.StrongIso X :=
  MeasureTheory.MeasureNetwork.StrongIso.refl X

theorem refl_apply (X : MeasureNetwork.{u}) (x : X) : StrongIso.refl X x = x :=
  MeasureTheory.MeasureNetwork.StrongIso.refl_apply X x

/-- Inverse of a strong isomorphism. -/
abbrev symm (f : X.StrongIso Y) : Y.StrongIso X :=
  MeasureTheory.MeasureNetwork.StrongIso.symm f

theorem symm_apply_apply (f : X.StrongIso Y) (x : X) : f.symm (f x) = x :=
  MeasureTheory.MeasureNetwork.StrongIso.symm_apply_apply f x

theorem apply_symm_apply (f : X.StrongIso Y) (y : Y) : f (f.symm y) = y :=
  MeasureTheory.MeasureNetwork.StrongIso.apply_symm_apply f y

/-- Composition of strong isomorphisms. -/
abbrev trans (f : X.StrongIso Y) (g : Y.StrongIso Z) : X.StrongIso Z :=
  MeasureTheory.MeasureNetwork.StrongIso.trans f g

theorem trans_apply (f : X.StrongIso Y) (g : Y.StrongIso Z) (x : X) :
    f.trans g x = g (f x) :=
  MeasureTheory.MeasureNetwork.StrongIso.trans_apply f g x

/-- Construct a strong isomorphism from a measurable equivalence preserving measure and kernel. -/
abbrev ofMeasurableEquiv (e : X ≃ᵐ Y) (hμ : MeasurePreserving e X.mu Y.mu)
    (hω : ∀ x x', Y.omega (e x, e x') = X.omega (x, x')) : X.StrongIso Y :=
  MeasureTheory.MeasureNetwork.StrongIso.ofMeasurableEquiv e hμ hω

end Basic
end StrongIso

/-- Two measure networks `X` and `Y` are **strongly isomorphic** if `Nonempty (X.StrongIso Y)`. -/
abbrev AreStronglyIsomorphic (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) : Prop :=
  MeasureTheory.MeasureNetwork.AreStronglyIsomorphic X Y

theorem areStronglyIsomorphic_def (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    X.AreStronglyIsomorphic Y = Nonempty (X.StrongIso Y) :=
  MeasureTheory.MeasureNetwork.areStronglyIsomorphic_def X Y

theorem areStronglyIsomorphic_iff {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} :
    X.AreStronglyIsomorphic Y ↔
      ∃ e : X ≃ Y, MeasurePreserving e X.mu Y.mu ∧ MeasurePreserving e.symm Y.mu X.mu ∧
        ∀ x x', Y.omega (e x, e x') = X.omega (x, x') :=
  MeasureTheory.MeasureNetwork.areStronglyIsomorphic_iff

/-- Strong isomorphism of measure networks is reflexive. -/
theorem AreStronglyIsomorphic.refl (X : MeasureNetwork.{u}) : X.AreStronglyIsomorphic X :=
  MeasureTheory.MeasureNetwork.AreStronglyIsomorphic.refl X

/-- Strong isomorphism of measure networks is symmetric. -/
theorem AreStronglyIsomorphic.symm {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (h : X.AreStronglyIsomorphic Y) : Y.AreStronglyIsomorphic X :=
  MeasureTheory.MeasureNetwork.AreStronglyIsomorphic.symm h

/-- Strong isomorphism of measure networks is transitive. -/
theorem AreStronglyIsomorphic.trans {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    {Z : MeasureNetwork.{w}} (hXY : X.AreStronglyIsomorphic Y) (hYZ : Y.AreStronglyIsomorphic Z) :
    X.AreStronglyIsomorphic Z :=
  MeasureTheory.MeasureNetwork.AreStronglyIsomorphic.trans hXY hYZ

/-- Measure networks `X` and `Y` are **weakly isomorphic** if there exists a Borel probability
space `(Z, μ_Z)` with measure-preserving maps `φ_X : Z → X` and `φ_Y : Z → Y` matching kernels
almost everywhere. -/
abbrev AreWeaklyIsomorphic (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) : Prop :=
  MeasureTheory.MeasureNetwork.AreWeaklyIsomorphic X Y

theorem areWeaklyIsomorphic_def (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    X.AreWeaklyIsomorphic Y =
      ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
        (μZ : Measure Z) (_ : IsProbabilityMeasure μZ) (φX : Z → X) (φY : Z → Y),
        MeasurePreserving φX μZ X.mu ∧ MeasurePreserving φY μZ Y.mu ∧
        ∀ᵐ q ∂(μZ.prod μZ), X.omega (φX q.1, φX q.2) = Y.omega (φY q.1, φY q.2) :=
  MeasureTheory.MeasureNetwork.areWeaklyIsomorphic_def X Y

/-- Weak isomorphism of measure networks is equivalent to `TauCeti.AreWeaklyIsomorphicKernels`. -/
theorem areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) :
    X.AreWeaklyIsomorphic Y ↔ TauCeti.AreWeaklyIsomorphicKernels X.mu X.omega Y.mu Y.omega :=
  MeasureTheory.MeasureNetwork.areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels X Y

/-- Weak isomorphism of measure networks is reflexive. -/
theorem AreWeaklyIsomorphic.refl (X : MeasureNetwork.{u}) : X.AreWeaklyIsomorphic X :=
  MeasureTheory.MeasureNetwork.AreWeaklyIsomorphic.refl X

/-- Weak isomorphism of measure networks is symmetric. -/
theorem AreWeaklyIsomorphic.symm {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (h : X.AreWeaklyIsomorphic Y) : Y.AreWeaklyIsomorphic X :=
  MeasureTheory.MeasureNetwork.AreWeaklyIsomorphic.symm h

/-- Weak isomorphism of measure networks is transitive. -/
theorem AreWeaklyIsomorphic.trans {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    {Z : MeasureNetwork.{w}} (hXY : X.AreWeaklyIsomorphic Y) (hYZ : Y.AreWeaklyIsomorphic Z) :
    X.AreWeaklyIsomorphic Z :=
  MeasureTheory.MeasureNetwork.AreWeaklyIsomorphic.trans hXY hYZ

/-- Every strong isomorphism induces a weak isomorphism of measure networks. -/
theorem StrongIso.areWeaklyIsomorphic {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : X.StrongIso Y) : X.AreWeaklyIsomorphic Y :=
  MeasureTheory.MeasureNetwork.StrongIso.areWeaklyIsomorphic f

/-- Strongly isomorphic measure networks are weakly isomorphic. -/
theorem AreStronglyIsomorphic.areWeaklyIsomorphic {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (h : X.AreStronglyIsomorphic Y) : X.AreWeaklyIsomorphic Y :=
  MeasureTheory.MeasureNetwork.AreStronglyIsomorphic.areWeaklyIsomorphic h

end MeasureNetwork

/-! ### Couplings, Transport Maps, and Classical Wasserstein & Monge Distances -/

section Couplings
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The collection `C(μ, ν)` of all couplings of `μ` and `ν`. -/
abbrev couplings (μ : Measure α) (ν : Measure β) : Set (Measure (α × β)) :=
  MeasureTheory.couplings μ ν

theorem couplings_def (μ : Measure α) (ν : Measure β) :
    couplings μ ν = {π | TauCeti.IsCoupling π μ ν} :=
  MeasureTheory.couplings_def μ ν

theorem mem_couplings_iff {μ : Measure α} {ν : Measure β} {π : Measure (α × β)} :
    π ∈ couplings μ ν ↔ TauCeti.IsCoupling π μ ν :=
  MeasureTheory.mem_couplings_iff

/-- For probability measures `μ` and `ν`, `C(μ, ν)` is always nonempty via `μ.prod ν`. -/
theorem couplings_nonempty (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] : (couplings μ ν).Nonempty :=
  MeasureTheory.couplings_nonempty μ ν

/-- The collection `T(μ, ν)` of all measure-preserving mappings from `(α, μ)` to `(β, ν)`. -/
abbrev transportMaps (μ : Measure α) (ν : Measure β) : Set (α → β) :=
  MeasureTheory.transportMaps μ ν

theorem transportMaps_def (μ : Measure α) (ν : Measure β) :
    transportMaps μ ν = {φ | MeasurePreserving φ μ ν} :=
  MeasureTheory.transportMaps_def μ ν

theorem mem_transportMaps_iff {μ : Measure α} {ν : Measure β} {φ : α → β} :
    φ ∈ transportMaps μ ν ↔ MeasurePreserving φ μ ν :=
  MeasureTheory.mem_transportMaps_iff

/-- The collection `T_#(μ, ν) = {π_φ | φ ∈ T(μ, ν)}` of couplings induced by transport maps. -/
abbrev inducedCouplings (μ : Measure α) (ν : Measure β) : Set (Measure (α × β)) :=
  MeasureTheory.inducedCouplings μ ν

theorem inducedCouplings_def (μ : Measure α) (ν : Measure β) :
    inducedCouplings μ ν = (fun φ ↦ TauCeti.graphPlan φ μ) '' transportMaps μ ν :=
  MeasureTheory.inducedCouplings_def μ ν

theorem mem_inducedCouplings_iff {μ : Measure α} {ν : Measure β} {π : Measure (α × β)} :
    π ∈ inducedCouplings μ ν ↔ ∃ φ, MeasurePreserving φ μ ν ∧ TauCeti.graphPlan φ μ = π :=
  MeasureTheory.mem_inducedCouplings_iff

/-- Induced couplings are couplings: `T_#(μ, ν) ⊆ C(μ, ν)`. -/
theorem inducedCouplings_subset_couplings (μ : Measure α) (ν : Measure β) :
    inducedCouplings μ ν ⊆ couplings μ ν :=
  MeasureTheory.inducedCouplings_subset_couplings μ ν

/-- `T(δ_{x₀}, (1/2)(δ_{y₀} + δ_{y₁})) = ∅` when `y₀ ≠ y₁`. -/
theorem transportMaps_dirac_twoPoint_eq_empty [MeasurableSingletonClass β] (x₀ : α) {y₀ y₁ : β}
    (hy : y₀ ≠ y₁) :
    transportMaps (Measure.dirac x₀) ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac y₀ + Measure.dirac y₁)) = ∅ :=
  MeasureTheory.transportMaps_dirac_twoPoint_eq_empty x₀ hy

/-- `T_#(δ_{x₀}, (1/2)(δ_{y₀} + δ_{y₁})) = ∅` when `y₀ ≠ y₁`. -/
theorem inducedCouplings_dirac_twoPoint_eq_empty [MeasurableSingletonClass β] (x₀ : α) {y₀ y₁ : β}
    (hy : y₀ ≠ y₁) :
    inducedCouplings (Measure.dirac x₀)
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac y₀ + Measure.dirac y₁)) = ∅ :=
  MeasureTheory.inducedCouplings_dirac_twoPoint_eq_empty x₀ hy

end Couplings

section ClassicalMonge
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- The classical **Monge `p`-distance** `M_p(μ, ν)` between measures `μ` and `ν` on `Z`. -/
abbrev mongeEDist (p : ℝ≥0∞) (μ ν : Measure Z) : ℝ≥0∞ :=
  MeasureTheory.mongeEDist p μ ν

theorem mongeEDist_def (p : ℝ≥0∞) (μ ν : Measure Z) :
    mongeEDist p μ ν = ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν),
      eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) :=
  MeasureTheory.mongeEDist_def p μ ν

/-- Every measure-preserving map `φ` bounds `mongeEDist` from above. -/
theorem mongeEDist_le {p : ℝ≥0∞} {μ ν : Measure Z} {φ : Z → Z} (hφ : MeasurePreserving φ μ ν) :
    mongeEDist p μ ν ≤ eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) :=
  MeasureTheory.mongeEDist_le hφ

/-- A bound valid on every measure-preserving map bounds `mongeEDist` from below. -/
theorem le_mongeEDist {p a : ℝ≥0∞} {μ ν : Measure Z}
    (h : ∀ φ, MeasurePreserving φ μ ν →
      a ≤ eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ)) :
    a ≤ mongeEDist p μ ν :=
  MeasureTheory.le_mongeEDist h

theorem mongeEDist_lt_iff {p a : ℝ≥0∞} {μ ν : Measure Z} :
    mongeEDist p μ ν < a ↔ ∃ φ, MeasurePreserving φ μ ν ∧
      eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) < a :=
  MeasureTheory.mongeEDist_lt_iff

/-- `mongeEDist p μ ν` equals the infimum of `‖d_Z‖_{L^p(π)}` over `π ∈ inducedCouplings μ ν`. -/
theorem mongeEDist_eq_iInf_inducedCouplings (p : ℝ≥0∞) (μ ν : Measure Z) :
    mongeEDist p μ ν = ⨅ π ∈ inducedCouplings μ ν, eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p π :=
  MeasureTheory.mongeEDist_eq_iInf_inducedCouplings p μ ν

/-- `W_p(μ, ν) ≤ M_p(μ, ν)` for all `p, μ, ν`. -/
theorem wassersteinEDist_le_mongeEDist (p : ℝ≥0∞) (μ ν : Measure Z) :
    TauCeti.wassersteinEDist p μ ν ≤ mongeEDist p μ ν :=
  MeasureTheory.wassersteinEDist_le_mongeEDist p μ ν

variable [SecondCountableTopology Z] [OpensMeasurableSpace Z]

/-- On a second-countable Borel-compatible pseudometric space, `mongeEDist p μ ν` simplifies to
`⨅ φ ∈ T(μ, ν), ‖z ↦ edist z (φ z)‖_{L^p(μ)}`. -/
theorem mongeEDist_eq_iInf_eLpNorm (p : ℝ≥0∞) (μ ν : Measure Z) :
    mongeEDist p μ ν =
      ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν), eLpNorm (fun z ↦ edist z (φ z)) p μ :=
  MeasureTheory.mongeEDist_eq_iInf_eLpNorm p μ ν

/-- For `0 < p < ⊤` (in particular `1 ≤ p < ⊤`), `mongeEDist p μ ν ^ p.toReal` equals
`TauCeti.mongeCost (edist ^ p.toReal) μ ν`. -/
theorem mongeEDist_rpow_eq_mongeCost {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (μ ν : Measure Z) :
    mongeEDist p μ ν ^ p.toReal =
      TauCeti.mongeCost (fun z : Z × Z ↦ edist z.1 z.2 ^ p.toReal) μ ν :=
  MeasureTheory.mongeEDist_rpow_eq_mongeCost hp0 hp μ ν

/-- Support-supremum formula for `W_∞(μ, ν)`: `⨅ π ∈ C(μ, ν), ⨆ z ∈ π.support, edist z.1 z.2`. -/
theorem wassersteinEDist_top_eq_iInf_iSup_support (μ ν : Measure Z) :
    TauCeti.wassersteinEDist ⊤ μ ν =
      ⨅ (π : Measure (Z × Z)) (_ : TauCeti.IsCoupling π μ ν), ⨆ z ∈ π.support, edist z.1 z.2 :=
  MeasureTheory.wassersteinEDist_top_eq_iInf_iSup_support μ ν

/-- Support-supremum formula for `M_∞(μ, ν)` over `graphPlan φ μ`. -/
theorem mongeEDist_top_eq_iInf_iSup_support (μ ν : Measure Z) :
    mongeEDist ⊤ μ ν = ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν),
      ⨆ z ∈ (TauCeti.graphPlan φ μ).support, edist z.1 z.2 :=
  MeasureTheory.mongeEDist_top_eq_iInf_iSup_support μ ν

end ClassicalMonge

end Papers.arxiv_2212_14123
