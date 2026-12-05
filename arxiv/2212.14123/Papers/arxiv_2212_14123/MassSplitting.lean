module

public import Papers.arxiv_2212_14123.LawvereExamples

import Mathlib.MeasureTheory.Measure.Support

/-!
# Mass Splitting and Gromov-Wasserstein Comparison on Metric Measure Spaces

Formalizes pullback pseudometrics, mass splittings of Polish metric measure spaces into measure
networks, the variational identity `GW_p(X, Y) = inf_Z GM_p(Z, Y)` over mass splittings `Z` of `X`
(`Theorem 3`), and the one-point versus uniform two-point mass-splitting example (`Example 3.11`).

## Main declarations

- `Papers.«arxiv-2212.14123».pullbackDist`, `Papers.«arxiv-2212.14123».pullbackPseudoMetricSpace`,
  `Papers.«arxiv-2212.14123».MassSplitting`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.IsMassSplittingOf`,
  `Papers.«arxiv-2212.14123».gwEDist_eq_iInf_massSplitting`,
  `Papers.«arxiv-2212.14123».gwEDist_eq_iInf_isMassSplittingOf`,
  `Papers.«arxiv-2212.14123».exists_massSplitting_gmEDist_eq_gwEDist`,
  `Papers.«arxiv-2212.14123».twoPointZeroSplitting`,
  `Papers.«arxiv-2212.14123».gmEDist_twoPointZeroSplitting_twoPointUniformMM`.

## Source correspondence

- Section (`\label{sec:gw_as_gm}`, Subsection *The General Metric Measure Space Setting*):
  `\label{thm:monge_wasserstein_comparison}` (`\label{eqn:monge_wasserstein_2}`,
  `\label{eqn:monge_wasserstein_3}`, `\label{eqn:monge_wasserstein_4}`), and the one-point vs.
  two-point mass-splitting example.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u v w

/-! ### Pullback Pseudometrics -/

section PullbackDist

variable {Z : Type*} {X : Type*} [PseudoMetricSpace X]

/-- The **pullback pseudometric** kernel $(\phi^* d_X)(z, z') = d_X(\phi(z), \phi(z'))$ on
`Z × Z` induced by a map `φ : Z → X` into a pseudometric space `X`. -/
def pullbackDist (φ : Z → X) : Z × Z → ℝ :=
  fun q ↦ dist (φ q.1) (φ q.2)

theorem pullbackDist_def (φ : Z → X) :
    pullbackDist φ = fun q ↦ dist (φ q.1) (φ q.2) := rfl

@[simp, grind =]
theorem pullbackDist_apply (φ : Z → X) (z z' : Z) :
    pullbackDist φ (z, z') = dist (φ z) (φ z') := rfl

/-- The `PseudoMetricSpace` structure on `Z` induced by pulling back the pseudometric of `X` along
`φ : Z → X`. -/
@[reducible] def pullbackPseudoMetricSpace (φ : Z → X) : PseudoMetricSpace Z :=
  PseudoMetricSpace.induced φ inferInstance

/-- The distance function of `pullbackPseudoMetricSpace φ` agrees with `pullbackDist φ`. -/
theorem pullbackPseudoMetricSpace_dist (φ : Z → X) (z z' : Z) :
    (pullbackPseudoMetricSpace φ).dist z z' = pullbackDist φ (z, z') := rfl

/-- Vanishing of the pullback pseudometric on the diagonal: $(\phi^* d_X)(z, z) = 0$. -/
theorem pullbackDist_self (φ : Z → X) (z : Z) : pullbackDist φ (z, z) = 0 :=
  dist_self (φ z)

/-- Symmetry of the pullback pseudometric: $(\phi^* d_X)(z, z') = (\phi^* d_X)(z', z)$. -/
theorem pullbackDist_comm (φ : Z → X) (z z' : Z) :
    pullbackDist φ (z, z') = pullbackDist φ (z', z) :=
  dist_comm (φ z) (φ z')

/-- Triangle inequality for the pullback pseudometric. -/
theorem pullbackDist_triangle (φ : Z → X) (z z' z'' : Z) :
    pullbackDist φ (z, z'') ≤ pullbackDist φ (z, z') + pullbackDist φ (z', z'') :=
  dist_triangle (φ z) (φ z') (φ z'')

/-- Nonnegativity of the pullback pseudometric: $0 \le (\phi^* d_X)(z, z')$. -/
theorem pullbackDist_nonneg (φ : Z → X) (z z' : Z) : 0 ≤ pullbackDist φ (z, z') :=
  dist_nonneg

/-- If `φ : Z → X` is continuous, then `pullbackDist φ : Z × Z → ℝ` is continuous. -/
theorem continuous_pullbackDist [TopologicalSpace Z] {φ : Z → X} (hφ : Continuous φ) :
    Continuous (pullbackDist φ) :=
  continuous_dist.comp (hφ.prodMap hφ)

end PullbackDist

/-! ### Mass Splittings of Polish Metric Measure Spaces -/

/-- A **mass splitting** of a Polish metric measure space `M` consists of a measure network `net`
together with a measure-preserving map `rho : net → M` whose pullback pseudometric
`pullbackDist rho` coincides everywhere with the network kernel `net.omega`. -/
structure MassSplitting.{w', u'} (M : PolishMetricMeasureSpace.{u'}) :
    Type (max (w' + 1) u') where
  /-- The underlying Polish measure network $\mathcal{Z}$. -/
  net : MeasureNetwork.{w'}
  /-- The measure-preserving projection $\rho : Z \to M$. -/
  rho : net → M
  /-- Measure preservation $\rho_\# \mu_Z = \mu_M$. -/
  measurePreserving_rho : MeasurePreserving rho net.mu M.mu
  /-- Pointwise identity $\omega_Z(z, z') = (\rho^* d_M)(z, z')$. -/
  omega_eq : ∀ z z' : net, net.omega (z, z') = pullbackDist rho (z, z')

/-- Predicate characterizing when a measure network `Z` is a **mass splitting** of a Polish metric
measure space `M`: there exists a measure-preserving map `ρ : Z → M` with
`Z.omega (z, z') = pullbackDist ρ (z, z')` for all `z, z' : Z`. -/
def MeasureNetwork.IsMassSplittingOf (Z : MeasureNetwork.{w})
    (M : PolishMetricMeasureSpace.{u}) : Prop :=
  ∃ ρ : Z → M, MeasurePreserving ρ Z.mu M.mu ∧ ∀ z z', Z.omega (z, z') = pullbackDist ρ (z, z')

theorem MeasureNetwork.isMassSplittingOf_def (Z : MeasureNetwork.{w})
    (M : PolishMetricMeasureSpace.{u}) :
    Z.IsMassSplittingOf M =
      ∃ ρ : Z → M, MeasurePreserving ρ Z.mu M.mu ∧
        ∀ z z', Z.omega (z, z') = pullbackDist ρ (z, z') := rfl

@[simp, grind =]
theorem MeasureNetwork.isMassSplittingOf_iff {Z : MeasureNetwork.{w}}
    {M : PolishMetricMeasureSpace.{u}} :
    Z.IsMassSplittingOf M ↔
      ∃ ρ : Z → M, MeasurePreserving ρ Z.mu M.mu ∧
        ∀ z z', Z.omega (z, z') = pullbackDist ρ (z, z') := Iff.rfl

/-- Bundle a witness of `Z.IsMassSplittingOf M` into a `MassSplitting M` with underlying network
`Z`. -/
def MeasureNetwork.IsMassSplittingOf.toMassSplitting {Z : MeasureNetwork.{w}}
    {M : PolishMetricMeasureSpace.{u}} (h : Z.IsMassSplittingOf M) : MassSplitting.{w, u} M where
  net := Z
  rho := h.choose
  measurePreserving_rho := h.choose_spec.1
  omega_eq := h.choose_spec.2

@[simp]
theorem MeasureNetwork.IsMassSplittingOf.toMassSplitting_net {Z : MeasureNetwork.{w}}
    {M : PolishMetricMeasureSpace.{u}} (h : Z.IsMassSplittingOf M) :
    h.toMassSplitting.net = Z := rfl

namespace MassSplitting

section Basic

variable {M : PolishMetricMeasureSpace.{u}}

@[simp, grind =]
theorem omega_apply (Z : MassSplitting.{w, u} M) (z z' : Z.net) :
    Z.net.omega (z, z') = pullbackDist Z.rho (z, z') :=
  Z.omega_eq z z'

/-- Function-level equality `Z.net.omega = pullbackDist Z.rho` for a mass splitting `Z`. -/
theorem omega_eq_pullbackDist (Z : MassSplitting.{w, u} M) :
    Z.net.omega = pullbackDist Z.rho :=
  funext fun ⟨z, z'⟩ ↦ Z.omega_eq z z'

/-- The projection `Z.rho` of a mass splitting is measurable. -/
theorem measurable_rho (Z : MassSplitting.{w, u} M) : Measurable Z.rho :=
  Z.measurePreserving_rho.measurable

/-- Every bundled `Z : MassSplitting M` satisfies `Z.net.IsMassSplittingOf M`. -/
theorem isMassSplittingOf (Z : MassSplitting.{w, u} M) : Z.net.IsMassSplittingOf M :=
  ⟨Z.rho, Z.measurePreserving_rho, Z.omega_eq⟩

/-- Every mass splitting `Z` of `M` has zero Gromov-Wasserstein distance to `M` at all exponents
`p`. -/
@[simp]
theorem gwEDist_eq_zero (p : ℝ≥0∞) (Z : MassSplitting.{w, u} M) :
    gwEDist p Z.net M = 0 := by
  have hω : Z.net.omega = M.toMeasureNetwork.omega ∘ Prod.map Z.rho Z.rho := by
    ext ⟨z, z'⟩
    rw [Z.omega_apply, pullbackDist_apply, Function.comp_apply, Prod.map_apply,
      PolishMetricMeasureSpace.toMeasureNetwork_omega]
  rw [gwEDist_def, hω]
  exact TauCeti.gromovWassersteinEDist_comp_prodMap_eq_zero Z.measurePreserving_rho
    M.toMeasureNetwork.aestronglyMeasurable_omega p

/-- Every mass splitting `Z` of `M` is weakly isomorphic to `M` as a measure network. -/
theorem areWeaklyIsomorphic (Z : MassSplitting.{w, u} M) :
    Z.net.AreWeaklyIsomorphic M.toMeasureNetwork :=
  (gwEDist_eq_zero_iff one_ne_zero Z.net M).mp (Z.gwEDist_eq_zero 1)

/-- The canonical identity mass splitting of a Polish metric measure space `M`, given by `M` itself
with `rho = id`. -/
@[reducible] def trivial (M : PolishMetricMeasureSpace.{u}) : MassSplitting.{u, u} M where
  net := M.toMeasureNetwork
  rho := id
  measurePreserving_rho := MeasurePreserving.id M.mu
  omega_eq _ _ := rfl

@[simp]
theorem trivial_net (M : PolishMetricMeasureSpace.{u}) :
    (trivial M).net = M.toMeasureNetwork := rfl

@[simp]
theorem trivial_rho (M : PolishMetricMeasureSpace.{u}) :
    (trivial M).rho = id := rfl

/-- `MassSplitting.{u, u} M` is inhabited by the identity mass splitting `MassSplitting.trivial M`.
-/
instance instInhabited (M : PolishMetricMeasureSpace.{u}) : Inhabited (MassSplitting.{u, u} M) :=
  ⟨trivial M⟩

end Basic

/-- Every Polish metric measure space is a mass splitting of itself via the identity map. -/
theorem PolishMetricMeasureSpace.isMassSplittingOf_self
    (M : PolishMetricMeasureSpace.{u}) : M.toMeasureNetwork.IsMassSplittingOf M :=
  (trivial M).isMassSplittingOf

/-! ### Gromov-Wasserstein Comparison via Mass Splittings -/

section Comparison

variable {M : PolishMetricMeasureSpace.{u}}

/-- For any mass splitting `Z` of `M` and measure-preserving map `φ : Z.net → Y` into a measure
network `Y`, the pushforward coupling `(Z.rho × φ)_# μ_Z` has `p`-distortion equal to the map
`p`-distortion `mapDistortion p Z.net Y φ`. -/
theorem couplingDistortion_map_prodMk (p : ℝ≥0∞) (Z : MassSplitting.{w, u} M)
    {Y : MeasureNetwork.{v}} {φ : Z.net → Y} (hφ : MeasurePreserving φ Z.net.mu Y.mu) :
    couplingDistortion p M Y (Z.net.mu.map fun z ↦ (Z.rho z, φ z)) =
      mapDistortion p Z.net Y φ := by
  rw [couplingDistortion_def]
  have hpush := TauCeti.gromovWassersteinDistortion_map_prodMk Z.measurePreserving_rho hφ
    M.toMeasureNetwork.aestronglyMeasurable_omega Y.aestronglyMeasurable_omega p
  rw [hpush, mapDistortion_eq_eLpNorm hφ.measurable p]
  congr 1; ext ⟨z, z'⟩
  rw [Z.omega_apply, pullbackDist_apply, PolishMetricMeasureSpace.toMeasureNetwork_omega]

/-- For every mass splitting `Z` of `M` and measure network `Y`,
`gwEDist p M Y ≤ gmEDist p Z.net Y`. -/
theorem gwEDist_le_gmEDist (p : ℝ≥0∞) (Z : MassSplitting.{w, u} M) (Y : MeasureNetwork.{v}) :
    gwEDist p M Y ≤ gmEDist p Z.net Y := by
  refine le_gmEDist fun φ hφ ↦ ?_
  have hπ : TauCeti.IsCoupling (Z.net.mu.map fun z ↦ (Z.rho z, φ z))
      M.toMeasureNetwork.mu Y.mu :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving Z.measurePreserving_rho hφ
  exact (gwEDist_le hπ).trans_eq (Z.couplingDistortion_map_prodMk p hφ)

private theorem map_subtype_val_comap_support {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] (π : Measure α) :
    (π.comap (Subtype.val : π.support → α)).map Subtype.val = π :=
  (map_comap_subtype_coe Measure.isClosed_support.measurableSet π).trans
    (Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae)

/-- The **support mass splitting** of `M` associated to a coupling `π` of `M.mu` and `Y.mu`, with
carrier `π.support ⊆ M × Y`, restricted measure `π.comap Subtype.val`, first-coordinate projection
`z ↦ z.1.1`, and pullback network kernel. -/
def ofCoupling (M : PolishMetricMeasureSpace.{u}) (Y : MeasureNetwork.{v}) (π : Measure (M × Y))
    (hπ : TauCeti.IsCoupling π M.mu Y.mu) : MassSplitting.{max u v, u} M :=
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have _ : PolishSpace π.support := Measure.isClosed_support.polishSpace
  let μS : Measure π.support := π.comap Subtype.val
  have hmap : μS.map Subtype.val = π :=
    (map_comap_subtype_coe Measure.isClosed_support.measurableSet π).trans
      (Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae)
  have _ : IsProbabilityMeasure μS := ⟨by
    have huniv : μS Set.univ = (μS.map Subtype.val) Set.univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, hmap, measure_univ]⟩
  have _ : μS.IsOpenPosMeasure := ⟨fun U hU ⟨⟨z, hz⟩, hzU⟩ ↦ by
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    have hO_pos : 0 < π O := (Measure.mem_support_iff_forall z).mp hz O (hO.mem_nhds hzU)
    have hmu_eq : μS (Subtype.val ⁻¹' O) = π O :=
      (Measure.map_apply measurable_subtype_coe hO.measurableSet).symm.trans (congrArg (· O) hmap)
    exact (hmu_eq ▸ hO_pos).ne'⟩
  let ρ : π.support → M := fun z ↦ z.1.1
  have hρ_cont : Continuous ρ := continuous_fst.comp continuous_subtype_val
  let net : MeasureNetwork.{max u v} :=
    { Carrier := π.support
      omega := pullbackDist ρ
      measurable_omega := (continuous_pullbackDist hρ_cont).measurable
      mu := μS }
  have hval : MeasurePreserving (Subtype.val : π.support → M × Y) μS π :=
    ⟨measurable_subtype_coe, hmap⟩
  { net := net
    rho := ρ
    measurePreserving_rho := hπ.measurePreserving_fst.comp hval
    omega_eq := fun _ _ ↦ rfl }

/-- Second-coordinate projection `φ : (ofCoupling M Y π hπ).net → Y` sending `z ∈ π.support` to
`z.1.2`. -/
def ofCouplingSnd (M : PolishMetricMeasureSpace.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu) :
    (ofCoupling M Y π hπ).net → Y :=
  fun z ↦ z.1.2

@[simp]
theorem ofCoupling_rho_apply (M : PolishMetricMeasureSpace.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu)
    (z : (ofCoupling M Y π hπ).net) :
    (ofCoupling M Y π hπ).rho z = z.1.1 := rfl

@[simp]
theorem ofCouplingSnd_apply (M : PolishMetricMeasureSpace.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu)
    (z : (ofCoupling M Y π hπ).net) :
    ofCouplingSnd M Y π hπ z = z.1.2 := rfl

/-- The second-coordinate projection `ofCouplingSnd M Y π hπ` is measure-preserving from
`(ofCoupling M Y π hπ).net.mu` to `Y.mu`. -/
theorem measurePreserving_ofCouplingSnd (M : PolishMetricMeasureSpace.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu) :
    MeasurePreserving (ofCouplingSnd M Y π hπ) (ofCoupling M Y π hπ).net.mu Y.mu := by
  have hval : MeasurePreserving (Subtype.val : π.support → M × Y)
      (ofCoupling M Y π hπ).net.mu π :=
    ⟨measurable_subtype_coe, map_subtype_val_comap_support π⟩
  exact hπ.measurePreserving_snd.comp hval

/-- Pushing `(ofCoupling M Y π hπ).net.mu` forward along `(rho, ofCouplingSnd)` recovers the
coupling `π`. -/
theorem map_prodMk_ofCoupling (M : PolishMetricMeasureSpace.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu) :
    (ofCoupling M Y π hπ).net.mu.map
      (fun z ↦ ((ofCoupling M Y π hπ).rho z, ofCouplingSnd M Y π hπ z)) = π :=
  map_subtype_val_comap_support π

/-- The map `p`-distortion of `ofCouplingSnd M Y π hπ` equals the coupling `p`-distortion of `π`.
-/
theorem mapDistortion_ofCouplingSnd (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (Y : MeasureNetwork.{v}) (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu) :
    mapDistortion p (ofCoupling M Y π hπ).net Y (ofCouplingSnd M Y π hπ) =
      couplingDistortion p M Y π := by
  rw [← (ofCoupling M Y π hπ).couplingDistortion_map_prodMk p
    (measurePreserving_ofCouplingSnd M Y π hπ), map_prodMk_ofCoupling]

/-- For every coupling `π` of `M.mu` and `Y.mu`, the Gromov-Monge `p`-distance from
`(ofCoupling M Y π hπ).net` to `Y` is at most `couplingDistortion p M Y π`. -/
theorem gmEDist_ofCoupling_le (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (Y : MeasureNetwork.{v}) (π : Measure (M × Y)) (hπ : TauCeti.IsCoupling π M.mu Y.mu) :
    gmEDist p (ofCoupling M Y π hπ).net Y ≤ couplingDistortion p M Y π :=
  (gmEDist_le (measurePreserving_ofCouplingSnd M Y π hπ)).trans_eq
    (mapDistortion_ofCouplingSnd p M Y π hπ)

end Comparison

end MassSplitting

/-- For any Polish metric measure spaces `M` and `N` and any exponent `p : ℝ≥0∞`, there exists a
mass splitting `Z` of `M` attaining `gmEDist p Z.net N = gwEDist p M N`. -/
theorem exists_massSplitting_gmEDist_eq_gwEDist (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    ∃ Z : MassSplitting.{max u v, u} M, gmEDist p Z.net N = gwEDist p M N := by
  obtain ⟨π, hπ, hopt⟩ := exists_isCoupling_couplingDistortion_eq_gwEDist p M N
  refine ⟨MassSplitting.ofCoupling M N π hπ, le_antisymm ?_
    ((MassSplitting.ofCoupling M N π hπ).gwEDist_le_gmEDist p N)⟩
  exact (MassSplitting.gmEDist_ofCoupling_le p M N π hπ).trans_eq hopt

/-- **Gromov-Wasserstein vs. Gromov-Monge Comparison via Mass Splittings**:
for any Polish metric measure spaces `M` and `N` and
any exponent `p : ℝ≥0∞`, the Gromov-Wasserstein `p`-distance `gwEDist p M N` equals the infimum of
`gmEDist p Z.net N` over all mass splittings `Z : MassSplitting.{max u v, u} M`. -/
theorem gwEDist_eq_iInf_massSplitting (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    gwEDist p M N = ⨅ Z : MassSplitting.{max u v, u} M, gmEDist p Z.net N := by
  refine le_antisymm (le_iInf fun Z ↦ Z.gwEDist_le_gmEDist p N) ?_
  refine le_gwEDist fun π hπ ↦ ?_
  exact (iInf_le (fun Z : MassSplitting.{max u v, u} M ↦ gmEDist p Z.net N)
    (MassSplitting.ofCoupling M N π hπ)).trans (MassSplitting.gmEDist_ofCoupling_le p M N π hπ)

/-- Same-universe specialization of `gwEDist_eq_iInf_massSplitting`:
for Polish metric measure spaces `M` and `N` in the
same universe `u`, `gwEDist p M N = ⨅ Z : MassSplitting.{u, u} M, gmEDist p Z.net N`. -/
theorem gwEDist_eq_iInf_massSplitting_sameUniv (p : ℝ≥0∞) (M N : PolishMetricMeasureSpace.{u}) :
    gwEDist p M N = ⨅ Z : MassSplitting.{u, u} M, gmEDist p Z.net N :=
  gwEDist_eq_iInf_massSplitting p M N

/-- Predicate-infimum formulation of `gwEDist_eq_iInf_massSplitting`: for Polish metric
measure spaces `M` and `N` in universe `u`, `gwEDist p M N` equals the infimum of `gmEDist p Z N`
over all measure networks `Z : MeasureNetwork.{u}` satisfying `Z.IsMassSplittingOf M`. -/
theorem gwEDist_eq_iInf_isMassSplittingOf (p : ℝ≥0∞) (M N : PolishMetricMeasureSpace.{u}) :
    gwEDist p M N = ⨅ (Z : MeasureNetwork.{u}) (_ : Z.IsMassSplittingOf M), gmEDist p Z N := by
  refine le_antisymm (le_iInf₂ fun Z hZ ↦ hZ.toMassSplitting.gwEDist_le_gmEDist p N) ?_
  rw [gwEDist_eq_iInf_massSplitting_sameUniv p M N]
  exact le_iInf fun S ↦ iInf₂_le S.net S.isMassSplittingOf

/-! ### Concrete One-Point vs. Uniform Two-Point Mass-Splitting Example -/

/-- Explicit two-point zero-kernel mass splitting of the one-point metric measure space
`PolishMetricMeasureSpace.point.{0}`, supported on `Fin 2` with uniform weights `1/2` and network
kernel identically `0`. -/
@[reducible] def twoPointZeroSplitting : MassSplitting.{0, 0} PolishMetricMeasureSpace.point.{0} :=
  let net := MeasureNetwork.ofFiniteUniform (Fin 2) (fun _ ↦ (0 : ℝ))
  have _ : IsProbabilityMeasure net.mu := net.isProbabilityMeasure
  have hmp : MeasurePreserving (fun _ : Fin 2 ↦ (ULift.up () : PolishMetricMeasureSpace.point.{0}))
      net.mu PolishMetricMeasureSpace.point.{0}.mu :=
    ⟨measurable_const, by
      rw [PolishMetricMeasureSpace.point_mu, Measure.map_const, measure_univ, one_smul]⟩
  { net := net
    rho := fun _ ↦ ULift.up ()
    measurePreserving_rho := hmp
    omega_eq := fun _ _ ↦ by
      rw [MeasureNetwork.ofFiniteUniform_omega, pullbackDist_apply, dist_self] }

theorem twoPointZeroSplitting_net :
    twoPointZeroSplitting.net = MeasureNetwork.ofFiniteUniform (Fin 2) (fun _ ↦ (0 : ℝ)) := rfl

theorem twoPointZeroSplitting_rho :
    twoPointZeroSplitting.rho = fun _ ↦ ULift.up () := rfl

@[simp]
theorem twoPointZeroSplitting_omega (i j : Fin 2) :
    twoPointZeroSplitting.net.omega (i, j) = 0 := rfl

/-- First point `0` of `twoPointUniformMM`. -/
def twoPointUniformZero : twoPointUniformMM.{u} :=
  ULift.up ⟨0, Or.inl rfl⟩

/-- Second point `1` of `twoPointUniformMM`. -/
def twoPointUniformOne : twoPointUniformMM.{u} :=
  ULift.up ⟨1, Or.inr (Set.mem_singleton 1)⟩

private theorem twoPointUniformZero_ne_one :
    twoPointUniformZero.{u} ≠ twoPointUniformOne.{u} := by
  intro h
  have h' : (0 : ℝ) = 1 := congrArg (fun z ↦ z.down.1) h
  norm_num at h'

private theorem dist_twoPointUniformZero_one :
    dist twoPointUniformZero.{u} twoPointUniformOne.{u} = 1 := by
  change dist (ULift.up (⟨0, _⟩ : ({(0 : ℝ), 1} : Set ℝ))) (ULift.up ⟨1, _⟩) = 1
  rw [ULift.dist_eq, Subtype.dist_eq, Real.dist_eq]
  norm_num

/-- Explicit bijection `Fin 2 ≃ twoPointUniformMM.{0}` sending `0 ↦ 0` and `1 ↦ 1`. -/
def twoPointUniformEquiv : Fin 2 ≃ twoPointUniformMM.{0} where
  toFun i := if i = 0 then twoPointUniformZero.{0} else twoPointUniformOne.{0}
  invFun y := @ite _ (y.down.1 = 0) (Classical.propDecidable _) 0 1
  left_inv i := by
    fin_cases i <;> simp [twoPointUniformZero, twoPointUniformOne]
  right_inv y := by
    rcases y with ⟨⟨x, hx⟩⟩
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    rcases hx' with rfl | rfl <;> simp [twoPointUniformZero, twoPointUniformOne]

@[simp]
theorem twoPointUniformEquiv_zero :
    twoPointUniformEquiv 0 = twoPointUniformZero.{0} := rfl

@[simp]
theorem twoPointUniformEquiv_one :
    twoPointUniformEquiv 1 = twoPointUniformOne.{0} := rfl

private theorem twoPointZeroSplitting_mu_eq :
    twoPointZeroSplitting.net.mu =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : Fin 2) + Measure.dirac 1) := by
  change Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) = _
  rw [Measure.uniformOfFinset, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
  exact (smul_add (2 : ℝ≥0∞)⁻¹ (Measure.dirac 0) (Measure.dirac 1)).symm

/-- The bijection `twoPointUniformEquiv` is measure-preserving from `twoPointZeroSplitting.net.mu`
to `twoPointUniformMM.{0}.mu`. -/
theorem measurePreserving_twoPointUniformEquiv :
    MeasurePreserving twoPointUniformEquiv twoPointZeroSplitting.net.mu
      twoPointUniformMM.{0}.mu := by
  have hm : Measurable twoPointUniformEquiv := measurable_of_countable _
  refine ⟨hm, ?_⟩
  rw [twoPointZeroSplitting_mu_eq, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm, twoPointUniformEquiv_zero,
    twoPointUniformEquiv_one]
  rfl

private theorem twoPointZeroSplitting_singleton_mu (i : Fin 2) :
    twoPointZeroSplitting.net.mu {i} = (2 : ℝ≥0∞)⁻¹ := by
  change (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) {i} = (2 : ℝ≥0∞)⁻¹
  simp [Measure.uniformOfFinset_apply_singleton]

private theorem twoPointZeroSplitting_prod_singleton (q : Fin 2 × Fin 2) :
    (twoPointZeroSplitting.net.mu.prod twoPointZeroSplitting.net.mu) {q} = (4 : ℝ≥0∞)⁻¹ := by
  rcases q with ⟨i, j⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, twoPointZeroSplitting_singleton_mu,
    twoPointZeroSplitting_singleton_mu, ← ENNReal.mul_inv (.inl two_ne_zero)
      (.inl ENNReal.ofNat_ne_top)]
  norm_num

private theorem dist_twoPointUniformEquiv_zero_one :
    dist (twoPointUniformEquiv (0 : Fin 2)) (twoPointUniformEquiv 1) = 1 :=
  dist_twoPointUniformZero_one.{0}

private theorem dist_twoPointUniformEquiv_one_zero :
    dist (twoPointUniformEquiv (1 : Fin 2)) (twoPointUniformEquiv 0) = 1 := by
  rw [dist_comm, dist_twoPointUniformEquiv_zero_one]

private theorem uniformOfFinset_fin_two_prod_singleton (q : Fin 2 × Fin 2) :
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))) {q} = (4 : ℝ≥0∞)⁻¹ :=
  twoPointZeroSplitting_prod_singleton q

/-- The map `p`-distortion of `twoPointUniformEquiv` from `twoPointZeroSplitting.net` to
`twoPointUniformMM.{0}` equals `2 ^ (-(1 / p.toReal))` for all `0 < p < ⊤` (in particular
`1 ≤ p < ⊤`). -/
theorem mapDistortion_twoPointZeroSplitting_twoPointUniformMM {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) :
    mapDistortion p twoPointZeroSplitting.net twoPointUniformMM.{0} twoPointUniformEquiv =
      (2 : ℝ≥0∞) ^ (-(1 / p.toReal)) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine (ENNReal.orderIsoRpow p.toReal hr).injective ?_
  rw [ENNReal.orderIsoRpow_apply, ENNReal.orderIsoRpow_apply,
    mapDistortion_rpow_eq_lintegral (X := twoPointZeroSplitting.net) (Y := twoPointUniformMM.{0})
      hp0 hp (measurable_of_countable twoPointUniformEquiv),
    lintegral_fintype]
  change (∑ q : Fin 2 × Fin 2,
    edist (0 : ℝ) (dist (twoPointUniformEquiv q.1) (twoPointUniformEquiv q.2)) ^ p.toReal *
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))) {q}) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h44 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  simp only [uniformOfFinset_fin_two_prod_singleton, dist_self, edist_self,
    ENNReal.zero_rpow_of_pos hr, zero_mul, zero_add, add_zero]
  rw [dist_twoPointUniformEquiv_zero_one, dist_twoPointUniformEquiv_one_zero]
  have hed1 : edist (0 : ℝ) 1 = 1 := by simp
  rw [hed1, ENNReal.one_rpow, one_mul, h44, ← ENNReal.rpow_mul, neg_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_neg_one]

/-- At `p = ⊤`, the map distortion of `twoPointUniformEquiv` from `twoPointZeroSplitting.net` to
`twoPointUniformMM.{0}` is `1`. -/
@[simp]
theorem mapDistortion_twoPointZeroSplitting_twoPointUniformMM_top :
    mapDistortion ⊤ twoPointZeroSplitting.net twoPointUniformMM.{0} twoPointUniformEquiv = 1 := by
  rw [mapDistortion_top_eq_iSup_of_continuous continuous_of_discreteTopology continuous_dist
    continuous_of_discreteTopology]
  change (⨆ q : Fin 2 × Fin 2,
    edist (0 : ℝ) (dist (twoPointUniformEquiv q.1) (twoPointUniformEquiv q.2))) = 1
  refine le_antisymm (iSup_le fun ⟨i, j⟩ ↦ ?_) ?_
  · fin_cases i <;> fin_cases j
    · simp
    · dsimp; rw [dist_twoPointUniformEquiv_zero_one]; simp
    · dsimp; rw [dist_twoPointUniformEquiv_one_zero]; simp
    · simp
  · refine le_trans ?_ (le_iSup (fun q : Fin 2 × Fin 2 ↦
      edist (0 : ℝ) (dist (twoPointUniformEquiv q.1) (twoPointUniformEquiv q.2))) (0, 1))
    dsimp; rw [dist_twoPointUniformEquiv_zero_one]; simp

/-- For every exponent `p : ℝ≥0∞`, the Gromov-Wasserstein `p`-distance between the one-point space
`PolishMetricMeasureSpace.point.{0}` and `twoPointUniformMM.{0}` equals the map `p`-distortion of
`twoPointUniformEquiv` on `twoPointZeroSplitting.net`. -/
theorem gwEDist_point_twoPointUniformMM_eq_mapDistortion (p : ℝ≥0∞) :
    gwEDist p PolishMetricMeasureSpace.point.{0} twoPointUniformMM.{0} =
      mapDistortion p twoPointZeroSplitting.net twoPointUniformMM.{0} twoPointUniformEquiv := by
  let Y := twoPointUniformMM.{0}
  have _ : IsProbabilityMeasure Y.mu := Y.isProbabilityMeasure
  have hm : Measurable (fun q : Y × Y ↦
      edist (PolishMetricMeasureSpace.point.{0}.toMeasureNetwork.omega (ULift.up (), ULift.up ()))
        (Y.toMeasureNetwork.omega q)) :=
    measurable_edist.comp (measurable_const.prodMk Y.toMeasureNetwork.measurable_omega)
  rw [gwEDist_def, PolishMetricMeasureSpace.toMeasureNetwork_mu,
    PolishMetricMeasureSpace.point_mu, PolishMetricMeasureSpace.toMeasureNetwork_mu,
    TauCeti.gromovWassersteinEDist_dirac_left (μ := Y.mu) (ULift.up ()) _ p,
    ← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
      (measurePreserving_twoPointUniformEquiv.prod measurePreserving_twoPointUniformEquiv),
    mapDistortion_eq_eLpNorm (X := twoPointZeroSplitting.net) (Y := Y)
      (measurable_of_countable twoPointUniformEquiv) p]
  rfl

/-- For `0 < p < ⊤` (in particular `1 ≤ p < ⊤`), the Gromov-Wasserstein `p`-distance between
`PolishMetricMeasureSpace.point.{0}` and `twoPointUniformMM.{0}` is `2 ^ (-(1 / p.toReal))`. -/
theorem gwEDist_point_twoPointUniformMM {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    gwEDist p PolishMetricMeasureSpace.point.{0} twoPointUniformMM.{0} =
      (2 : ℝ≥0∞) ^ (-(1 / p.toReal)) := by
  rw [gwEDist_point_twoPointUniformMM_eq_mapDistortion,
    mapDistortion_twoPointZeroSplitting_twoPointUniformMM hp0 hp]

/-- At `p = ⊤`, the Gromov-Wasserstein distance between `PolishMetricMeasureSpace.point.{0}` and
`twoPointUniformMM.{0}` is `1`. -/
@[simp]
theorem gwEDist_point_twoPointUniformMM_top :
    gwEDist ⊤ PolishMetricMeasureSpace.point.{0} twoPointUniformMM.{0} = 1 := by
  rw [gwEDist_point_twoPointUniformMM_eq_mapDistortion,
    mapDistortion_twoPointZeroSplitting_twoPointUniformMM_top]

/-- For every exponent `p : ℝ≥0∞`, the unsplit Gromov-Monge `p`-distance from
`PolishMetricMeasureSpace.point.{0}` to `twoPointUniformMM.{0}` is `⊤` because no
measure-preserving map exists between them. -/
@[simp]
theorem gmEDist_point_twoPointUniformMM (p : ℝ≥0∞) :
    gmEDist p PolishMetricMeasureSpace.point.{u} twoPointUniformMM.{v} = ⊤ := by
  refine gmEDist_eq_top_of_not_exists_measurePreserving ?_ p
  rintro ⟨φ, hφ⟩
  exact not_measurePreserving_dirac_twoPoint (ULift.up ()) twoPointUniformZero_ne_one φ hφ

/-- For every exponent `p : ℝ≥0∞`, `twoPointUniformEquiv` realizes the Gromov-Monge `p`-distance
from `twoPointZeroSplitting.net` to `twoPointUniformMM.{0}` and matches the Gromov-Wasserstein
`p`-distance from `PolishMetricMeasureSpace.point.{0}` to `twoPointUniformMM.{0}`. -/
theorem gmEDist_twoPointZeroSplitting_eq_gwEDist (p : ℝ≥0∞) :
    gmEDist p twoPointZeroSplitting.net twoPointUniformMM.{0} =
      gwEDist p PolishMetricMeasureSpace.point.{0} twoPointUniformMM.{0} := by
  refine le_antisymm ?_ (twoPointZeroSplitting.gwEDist_le_gmEDist p twoPointUniformMM.{0})
  exact (gmEDist_le measurePreserving_twoPointUniformEquiv).trans_eq
    (gwEDist_point_twoPointUniformMM_eq_mapDistortion p).symm

/-- For every exponent `p : ℝ≥0∞`, `mapDistortion p twoPointZeroSplitting.net twoPointUniformMM.{0}
twoPointUniformEquiv` realizes `gmEDist p twoPointZeroSplitting.net twoPointUniformMM.{0}`. -/
theorem mapDistortion_twoPointZeroSplitting_eq_gmEDist (p : ℝ≥0∞) :
    mapDistortion p twoPointZeroSplitting.net twoPointUniformMM.{0} twoPointUniformEquiv =
      gmEDist p twoPointZeroSplitting.net twoPointUniformMM.{0} := by
  rw [gmEDist_twoPointZeroSplitting_eq_gwEDist,
    gwEDist_point_twoPointUniformMM_eq_mapDistortion]

/-- For `0 < p < ⊤` (in particular `1 ≤ p < ⊤`), the Gromov-Monge `p`-distance from the two-point
zero-kernel mass splitting `twoPointZeroSplitting.net` to `twoPointUniformMM.{0}` is
`2 ^ (-(1 / p.toReal))`. -/
theorem gmEDist_twoPointZeroSplitting_twoPointUniformMM {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    gmEDist p twoPointZeroSplitting.net twoPointUniformMM.{0} =
      (2 : ℝ≥0∞) ^ (-(1 / p.toReal)) := by
  rw [gmEDist_twoPointZeroSplitting_eq_gwEDist, gwEDist_point_twoPointUniformMM hp0 hp]

/-- At `p = ⊤`, the Gromov-Monge distance from `twoPointZeroSplitting.net` to
`twoPointUniformMM.{0}` is `1`. -/
@[simp]
theorem gmEDist_twoPointZeroSplitting_twoPointUniformMM_top :
    gmEDist ⊤ twoPointZeroSplitting.net twoPointUniformMM.{0} = 1 := by
  rw [gmEDist_twoPointZeroSplitting_eq_gwEDist, gwEDist_point_twoPointUniformMM_top]

end Papers.arxiv_2212_14123
