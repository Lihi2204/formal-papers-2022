module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Foliation.Leaf

/-!
# Core Definitions for Dispersionless Lax Systems and Twistor Deformations

This module formalizes the geometric definitions of Wojciech Kryński, *Deformations of
dispersionless Lax systems* (`arXiv:2212.11013v1`), Section 2, together with Euclidean
partial-derivative primitives shared across the integrable PDE examples in Section 3.

## Main declarations

* `Papers.arxiv_2212_11013.pullbackBundleSection`: pullback $\hat u$ of a section $u$ of a
  bundle $U \to \mathcal{M}$ to the pullback bundle $\hat U = \pi_{\mathcal{M}}^* U$ over a
  bundle $\pi_{\mathcal{M}} \colon \mathcal{B} \to \mathcal{M}$.
* `Papers.arxiv_2212_11013.IsLocalLaxOperator`: germ-locality predicate for (possibly
  nonlinear) differential operators acting on sections of $\hat U$ with values in $T\mathcal{B}$.
* `Papers.arxiv_2212_11013.laxDistribution`, `Papers.arxiv_2212_11013.IsLaxSolution`,
  `Papers.arxiv_2212_11013.IsLaxSolutionOn`: the Lax distribution
  $D_u = \mathrm{span}\{L_i(\hat u)\}$ on $\mathcal{B}$ and its integrability (involutivity).
* `Papers.arxiv_2212_11013.IsTwistorQuotient`: double fibration
  $\mathcal{M} \leftarrow \mathcal{B} \rightarrow \mathcal{T}_u$ where $\pi_{\mathcal{M}}$ is a
  rank-1 smooth submersion, $\pi_{\mathcal{T}_u}$ is a smooth submersion with kernel $D_u$, and
  fibers of $\pi_{\mathcal{M}}$ are nowhere tangent to fibers of $\pi_{\mathcal{T}_u}$.
* `Papers.arxiv_2212_11013.fiberCurveLift`, `Papers.arxiv_2212_11013.twistorCurve`,
  `Papers.arxiv_2212_11013.twistorCurveFamily`, `Papers.arxiv_2212_11013.twistorLeafLift`,
  `Papers.arxiv_2212_11013.projectedTwistorLeaf`: curves $\hat\gamma_x, \gamma_{x,u} \in
  \Gamma_u$ and leaf projections $\hat F_p, F_p$.
* `Papers.arxiv_2212_11013.IsTransversalSubmanifoldFamily`,
  `Papers.arxiv_2212_11013.curveIntersectionPoint`,
  `Papers.arxiv_2212_11013.pointIntersection`: transversal families of corank-1 embedded
  submanifolds $(T_1, \ldots, T_m)$ in $\mathcal{T}_u$.
* `Papers.arxiv_2212_11013.curveCoordFunction`, `Papers.arxiv_2212_11013.inducedCoordMap`,
  `Papers.arxiv_2212_11013.IsInducedCoordinates`: coordinates on $\Gamma_u$ and $\mathcal{M}$
  induced by local coordinates on $(T_1, \ldots, T_m)$.
* `Papers.arxiv_2212_11013.pulledBackSection`, `Papers.arxiv_2212_11013.IsWeakDeformation`,
  `Papers.arxiv_2212_11013.IsDeformation`, `Papers.arxiv_2212_11013.IsBacklundTransform`:
  weak deformations, mutual involutive deformations, and Bäcklund transformations.
* `Papers.arxiv_2212_11013.coordDeriv`, `Papers.arxiv_2212_11013.coordDeriv2`: first and
  second coordinate partial derivatives on `Fin n → ℝ`.

## Source correspondence

* `deformations.tex`, lines 84–112 (§2.1, Definition of Lax
  solution).
* `deformations.tex`, lines 113–137 (§2.2, Definitions of
  transversal system and induced coordinates).
* `deformations.tex`, lines 153–195 (§2.3–2.4, Definitions of
  weak deformation, deformation, and `\eqref{eq_backlund}`).
-/

public section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2212_11013

/-! ### Pullback sections, Lax distributions, and Lax solutions -/

section PullbackSection

/-- For a bundle projection `π_M : B → M` and a section `u : ∀ x : M, U x` of a family `U` over
`M`, the pullback section `û` of the pullback family `π_M *ᵖ U` over `B`. -/
def pullbackBundleSection {M B : Type*} (π_M : B → M) {U : M → Type*} (u : ∀ x : M, U x) :
    ∀ b : B, (π_M *ᵖ U) b :=
  fun b ↦ u (π_M b)

theorem pullbackBundleSection_def {M B : Type*} (π_M : B → M) {U : M → Type*}
    (u : ∀ x : M, U x) :
    pullbackBundleSection π_M u = fun b ↦ u (π_M b) := by
  rfl

@[simp]
theorem pullbackBundleSection_apply {M B : Type*} (π_M : B → M) {U : M → Type*}
    (u : ∀ x : M, U x) (b : B) :
    pullbackBundleSection π_M u b = u (π_M b) := by
  rfl

end PullbackSection

section BundleLax

variable {EB HB B : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]

/-- An operator assigning vector fields on `B` to sections of `V : B → Type*` is local (as for
differential operators `Diff(Û, TB)`) if its value at `b : B` depends only on the germ of the
section at `b`. -/
def IsLocalLaxOperator {V : B → Type*}
    (L : (∀ b : B, V b) → ∀ b : B, TangentSpace IB b) : Prop :=
  ∀ ⦃s₁ s₂ : ∀ b : B, V b⦄ ⦃b : B⦄, (∀ᶠ b' in 𝓝 b, s₁ b' = s₂ b') → L s₁ b = L s₂ b

theorem isLocalLaxOperator_def {V : B → Type*}
    (L : (∀ b : B, V b) → ∀ b : B, TangentSpace IB b) :
    IsLocalLaxOperator (IB := IB) L ↔
      ∀ ⦃s₁ s₂ : ∀ b : B, V b⦄ ⦃b : B⦄, (∀ᶠ b' in 𝓝 b, s₁ b' = s₂ b') → L s₁ b = L s₂ b := by
  rfl

/-- The Lax distribution `D_u = span { L_i(û) }` on `B` generated by a family of operators `L`
acting on the pullback section `û` of `u`. -/
noncomputable def laxDistribution (IB : ModelWithCorners ℝ EB HB) {M : Type*} (π_M : B → M)
    {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) (b : B) : Submodule ℝ (TangentSpace IB b) :=
  Submodule.span ℝ (Set.range fun i ↦ L i (pullbackBundleSection π_M u) b)

theorem laxDistribution_def (IB : ModelWithCorners ℝ EB HB) {M : Type*} (π_M : B → M)
    {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) (b : B) :
    laxDistribution IB π_M L u b =
      Submodule.span ℝ (Set.range fun i ↦ L i (pullbackBundleSection π_M u) b) := by
  rfl

/-- Each Lax generator `L i û b` lies in the Lax distribution `laxDistribution IB π_M L u b`. -/
theorem generator_mem_laxDistribution (IB : ModelWithCorners ℝ EB HB) {M : Type*} (π_M : B → M)
    {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) (i : ι) (b : B) :
    L i (pullbackBundleSection π_M u) b ∈ laxDistribution IB π_M L u b :=
  Submodule.subset_span ⟨i, rfl⟩

/-- For a trivial vector bundle with fiber `F`, the Lax distribution associated to a family of
operators `L : ι → (B → F) → ∀ b : B, TangentSpace IB b` and a map `u : M → F`. -/
noncomputable abbrev trivialLaxDistribution (IB : ModelWithCorners ℝ EB HB) {M : Type*}
    (π_M : B → M) {F ι : Type*}
    (L : ι → (B → F) → ∀ b : B, TangentSpace IB b) (u : M → F) :
    ∀ b : B, Submodule ℝ (TangentSpace IB b) :=
  laxDistribution IB π_M (U := fun _ ↦ F) L u

/-- A section `u` of `U → M` is a solution to the Lax equations defined by `L` if the Lax
distribution `D_u = span { L_i(û) }` on `B` is involutive (integrable). -/
def IsLaxSolution (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*} (π_M : B → M)
    {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) : Prop :=
  TauCeti.IsInvolutiveDistribution IB (laxDistribution IB π_M L u)

theorem isLaxSolution_def (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) :
    IsLaxSolution IB π_M L u ↔
      TauCeti.IsInvolutiveDistribution IB (laxDistribution IB π_M L u) := by
  rfl

@[simp]
theorem isLaxSolution_iff (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) :
    IsLaxSolution IB π_M L u ↔
      TauCeti.IsInvolutiveDistribution IB (laxDistribution IB π_M L u) := by
  rfl

/-- Local version of `IsLaxSolution` on a subset `S ⊆ B` (used where rational Lax generators have
regularity away from spectral or gradient singularities). -/
def IsLaxSolutionOn (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) (S : Set B) : Prop :=
  TauCeti.IsInvolutiveDistributionOn IB (laxDistribution IB π_M L u) S

theorem isLaxSolutionOn_def (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) (S : Set B) :
    IsLaxSolutionOn IB π_M L u S ↔
      TauCeti.IsInvolutiveDistributionOn IB (laxDistribution IB π_M L u) S := by
  rfl

@[simp]
theorem isLaxSolutionOn_univ (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {U : M → Type*} {ι : Type*}
    (L : ι → (∀ b : B, (π_M *ᵖ U) b) → ∀ b : B, TangentSpace IB b)
    (u : ∀ x : M, U x) :
    IsLaxSolutionOn IB π_M L u Set.univ ↔ IsLaxSolution IB π_M L u := by
  rw [isLaxSolutionOn_def, isLaxSolution_def, TauCeti.isInvolutiveDistributionOn_univ]

/-- Trivial-bundle specialization of `IsLaxSolution` for maps `u : M → F`. -/
abbrev IsTrivialLaxSolution (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {F ι : Type*}
    (L : ι → (B → F) → ∀ b : B, TangentSpace IB b) (u : M → F) : Prop :=
  IsLaxSolution IB π_M (U := fun _ ↦ F) L u

end BundleLax

/-! ### Twistor double fibration, transversal submanifolds, and induced coordinates -/

section TwistorSets

/-- The 1-dimensional fiber `γ̂_x = π_M⁻¹({x})` in `B` over a point `x ∈ M`. -/
def fiberCurveLift {M B : Type*} (π_M : B → M) (x : M) : Set B :=
  π_M ⁻¹' {x}

theorem fiberCurveLift_def {M B : Type*} (π_M : B → M) (x : M) :
    fiberCurveLift π_M x = π_M ⁻¹' {x} := by
  rfl

@[simp]
theorem mem_fiberCurveLift {M B : Type*} (π_M : B → M) (x : M) (b : B) :
    b ∈ fiberCurveLift π_M x ↔ π_M b = x :=
  Set.mem_preimage.trans Set.mem_singleton_iff

/-- The twistor curve `γ_{x,u} = π_T(π_M⁻¹({x})) ⊆ Tw` corresponding to `x ∈ M`. -/
def twistorCurve {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (x : M) : Set Tw :=
  π_T '' fiberCurveLift π_M x

theorem twistorCurve_def {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (x : M) :
    twistorCurve π_M π_T x = π_T '' fiberCurveLift π_M x := by
  rfl

@[simp]
theorem mem_twistorCurve {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (x : M) (p : Tw) :
    p ∈ twistorCurve π_M π_T x ↔ ∃ b : B, π_M b = x ∧ π_T b = p := by
  simp [twistorCurve]

/-- The family `Γ_u = { γ_{x,u} | x ∈ M }` of twistor curves in `Tw`. -/
def twistorCurveFamily {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) : Set (Set Tw) :=
  Set.range (twistorCurve π_M π_T)

theorem twistorCurveFamily_def {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) :
    twistorCurveFamily π_M π_T = Set.range (twistorCurve π_M π_T) := by
  rfl

@[simp]
theorem mem_twistorCurveFamily {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (γ : Set Tw) :
    γ ∈ twistorCurveFamily π_M π_T ↔ ∃ x : M, twistorCurve π_M π_T x = γ := by
  rw [twistorCurveFamily_def]
  exact Set.mem_range

/-- Every twistor curve `twistorCurve π_M π_T x` belongs to `twistorCurveFamily π_M π_T`. -/
theorem twistorCurve_mem_twistorCurveFamily {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw)
    (x : M) :
    twistorCurve π_M π_T x ∈ twistorCurveFamily π_M π_T := by
  rw [mem_twistorCurveFamily]
  exact ⟨x, rfl⟩

/-- The integral leaf fiber `F̂_p = π_T⁻¹({p}) ⊆ B` over a twistor point `p ∈ Tw`. -/
def twistorLeafLift {B Tw : Type*} (π_T : B → Tw) (p : Tw) : Set B :=
  π_T ⁻¹' {p}

theorem twistorLeafLift_def {B Tw : Type*} (π_T : B → Tw) (p : Tw) :
    twistorLeafLift π_T p = π_T ⁻¹' {p} := by
  rfl

@[simp]
theorem mem_twistorLeafLift {B Tw : Type*} (π_T : B → Tw) (p : Tw) (b : B) :
    b ∈ twistorLeafLift π_T p ↔ π_T b = p :=
  Set.mem_preimage.trans Set.mem_singleton_iff

/-- The projected integral submanifold `F_p = π_M(π_T⁻¹({p})) ⊆ M` corresponding to `p ∈ Tw`. -/
def projectedTwistorLeaf {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (p : Tw) : Set M :=
  π_M '' twistorLeafLift π_T p

theorem projectedTwistorLeaf_def {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (p : Tw) :
    projectedTwistorLeaf π_M π_T p = π_M '' twistorLeafLift π_T p := by
  rfl

@[simp]
theorem mem_projectedTwistorLeaf {M B Tw : Type*} (π_M : B → M) (π_T : B → Tw) (p : Tw)
    (x : M) :
    x ∈ projectedTwistorLeaf π_M π_T p ↔ ∃ b : B, π_T b = p ∧ π_M b = x := by
  simp [projectedTwistorLeaf]

end TwistorSets

section TwistorManifold

variable {EM HM M EB HB B ET HT Tw : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace Tw] [ChartedSpace HT Tw]

/-- A smooth double fibration `M ← B → Tw` realizes `Tw` as a twistor leaf space for a
distribution `D` on `B` over a rank-1 bundle `π_M : B → M` if `π_M` and `π_T` are surjective
smooth submersions, `B` has dimension `dim M + 1`, `ker(dπ_T) = D` everywhere, and fibers of
`π_M` are nowhere tangent to fibers of `π_T` (`Disjoint (ker(dπ_M)) (D b)`). -/
structure IsTwistorQuotient (IM : ModelWithCorners ℝ EM HM) (IB : ModelWithCorners ℝ EB HB)
    (IT : ModelWithCorners ℝ ET HT) (π_M : B → M) (π_T : B → Tw)
    (D : ∀ b : B, Submodule ℝ (TangentSpace IB b)) : Prop where
  /-- `π_M : B → M` is a smooth submersion. -/
  isSubmersion_base : Manifold.IsSubmersion IB IM ∞ π_M
  /-- `π_M : B → M` is surjective. -/
  surjective_base : Function.Surjective π_M
  /-- `B → M` has 1-dimensional fibers (`dim EB = dim EM + 1`). -/
  fiber_rank_one : Module.finrank ℝ EB = Module.finrank ℝ EM + 1
  /-- `π_T : B → Tw` is a smooth submersion onto the twistor leaf space `Tw`. -/
  isSubmersion_twistor : Manifold.IsSubmersion IB IT ∞ π_T
  /-- `π_T : B → Tw` is surjective. -/
  surjective_twistor : Function.Surjective π_T
  /-- The vertical tangent distribution of `π_T` equals `D` at every point of `B`. -/
  ker_twistor_eq : ∀ b : B, LinearMap.ker (mfderiv IB IT π_T b).toLinearMap = D b
  /-- Fibers of `π_M` are nowhere tangent to fibers of `π_T`. -/
  fibers_disjoint :
    ∀ b : B, Disjoint (LinearMap.ker (mfderiv IB IM π_M b).toLinearMap) (D b)

/-- A finite sequence `T : Fin m → Set Tw` of corank-1 smooth embedded submanifolds of `Tw` is a
transversal family for `Γ_u = twistorCurveFamily π_M π_T` if every curve `γ ∈ Γ_u` intersects
each `T l` at a unique point and the tangent line of `γ_{x,u}` is transverse to `T l` in
`TangentSpace IT p` at that intersection point. -/
structure IsTransversalSubmanifoldFamily (IM : ModelWithCorners ℝ EM HM)
    (IB : ModelWithCorners ℝ EB HB) (IT : ModelWithCorners ℝ ET HT)
    (π_M : B → M) (π_T : B → Tw) {m : ℕ} (T : Fin m → Set Tw) : Prop where
  /-- The twistor model space has dimension at least `1` so corank-1 submanifolds are defined. -/
  one_le_dim : 1 ≤ Module.finrank ℝ ET
  /-- Each `T l` is a smooth embedded submanifold of `Tw` of codimension `1` (corank `1`). -/
  isCorankOneSubmanifold :
    ∀ l : Fin m, Manifold.IsEmbeddedSubmanifold IT ∞ (Module.finrank ℝ ET - 1) (T l)
  /-- Every curve `γ ∈ Γ_u` intersects each `T l` in a unique point. -/
  unique_intersection :
    ∀ γ ∈ twistorCurveFamily π_M π_T, ∀ l : Fin m, ∃! p : Tw, p ∈ γ ∧ p ∈ T l
  /-- At every lift `b ∈ B` of the intersection of `γ_{x,u}` with `T l`, the pushed-forward
  vertical tangent space `dπ_T(ker dπ_M)` and `T_p(T l)` span `TangentSpace IT (π_T b)`. -/
  transverse_at_intersection :
    ∀ (b : B) (l : Fin m), π_T b ∈ T l →
      (LinearMap.ker (mfderiv IB IM π_M b).toLinearMap).map (mfderiv IB IT π_T b).toLinearMap ⊔
        Manifold.submanifoldTangentSubspace IT (T l) (π_T b) = ⊤

/-- The unique intersection point `γ ∩ T l` for a curve `γ ∈ Γ_u` and index `l : Fin m`. -/
noncomputable def curveIntersectionPoint {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    {γ : Set Tw} (hγ : γ ∈ twistorCurveFamily π_M π_T) (l : Fin m) : Tw :=
  (hT.unique_intersection γ hγ l).choose

theorem curveIntersectionPoint_mem_curve {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    {γ : Set Tw} (hγ : γ ∈ twistorCurveFamily π_M π_T) (l : Fin m) :
    curveIntersectionPoint hT hγ l ∈ γ :=
  (hT.unique_intersection γ hγ l).choose_spec.1.1

theorem curveIntersectionPoint_mem_submanifold {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    {γ : Set Tw} (hγ : γ ∈ twistorCurveFamily π_M π_T) (l : Fin m) :
    curveIntersectionPoint hT hγ l ∈ T l :=
  (hT.unique_intersection γ hγ l).choose_spec.1.2

theorem curveIntersectionPoint_eq_of_mem {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    {γ : Set Tw} (hγ : γ ∈ twistorCurveFamily π_M π_T) (l : Fin m) {p : Tw}
    (hpγ : p ∈ γ) (hpT : p ∈ T l) :
    p = curveIntersectionPoint hT hγ l :=
  (hT.unique_intersection γ hγ l).choose_spec.2 p ⟨hpγ, hpT⟩

/-- The unique intersection point of `γ_{x,u}` with `T l` for `x ∈ M`. -/
noncomputable def pointIntersection {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (x : M) (l : Fin m) : Tw :=
  curveIntersectionPoint hT (twistorCurve_mem_twistorCurveFamily π_M π_T x) l

theorem pointIntersection_def {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (x : M) (l : Fin m) :
    pointIntersection hT x l =
      curveIntersectionPoint hT (twistorCurve_mem_twistorCurveFamily π_M π_T x) l := by
  rfl

/-- `pointIntersection hT x l` lies on the twistor curve `twistorCurve π_M π_T x`. -/
theorem pointIntersection_mem_twistorCurve {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (x : M) (l : Fin m) :
    pointIntersection hT x l ∈ twistorCurve π_M π_T x :=
  curveIntersectionPoint_mem_curve hT (twistorCurve_mem_twistorCurveFamily π_M π_T x) l

@[simp]
theorem pointIntersection_mem_submanifold {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (x : M) (l : Fin m) :
    pointIntersection hT x l ∈ T l :=
  curveIntersectionPoint_mem_submanifold hT (twistorCurve_mem_twistorCurveFamily π_M π_T x) l

theorem pointIntersection_eq_of_mem {π_M : B → M} {π_T : B → Tw} {m : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    {x : M} {l : Fin m} {p : Tw} (hpγ : p ∈ twistorCurve π_M π_T x) (hpT : p ∈ T l) :
    p = pointIntersection hT x l :=
  curveIntersectionPoint_eq_of_mem hT (twistorCurve_mem_twistorCurveFamily π_M π_T x) l hpγ hpT

/-- The function `x_l^j(γ) = x_l^j(γ ∩ T_l)` on `Γ_u` induced by local coordinate maps
`coords l : Tw → (Fin k → ℝ)` on the submanifolds `T l`. -/
noncomputable def curveCoordFunction {π_M : B → M} {π_T : B → Tw} {m k : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (coords : Fin m → Tw → Fin k → ℝ) (l : Fin m) (j : Fin k)
    (γ : twistorCurveFamily π_M π_T) : ℝ :=
  coords l (curveIntersectionPoint hT γ.2 l) j

@[simp]
theorem curveCoordFunction_apply {π_M : B → M} {π_T : B → Tw} {m k : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (coords : Fin m → Tw → Fin k → ℝ) (l : Fin m) (j : Fin k)
    (γ : twistorCurveFamily π_M π_T) :
    curveCoordFunction hT coords l j γ = coords l (curveIntersectionPoint hT γ.2 l) j := by
  rfl

/-- The map `ϕ_u = (x^1, ..., x^n) : M → (Fin n → ℝ)` induced by selecting `n` coordinate
components `sel : Fin n → Fin m × Fin k` from `coords` on a transversal family `T`. -/
noncomputable def inducedCoordMap {π_M : B → M} {π_T : B → Tw} {m k n : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (coords : Fin m → Tw → Fin k → ℝ) (sel : Fin n → Fin m × Fin k) (x : M) : Fin n → ℝ :=
  fun i ↦ coords (sel i).1 (pointIntersection hT x (sel i).1) (sel i).2

theorem inducedCoordMap_def {π_M : B → M} {π_T : B → Tw} {m k n : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (coords : Fin m → Tw → Fin k → ℝ) (sel : Fin n → Fin m × Fin k) :
    inducedCoordMap hT coords sel =
      fun x i ↦ coords (sel i).1 (pointIntersection hT x (sel i).1) (sel i).2 := by
  rfl

@[simp]
theorem inducedCoordMap_apply {π_M : B → M} {π_T : B → Tw} {m k n : ℕ}
    {T : Fin m → Set Tw} (hT : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T)
    (coords : Fin m → Tw → Fin k → ℝ) (sel : Fin n → Fin m × Fin k) (x : M) (i : Fin n) :
    inducedCoordMap hT coords sel x i =
      coords (sel i).1 (pointIntersection hT x (sel i).1) (sel i).2 := by
  rfl

/-- A diffeomorphism `ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'` (composed with an open/coordinate chart
`ι_M' : M' → (Fin n → ℝ)`) forms induced coordinates on `M` from a transversal family `T` in a
twistor quotient `Tw` of `D` if `twistorCurve π_M π_T` separates points of `M`, `coords` selects
distinct components via `sel`, and `ι_M' ∘ ϕ = inducedCoordMap hT coords sel`. -/
structure IsInducedCoordinates {EM' HM' M' : Type*}
    [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [TopologicalSpace HM']
    (IM : ModelWithCorners ℝ EM HM) (IB : ModelWithCorners ℝ EB HB)
    (IT : ModelWithCorners ℝ ET HT) (IM' : ModelWithCorners ℝ EM' HM')
    [TopologicalSpace M'] [ChartedSpace HM' M']
    (π_M : B → M) (π_T : B → Tw) (D : ∀ b : B, Submodule ℝ (TangentSpace IB b))
    {m k n : ℕ} (T : Fin m → Set Tw) (coords : Fin m → Tw → Fin k → ℝ)
    (sel : Fin n → Fin m × Fin k) (ι_M' : M' → Fin n → ℝ)
    (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') : Prop where
  /-- `Tw` is a valid twistor leaf space for `D` over `π_M : B → M`. -/
  twistorQuotient : IsTwistorQuotient IM IB IT π_M π_T D
  /-- `T` is a transversal family of corank-1 submanifolds for `Γ_u`. -/
  transversal : IsTransversalSubmanifoldFamily IM IB IT π_M π_T T
  /-- Points of `M` are in bijection with curves in `Γ_u`. -/
  curve_injective : Function.Injective (twistorCurve π_M π_T)
  /-- The selected subset `(x^1, ..., x^n)` consists of `n` distinct `(l, j)` indices. -/
  sel_injective : Function.Injective sel
  /-- `ι_M'` embeds the target coordinate manifold `M'` injectively into `ℝ^n`. -/
  target_coord_injective : Function.Injective ι_M'
  /-- `ι_M'` is smooth on `M'`. -/
  contMDiff_target_coord : ContMDiff IM' 𝓘(ℝ, Fin n → ℝ) ∞ ι_M'
  /-- The coordinate chart `ι_M' ∘ ϕ` coincides with the transversal-intersection formula. -/
  coord_eq : ∀ x : M, ι_M' (ϕ x) = inducedCoordMap transversal coords sel x

end TwistorManifold

/-! ### Weak deformations, deformations, and Bäcklund transformations -/

section PulledBackSection

variable {EM HM M EM' HM' M' : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [TopologicalSpace HM']
  {IM' : ModelWithCorners ℝ EM' HM'} [TopologicalSpace M'] [ChartedSpace HM' M']

/-- The pullback `u_* := u ∘ ϕ_u⁻¹` of a map `u : M → F` along a coordinate diffeomorphism
`ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'`. -/
noncomputable def pulledBackSection {F : Type*} (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') (u : M → F) : M' → F :=
  u ∘ ϕ.symm

theorem pulledBackSection_def {F : Type*} (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') (u : M → F) :
    pulledBackSection ϕ u = u ∘ ϕ.symm := by
  rfl

@[simp]
theorem pulledBackSection_apply {F : Type*} (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') (u : M → F) (y : M') :
    pulledBackSection ϕ u y = u (ϕ.symm y) := by
  rfl

@[simp]
theorem pulledBackSection_symm_cancel {F : Type*} (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') (u : M → F) :
    pulledBackSection ϕ.symm (pulledBackSection ϕ u) = u := by
  ext x
  simp

end PulledBackSection

section Deformations

variable {EM HM M EB HB B EM' HM' M' EB' HB' B' : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [TopologicalSpace HM']
  [TopologicalSpace M'] [ChartedSpace HM' M']
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  [TopologicalSpace B'] [ChartedSpace HB' B']

/-- Witness that a diffeomorphism `ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'` arises as twistor-induced coordinates
for the Lax distribution `trivialLaxDistribution IB π_M L u` via some smooth twistor leaf space
and transversal submanifold family. -/
def HasTwistorInducedCoordinates (IM : ModelWithCorners ℝ EM HM) (IB : ModelWithCorners ℝ EB HB)
    (IM' : ModelWithCorners ℝ EM' HM') (π_M : B → M) {F ι : Type*}
    (L : ι → (B → F) → ∀ b : B, TangentSpace IB b) {n : ℕ} (ι_M' : M' → Fin n → ℝ)
    (u : M → F) (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') : Prop :=
  ∃ (d m k : ℕ) (Tw : Type) (_ : TopologicalSpace Tw) (_ : ChartedSpace (Fin d → ℝ) Tw)
    (_ : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ Tw) (π_T : B → Tw) (T : Fin m → Set Tw)
    (coords : Fin m → Tw → Fin k → ℝ) (sel : Fin n → Fin m × Fin k),
    IsInducedCoordinates IM IB 𝓘(ℝ, Fin d → ℝ) IM' π_M π_T
      (trivialLaxDistribution IB π_M L u) T coords sel ι_M' ϕ

theorem hasTwistorInducedCoordinates_iff (IM : ModelWithCorners ℝ EM HM)
    (IB : ModelWithCorners ℝ EB HB) (IM' : ModelWithCorners ℝ EM' HM') (π_M : B → M)
    {F ι : Type*} (L : ι → (B → F) → ∀ b : B, TangentSpace IB b) {n : ℕ}
    (ι_M' : M' → Fin n → ℝ) (u : M → F) (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M') :
    HasTwistorInducedCoordinates IM IB IM' π_M L ι_M' u ϕ ↔
      ∃ (d m k : ℕ) (Tw : Type) (_ : TopologicalSpace Tw) (_ : ChartedSpace (Fin d → ℝ) Tw)
        (_ : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ Tw) (π_T : B → Tw) (T : Fin m → Set Tw)
        (coords : Fin m → Tw → Fin k → ℝ) (sel : Fin n → Fin m × Fin k),
        IsInducedCoordinates IM IB 𝓘(ℝ, Fin d → ℝ) IM' π_M π_T
          (trivialLaxDistribution IB π_M L u) T coords sel ι_M' ϕ := by
  rfl

theorem hasTwistorInducedCoordinates_mk {IM : ModelWithCorners ℝ EM HM}
    {IB : ModelWithCorners ℝ EB HB} {IM' : ModelWithCorners ℝ EM' HM'} {π_M : B → M}
    {F ι : Type*} {L : ι → (B → F) → ∀ b : B, TangentSpace IB b} {n : ℕ}
    {ι_M' : M' → Fin n → ℝ} {u : M → F} {ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'}
    {d m k : ℕ} {Tw : Type} [TopologicalSpace Tw] [ChartedSpace (Fin d → ℝ) Tw]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ Tw] {π_T : B → Tw} {T : Fin m → Set Tw}
    {coords : Fin m → Tw → Fin k → ℝ} {sel : Fin n → Fin m × Fin k}
    (h : IsInducedCoordinates IM IB 𝓘(ℝ, Fin d → ℝ) IM' π_M π_T
      (trivialLaxDistribution IB π_M L u) T coords sel ι_M' ϕ) :
    HasTwistorInducedCoordinates IM IB IM' π_M L ι_M' u ϕ :=
  ⟨d, m, k, Tw, inferInstance, inferInstance, inferInstance, π_T, T, coords, sel, h⟩

/-- A Lax operator family `L'` on `M'` is a weak deformation ("week deformation" in source) of
`L` on `M` via solution-dependent diffeomorphisms `ϕ` if for every Lax solution `u` of `L`,
`ϕ u` is induced by a transversal family in a twistor space of `D_u` and `u_* = u ∘ (ϕ u)⁻¹` is
a Lax solution of `L'`. -/
structure IsWeakDeformation (IM : ModelWithCorners ℝ EM HM) (IB : ModelWithCorners ℝ EB HB)
    [IsManifold IB 1 B] (IM' : ModelWithCorners ℝ EM' HM') (IB' : ModelWithCorners ℝ EB' HB')
    [IsManifold IB' 1 B'] (π_M : B → M) (π_M' : B' → M') {F ι ι' : Type*}
    (L : ι → (B → F) → ∀ b : B, TangentSpace IB b)
    (L' : ι' → (B' → F) → ∀ b' : B', TangentSpace IB' b')
    {n : ℕ} (ι_M' : M' → Fin n → ℝ)
    (ϕ : (M → F) → (M ≃ₘ^∞⟮IM, IM'⟯ M')) : Prop where
  /-- For every solution `u` of `L`, `ϕ u` arises from a transversal system in `𝒯_u`. -/
  induced_coords :
    ∀ u : M → F, IsTrivialLaxSolution IB π_M L u →
      HasTwistorInducedCoordinates IM IB IM' π_M L ι_M' u (ϕ u)
  /-- For every solution `u` of `L`, `u_* = u ∘ (ϕ u)⁻¹` solves `L'`. -/
  maps_solutions :
    ∀ u : M → F, IsTrivialLaxSolution IB π_M L u →
      IsTrivialLaxSolution IB' π_M' L' (pulledBackSection (ϕ u) u)

/-- A Lax operator family `L'` on `M'` is a deformation of `L` on `M` via `(ϕ, ψ)` if `L'` and
`L` are mutual weak deformations of each other and the involutive relation `(u_*)_* = u` holds on
both solution spaces. -/
structure IsDeformation (IM : ModelWithCorners ℝ EM HM) (IB : ModelWithCorners ℝ EB HB)
    [IsManifold IB 1 B] (IM' : ModelWithCorners ℝ EM' HM') (IB' : ModelWithCorners ℝ EB' HB')
    [IsManifold IB' 1 B'] (π_M : B → M) (π_M' : B' → M') {F ι ι' : Type*}
    (L : ι → (B → F) → ∀ b : B, TangentSpace IB b)
    (L' : ι' → (B' → F) → ∀ b' : B', TangentSpace IB' b')
    {n : ℕ} (ι_M : M → Fin n → ℝ) (ι_M' : M' → Fin n → ℝ)
    (ϕ : (M → F) → (M ≃ₘ^∞⟮IM, IM'⟯ M'))
    (ψ : (M' → F) → (M' ≃ₘ^∞⟮IM', IM⟯ M)) : Prop where
  /-- Forward weak deformation from `L` to `L'`. -/
  weak_forward : IsWeakDeformation IM IB IM' IB' π_M π_M' L L' ι_M' ϕ
  /-- Reverse weak deformation from `L'` to `L`. -/
  weak_backward : IsWeakDeformation IM' IB' IM IB π_M' π_M L' L ι_M ψ
  /-- `(u_*)_* = u` for every solution `u` of `L`. -/
  left_inv_on_solutions :
    ∀ u : M → F, IsTrivialLaxSolution IB π_M L u →
      pulledBackSection (ψ (pulledBackSection (ϕ u) u)) (pulledBackSection (ϕ u) u) = u
  /-- `(u'_*)_* = u'` for every solution `u'` of `L'`. -/
  right_inv_on_solutions :
    ∀ u' : M' → F, IsTrivialLaxSolution IB' π_M' L' u' →
      pulledBackSection (ϕ (pulledBackSection (ψ u') u')) (pulledBackSection (ψ u') u') = u'

end Deformations

section Backlund

variable {EB HB B : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B]

/-- Bäcklund condition `D_u = D̃_{ũ}` for two Lax operator families `L`
and `L̃` defined on the same bundle `π_M : B → M`: solutions `u` of `L` and `ũ` of `L̃` are
Bäcklund-related on `S ⊆ B` if they are Lax solutions on `S` and span the exact same distribution
at every `b ∈ S`. -/
structure IsBacklundTransformOn (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {F ι ι' : Type*} (L : ι → (B → F) → ∀ b : B, TangentSpace IB b)
    (L' : ι' → (B → F) → ∀ b : B, TangentSpace IB b)
    (S : Set B) (u u' : M → F) : Prop where
  /-- `u` is a Lax solution of `L` on `S`. -/
  sol_left : IsLaxSolutionOn IB π_M (U := fun _ ↦ F) L u S
  /-- `u'` is a Lax solution of `L'` on `S`. -/
  sol_right : IsLaxSolutionOn IB π_M (U := fun _ ↦ F) L' u' S
  /-- Coincidence of Lax distributions `D_u(b) = D̃_{u'}(b)` on `S`. -/
  dist_eq : ∀ b ∈ S, trivialLaxDistribution IB π_M L u b = trivialLaxDistribution IB π_M L' u' b

/-- Global Bäcklund condition `D_u = D̃_{ũ}` on all of `B`. -/
def IsBacklundTransform (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {F ι ι' : Type*} (L : ι → (B → F) → ∀ b : B, TangentSpace IB b)
    (L' : ι' → (B → F) → ∀ b : B, TangentSpace IB b) (u u' : M → F) : Prop :=
  IsBacklundTransformOn IB π_M L L' Set.univ u u'

theorem isBacklundTransform_def (IB : ModelWithCorners ℝ EB HB) [IsManifold IB 1 B] {M : Type*}
    (π_M : B → M) {F ι ι' : Type*} (L : ι → (B → F) → ∀ b : B, TangentSpace IB b)
    (L' : ι' → (B → F) → ∀ b : B, TangentSpace IB b) (u u' : M → F) :
    IsBacklundTransform IB π_M L L' u u' ↔ IsBacklundTransformOn IB π_M L L' Set.univ u u' := by
  rfl

end Backlund

/-! ### Coordinate partial derivatives on `Fin n → ℝ` -/

section CoordDerivatives

/-- Standard basis vector `e_i` in `Fin n → ℝ`. -/
noncomputable def stdBasisVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

theorem stdBasisVec_def {n : ℕ} (i : Fin n) :
    stdBasisVec i = Pi.single i (1 : ℝ) := by
  rfl

@[simp]
theorem stdBasisVec_apply_self {n : ℕ} (i : Fin n) :
    stdBasisVec i i = 1 :=
  Pi.single_eq_same i 1

theorem stdBasisVec_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    stdBasisVec i j = 0 :=
  Pi.single_eq_of_ne h 1

/-- First coordinate partial derivative `u_i(x) = ∂_{x^i} u(x)` of `u : (Fin n → ℝ) → ℝ`. -/
noncomputable def coordDeriv {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ u x (stdBasisVec i)

theorem coordDeriv_def {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv i u x = fderiv ℝ u x (stdBasisVec i) := by
  rfl

/-- Second coordinate partial derivative `u_{ij}(x) = ∂_{x^j} (∂_{x^i} u)(x)`. -/
noncomputable def coordDeriv2 {n : ℕ} (i j : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  coordDeriv j (coordDeriv i u) x

theorem coordDeriv2_def {n : ℕ} (i j : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv2 i j u x = coordDeriv j (coordDeriv i u) x := by
  rfl

/-- `coordDeriv2` agrees with the second Fréchet derivative applied to `(e_j, e_i)` whenever
`fderiv ℝ u` is differentiable at `x`. -/
theorem coordDeriv2_eq_fderiv_fderiv {n : ℕ} (i j : Fin n) {u : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    coordDeriv2 i j u x = fderiv ℝ (fderiv ℝ u) x (stdBasisVec j) (stdBasisVec i) := by
  have hclm : HasFDerivAt (coordDeriv i u)
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasisVec i)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasisVec i)).hasFDerivAt.comp x hu.hasFDerivAt
  rw [coordDeriv2_def, coordDeriv_def, hclm.fderiv]
  rfl

/-- Symmetry of mixed second partial derivatives `u_{ij} = u_{ji}` for `C^2` functions on
`Fin n → ℝ`. -/
theorem coordDeriv2_comm {n : ℕ} (i j : Fin n) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {r : ℕ∞ω} (hu : ContDiffAt ℝ r u x) (hr : 2 ≤ r) :
    coordDeriv2 i j u x = coordDeriv2 j i u x := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le hr
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x :=
      hu2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact h1.differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ u x := hu2.isSymmSndFDerivAt (by simp)
  rw [coordDeriv2_eq_fderiv_fderiv i j hdiff, coordDeriv2_eq_fderiv_fderiv j i hdiff]
  exact hsymm.eq (stdBasisVec j) (stdBasisVec i)

/-- Germ locality of `coordDeriv`: `u₁ =ᶠ[𝓝 x] u₂` implies
`coordDeriv i u₁ x = coordDeriv i u₂ x`. -/
theorem coordDeriv_congr_nhds {n : ℕ} (i : Fin n) {u₁ u₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : u₁ =ᶠ[𝓝 x] u₂) :
    coordDeriv i u₁ x = coordDeriv i u₂ x := by
  simp only [coordDeriv_def, h.fderiv_eq]

/-- Germ locality of `coordDeriv2`: `u₁ =ᶠ[𝓝 x] u₂` implies
`coordDeriv2 i j u₁ x = coordDeriv2 i j u₂ x`. -/
theorem coordDeriv2_congr_nhds {n : ℕ} (i j : Fin n) {u₁ u₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : u₁ =ᶠ[𝓝 x] u₂) :
    coordDeriv2 i j u₁ x = coordDeriv2 i j u₂ x := by
  apply coordDeriv_congr_nhds
  filter_upwards [h.eventually_nhds] with y hy
  exact coordDeriv_congr_nhds i hy

end CoordDerivatives

end Papers.arxiv_2212_11013
