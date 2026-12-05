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

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Papers.arxiv_2212_11013.Defs
public import TauCeti.Topology.VectorBundle.Pullback

import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Twistor Correspondence and Deformations of Dispersionless Lax Systems

This module formalizes the geometric constructions, propositions, and main equivalence theorem of
Wojciech Kryński, *Deformations of dispersionless Lax systems* (`arXiv:2212.11013v1`), Section 2
(`deformations.tex`, lines 80–198), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.pullbackContMDiffSection`,
  `Papers.arxiv_2212_11013.pullbackContMDiffSectionLinearMap`: smooth pullback section
  $\hat u = u \circ \pi_{\mathcal{M}}$ of $\hat U = \pi_{\mathcal{M}}^* U$ and its
  $\mathbb{R}$-linear action on smooth sections.
* `Papers.arxiv_2212_11013.mem_twistorCurve_iff_mem_projectedTwistorLeaf`,
  `Papers.arxiv_2212_11013.IsTwistorQuotient.injOn_mfderiv_twistor_ker_base`,
  `Papers.arxiv_2212_11013.IsTwistorQuotient.injOn_mfderiv_base_distribution`: double-fibration
  incidence duality $p \in \gamma_{x,u} \iff x \in F_p$ and tangent immersivity of
  $\hat\gamma_x \to \gamma_{x,u}$ and $\hat F_p \to F_p$.
* `Papers.arxiv_2212_11013.levelSet_inducedCoord_eq_biUnion_projectedTwistorLeaf`,
  `Papers.arxiv_2212_11013.map_distribution_eq_ker_mfderiv_inducedCoord`,
  `Papers.arxiv_2212_11013.map_distribution_eq_ker_mfderiv_inducedCoord_euclidean`: foliation
  tangency proposition in both set-theoretic level-set form and tangent-subspace identity form
  $(d\pi_{\mathcal{M}})(D_b) = \ker(d\phi^i)$.
* `Papers.arxiv_2212_11013.pullbackLaxOperator`,
  `Papers.arxiv_2212_11013.isTrivialLaxSolution_pullbackLaxOperator_iff`: pushforward/pullback of
  Lax operators on $\mathcal{M} \times S$ under coordinate diffeomorphisms and solution invariance.
* `Papers.arxiv_2212_11013.deformationSolutionEquiv`,
  `Papers.arxiv_2212_11013.bijective_deformationSolutionEquiv`,
  `Papers.arxiv_2212_11013.exists_solution_bijection_of_isDeformation`,
  `Papers.arxiv_2212_11013.pulledBackSection_two_transversal_involution`,
  `Papers.arxiv_2212_11013.pulledBackSection_two_transversal_transition`: bijection of Lax
  solution spaces and two-transversal transition laws.
* `Papers.arxiv_2212_11013.isTwistorQuotient_veroneseLinearLax`,
  `Papers.arxiv_2212_11013.isTransversalSubmanifoldFamily_veroneseSlice`,
  `Papers.arxiv_2212_11013.global_threeDim_inducedCoordinates_and_pullback_nonvacuous`,
  `Papers.arxiv_2212_11013.isBacklundTransform_veroneseLinearLax`: global 3D smooth manifold
  realization on $\mathcal{M} = \mathbb{R}^3$, $\mathcal{B} = \mathbb{R}^3 \times \mathbb{R}$,
  $\mathcal{T}_u = \mathbb{R}^2$ witnessing all twistor deformation structures jointly.

## Source correspondence

* `deformations.tex`, lines 84–112 (§2.1, smooth pullback sections).
* `deformations.tex`, lines 113–151 (§2.2, double fibration and
  Proposition 2.1).
* `deformations.tex`, lines 153–195 (§2.3–2.4, pullback Lax
  equivalence, Theorem 2.1, Figure 2 two-transversal systems, and Bäcklund relation
  `\eqref{eq_backlund}`).
-/

public section

open Bundle Filter Function Module Set Topology
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_2212_11013

/-! ### Smooth pullback of vector bundle sections -/

section PullbackSectionSmooth

variable {EM HM M EB HB B F : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : M → Type*} [TopologicalSpace (TotalSpace F U)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F U]

/-- For a `C^r` base projection `π_M : C^r⟮IB, B; IM, M⟯` and a `C^r` section
`u : Cₛ^r⟮IM; F, U⟯`, the pulled-back section `pullbackBundleSection π_M u` is a `C^r` section of
the pullback bundle `(π_M : B → M) *ᵖ U`. -/
theorem contMDiff_pullbackBundleSection [∀ x, Nonempty (U x)] {r : ℕ∞ω}
    (π_M : C^r⟮IB, B; IM, M⟯) (u : Cₛ^r⟮IM; F, U⟯) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F)) r
      (fun b ↦ TotalSpace.mk' F b (pullbackBundleSection π_M u b)) := by
  refine (Bundle.Pullback.contMDiff_iff π_M π_M.contMDiff).2 ⟨contMDiff_id, ?_⟩
  refine (u.contMDiff.comp π_M.contMDiff).congr fun b ↦ ?_
  simp only [pullbackBundleSection_apply]
  rfl

/-- Bundled smooth pullback section `û : Cₛ^∞⟮IB; F, (π_M : B → M) *ᵖ U⟯` of a smooth vector
bundle section `u : Cₛ^∞⟮IM; F, U⟯` along a smooth bundle projection
`π_M : C^∞⟮IB, B; IM, M⟯`. -/
noncomputable def pullbackContMDiffSection [∀ x, AddCommGroup (U x)]
    (π_M : C^∞⟮IB, B; IM, M⟯) (u : Cₛ^∞⟮IM; F, U⟯) :
    Cₛ^∞⟮IB; F, (π_M : B → M) *ᵖ U⟯ where
  toFun := pullbackBundleSection π_M u
  contMDiff_toFun := contMDiff_pullbackBundleSection π_M u

theorem pullbackContMDiffSection_def [∀ x, AddCommGroup (U x)]
    (π_M : C^∞⟮IB, B; IM, M⟯) (u : Cₛ^∞⟮IM; F, U⟯) :
    (pullbackContMDiffSection π_M u : ∀ b : B, ((π_M : B → M) *ᵖ U) b) =
      pullbackBundleSection π_M u := by
  rfl

@[simp]
theorem pullbackContMDiffSection_apply [∀ x, AddCommGroup (U x)]
    (π_M : C^∞⟮IB, B; IM, M⟯) (u : Cₛ^∞⟮IM; F, U⟯) (b : B) :
    pullbackContMDiffSection π_M u b = u (π_M b) := by
  exact pullbackBundleSection_apply π_M u b

/-- Smooth vector bundle structure on `(π_M : B → M) *ᵖ U` together with the `ℝ`-linear pullback
map on smooth sections. -/
noncomputable def pullbackContMDiffSectionLinearMap
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [VectorBundle ℝ F U] [ContMDiffVectorBundle ∞ F U IM]
    (π_M : C^∞⟮IB, B; IM, M⟯) :
    have : ContMDiffVectorBundle ∞ F ((π_M : B → M) *ᵖ U) IB :=
      ContMDiffVectorBundle.pullback F U IB π_M
    Cₛ^∞⟮IM; F, U⟯ →ₗ[ℝ] Cₛ^∞⟮IB; F, (π_M : B → M) *ᵖ U⟯ where
  toFun := pullbackContMDiffSection π_M
  map_add' u₁ u₂ := by
    ext b
    simp only [pullbackContMDiffSection_apply, ContMDiffSection.coe_add, Pi.add_apply]
    rfl
  map_smul' c u := by
    ext b
    simp only [pullbackContMDiffSection_apply, ContMDiffSection.coe_smul, Pi.smul_apply]
    rfl

@[simp]
theorem pullbackContMDiffSectionLinearMap_apply
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [VectorBundle ℝ F U] [ContMDiffVectorBundle ∞ F U IM]
    (π_M : C^∞⟮IB, B; IM, M⟯) (u : Cₛ^∞⟮IM; F, U⟯) :
    pullbackContMDiffSectionLinearMap π_M u = pullbackContMDiffSection π_M u := by
  rfl

end PullbackSectionSmooth

/-! ### Double fibration, incidence duality, and immersive fibers -/

section TwistorIncidence

/-- Incidence duality for the double fibration `M ← B → Tw`: a twistor point `p ∈ Tw` lies on the
twistor curve `γ_{x,u}` if and only if `x ∈ M` lies in the projected leaf `F_p`. -/
theorem mem_twistorCurve_iff_mem_projectedTwistorLeaf {M B Tw : Type*}
    (π_M : B → M) (π_T : B → Tw) (x : M) (p : Tw) :
    p ∈ twistorCurve π_M π_T x ↔ x ∈ projectedTwistorLeaf π_M π_T p := by
  simp [and_comm]

variable {EM HM M EB HB B ET HT Tw : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace Tw] [ChartedSpace HT Tw]
  {π_M : B → M} {π_T : B → Tw} {D : ∀ b : B, Submodule ℝ (TangentSpace IB b)}

/-- Every twistor curve `γ_{x,u}` in a twistor quotient is nonempty. -/
theorem IsTwistorQuotient.nonempty_twistorCurve
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (x : M) :
    (twistorCurve π_M π_T x).Nonempty := by
  obtain ⟨b, hb⟩ := hTw.surjective_base x
  exact ⟨π_T b, (mem_twistorCurve π_M π_T x (π_T b)).2 ⟨b, hb, rfl⟩⟩

/-- Every projected twistor leaf `F_p` in a twistor quotient is nonempty. -/
theorem IsTwistorQuotient.nonempty_projectedTwistorLeaf
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (p : Tw) :
    (projectedTwistorLeaf π_M π_T p).Nonempty := by
  obtain ⟨b, hb⟩ := hTw.surjective_twistor p
  exact ⟨π_M b, (mem_projectedTwistorLeaf π_M π_T p (π_M b)).2 ⟨b, hb, rfl⟩⟩

/-- The differential of `π_M` is surjective at every point `b ∈ B`. -/
theorem IsTwistorQuotient.surjective_mfderiv_base
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Function.Surjective (mfderiv IB IM π_M b) :=
  hTw.isSubmersion_base.surjective_mfderiv (by simp) b

/-- The differential of `π_T` is surjective at every point `b ∈ B`. -/
theorem IsTwistorQuotient.surjective_mfderiv_twistor
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Function.Surjective (mfderiv IB IT π_T b) :=
  hTw.isSubmersion_twistor.surjective_mfderiv (by simp) b

/-- At every `b ∈ B`, the vertical tangent space `ker(dπ_M)` of the rank-1 bundle `π_M : B → M`
has dimension `1`. -/
theorem IsTwistorQuotient.finrank_ker_base [FiniteDimensional ℝ EB]
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Module.finrank ℝ (LinearMap.ker (mfderiv IB IM π_M b).toLinearMap) = 1 := by
  have hsurj : Function.Surjective (mfderiv IB IM π_M b).toLinearMap :=
    hTw.surjective_mfderiv_base b
  have hrng : LinearMap.range (mfderiv IB IM π_M b).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv IB IM π_M b).toLinearMap
  rw [hrng, finrank_top] at hrn
  change Module.finrank ℝ EM +
      Module.finrank ℝ (LinearMap.ker (mfderiv IB IM π_M b).toLinearMap) =
    Module.finrank ℝ EB at hrn
  have hfib := hTw.fiber_rank_one
  omega

/-- Dimension balance of a twistor quotient: `dim(D b) + dim Tw = dim M + 1`. -/
theorem IsTwistorQuotient.finrank_distribution_add_finrank_twistor [FiniteDimensional ℝ EB]
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Module.finrank ℝ (D b) + Module.finrank ℝ ET = Module.finrank ℝ EM + 1 := by
  have hsurj : Function.Surjective (mfderiv IB IT π_T b).toLinearMap :=
    hTw.surjective_mfderiv_twistor b
  have hrng : LinearMap.range (mfderiv IB IT π_T b).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv IB IT π_T b).toLinearMap
  rw [hrng, finrank_top, hTw.ker_twistor_eq b] at hrn
  change Module.finrank ℝ ET + Module.finrank ℝ (D b) = Module.finrank ℝ EB at hrn
  have hfib := hTw.fiber_rank_one
  omega

/-- Disjointness of vertical tangent spaces `ker(dπ_M)` and `ker(dπ_T)` at every `b ∈ B`. -/
theorem IsTwistorQuotient.disjoint_ker_base_ker_twistor
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Disjoint (LinearMap.ker (mfderiv IB IM π_M b).toLinearMap)
      (LinearMap.ker (mfderiv IB IT π_T b).toLinearMap) := by
  rw [hTw.ker_twistor_eq b]
  exact hTw.fibers_disjoint b

/-- Tangent-injectivity (immersivity) of `π_T` restricted to the vertical fiber `ker(dπ_M)`, so
`γ̂_x → γ_{x,u}` is immersive at every `b ∈ B`. -/
theorem IsTwistorQuotient.injOn_mfderiv_twistor_ker_base
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Function.Injective
      ((mfderiv IB IT π_T b).toLinearMap.comp
        (LinearMap.ker (mfderiv IB IM π_M b).toLinearMap).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨v, hvM⟩ hvT
  ext
  change v = 0
  have hvT' : v ∈ LinearMap.ker (mfderiv IB IT π_T b).toLinearMap := hvT
  exact Disjoint.le_bot (hTw.disjoint_ker_base_ker_twistor b) ⟨hvM, hvT'⟩

/-- Tangent-injectivity (immersivity) of `π_M` restricted to the Lax distribution `D b`, so
`F̂_p → F_p` is immersive at every `b ∈ B`. -/
theorem IsTwistorQuotient.injOn_mfderiv_base_distribution
    (hTw : IsTwistorQuotient IM IB IT π_M π_T D) (b : B) :
    Function.Injective ((mfderiv IB IM π_M b).toLinearMap.comp (D b).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨v, hvD⟩ hvM
  ext
  change v = 0
  have hvM' : v ∈ LinearMap.ker (mfderiv IB IM π_M b).toLinearMap := hvM
  exact Disjoint.le_bot (hTw.fibers_disjoint b) ⟨hvM', hvD⟩

end TwistorIncidence

/-! ### Level sets of induced coordinates and projected Lax leaves -/

section InducedCoordFoliation

variable {EM HM M EB HB B ET HT Tw EM' HM' M' : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace Tw] [ChartedSpace HT Tw]
  [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [TopologicalSpace HM']
  {IM' : ModelWithCorners ℝ EM' HM'} [TopologicalSpace M'] [ChartedSpace HM' M']
  {π_M : B → M} {π_T : B → Tw} {D : ∀ b : B, Submodule ℝ (TangentSpace IB b)}
  {m k n : ℕ} {T : Fin m → Set Tw} {coords : Fin m → Tw → Fin k → ℝ}
  {sel : Fin n → Fin m × Fin k} {ι_M' : M' → Fin n → ℝ} {ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'}

/-- Every projected twistor leaf `F_p` over a point `p ∈ T_s` with `coords s p j = c` is contained
in the coordinate level set `{y : M | ι_M' (ϕ y) i = c}`. -/
theorem projectedTwistorLeaf_subset_levelSet_inducedCoord
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) {c : ℝ} {p : Tw} (hpT : p ∈ T (sel i).1)
    (hpc : coords (sel i).1 p (sel i).2 = c) :
    projectedTwistorLeaf π_M π_T p ⊆ {y : M | ι_M' (ϕ y) i = c} := by
  intro y hy
  have hpγ : p ∈ twistorCurve π_M π_T y :=
    (mem_twistorCurve_iff_mem_projectedTwistorLeaf π_M π_T y p).2 hy
  have hp_eq : p = pointIntersection hCoord.transversal y (sel i).1 :=
    pointIntersection_eq_of_mem hCoord.transversal hpγ hpT
  change ι_M' (ϕ y) i = c
  rw [hCoord.coord_eq y, inducedCoordMap_apply, ← hp_eq, hpc]

/-- For every `x ∈ M` with `i`-th induced coordinate equal to `c`, the unique intersection point
`p = γ_{x,u} ∩ T_s` satisfies `p ∈ T_s`, `coords s p j = c`, `x ∈ F_p`, and `F_p` lies inside the
level set `{y : M | ι_M' (ϕ y) i = c}`. -/
theorem pointIntersection_mem_slice_and_leaf_subset
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) {c : ℝ} {x : M} (hx : ι_M' (ϕ x) i = c) :
    let s := (sel i).1
    let j := (sel i).2
    let p := pointIntersection hCoord.transversal x s
    p ∈ {q ∈ T s | coords s q j = c} ∧
      x ∈ projectedTwistorLeaf π_M π_T p ∧
      projectedTwistorLeaf π_M π_T p ⊆ {y : M | ι_M' (ϕ y) i = c} := by
  intro s j p
  have hpT : p ∈ T s := pointIntersection_mem_submanifold hCoord.transversal x s
  have hpc : coords s p j = c := by
    have h1 := hCoord.coord_eq x
    have h2 := congrArg (fun f : Fin n → ℝ ↦ f i) h1
    rw [inducedCoordMap_apply] at h2
    exact h2.symm.trans hx
  have hxF : x ∈ projectedTwistorLeaf π_M π_T p :=
    (mem_twistorCurve_iff_mem_projectedTwistorLeaf π_M π_T x p).1
      (pointIntersection_mem_twistorCurve hCoord.transversal x s)
  exact ⟨⟨hpT, hpc⟩, hxF, projectedTwistorLeaf_subset_levelSet_inducedCoord hCoord i hpT hpc⟩

/-- For coordinates `ι_M' ∘ ϕ` induced by a transversal system `T`, each coordinate level set
`{x : M | ι_M' (ϕ x) i = c}` is the union of the projected Lax integral leaves
`F_p = projectedTwistorLeaf π_M π_T p` as `p` ranges over the slice
`{q ∈ T (sel i).1 | coords (sel i).1 q (sel i).2 = c}`. -/
theorem levelSet_inducedCoord_eq_biUnion_projectedTwistorLeaf
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) (c : ℝ) :
    {x : M | ι_M' (ϕ x) i = c} =
      ⋃ p ∈ {q ∈ T (sel i).1 | coords (sel i).1 q (sel i).2 = c},
        projectedTwistorLeaf π_M π_T p := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨hpS, hxF, -⟩ := pointIntersection_mem_slice_and_leaf_subset hCoord i hx
    exact ⟨pointIntersection hCoord.transversal x (sel i).1, hpS, hxF⟩
  · rintro ⟨p, ⟨hpT, hpc⟩, hxF⟩
    exact projectedTwistorLeaf_subset_levelSet_inducedCoord hCoord i hpT hpc hxF

/-- Along any fiber `π_T⁻¹({π_T b})` over a point `π_T b ∈ T_s`, the `i`-th induced coordinate
composed with `π_M` is constant and equal to `coords s (π_T b) j`. -/
theorem inducedCoord_comp_base_eq_of_mem_submanifold
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) {b b' : B} (hb : π_T b ∈ T (sel i).1) (hbb' : π_T b' = π_T b) :
    ι_M' (ϕ (π_M b')) i = coords (sel i).1 (π_T b) (sel i).2 := by
  have hpγ : π_T b ∈ twistorCurve π_M π_T (π_M b') :=
    (mem_twistorCurve π_M π_T (π_M b') (π_T b)).2 ⟨b', rfl, hbb'⟩
  have hp_eq : π_T b = pointIntersection hCoord.transversal (π_M b') (sel i).1 :=
    pointIntersection_eq_of_mem hCoord.transversal hpγ hb
  rw [hCoord.coord_eq (π_M b'), inducedCoordMap_apply, ← hp_eq]

/-- In a boundaryless source manifold `B`, any vertical tangent vector `v ∈ ker(dπ_T b)` of a
smooth submersion `π_T : B → Tw` is the velocity at `0` of a smooth curve lying locally inside the
fiber `π_T⁻¹({π_T b})`. -/
private theorem exists_vertical_curve_of_mem_ker_submersion [IB.Boundaryless]
    (hSub : Manifold.IsSubmersion IB IT ∞ π_T) (b : B)
    {v : TangentSpace IB b} (hv : v ∈ LinearMap.ker (mfderiv IB IT π_T b).toLinearMap) :
    ∃ γ : ℝ → B, γ 0 = b ∧ ContMDiffAt 𝓘(ℝ, ℝ) IB ∞ γ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), π_T (γ t) = π_T b) ∧
      mfderiv 𝓘(ℝ, ℝ) IB γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = v := by
  let h := (hSub.isSubmersionAt b).isSubmersionAtOfComplement_complement
  let e := h.domChart.extend IB
  have hbe : b ∈ e.source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact h.mem_domChart_source
  let u₀ : EB := e b
  let w : EB := mfderiv IB 𝓘(ℝ, EB) e b v
  have hw1 : (h.equiv w).1 = 0 :=
    (h.mfderiv_eq_zero_iff (by simp) h.mem_domChart_source v).1 hv
  let α : ℝ → EB := fun t ↦ u₀ + t • w
  let γ : ℝ → B := fun t ↦ e.symm (α t)
  have hα_cd : ContDiff ℝ ∞ α :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hu₀_mem : α 0 ∈ e.target := by
    simp only [α, zero_smul, add_zero, u₀]
    exact e.map_source hbe
  have he_open : IsOpen e.target := h.domChart.isOpen_extend_target
  have hV : α ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    (he_open.preimage hα_cd.continuous).mem_nhds hu₀_mem
  have hγ0 : γ 0 = b := by
    simp only [γ, α, zero_smul, add_zero, u₀]
    exact e.left_inv hbe
  have hγ_smooth : ContMDiffAt 𝓘(ℝ, ℝ) IB ∞ γ 0 := by
    have hsymm_on : ContMDiffOn 𝓘(ℝ, EB) IB ∞ e.symm e.target := by
      rw [OpenPartialHomeomorph.extend_target']
      exact contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
    have hsymm_at : ContMDiffAt 𝓘(ℝ, EB) IB ∞ e.symm (α 0) :=
      hsymm_on.contMDiffAt (he_open.mem_nhds hu₀_mem)
    exact hsymm_at.comp 0 hα_cd.contMDiff.contMDiffAt
  have hγ_fiber : ∀ᶠ t in 𝓝 (0 : ℝ), π_T (γ t) = π_T b := by
    filter_upwards [hV] with t ht
    have hγt_src : γ t ∈ h.domChart.source := by
      rw [← h.domChart.extend_source (I := IB)]
      exact e.map_target ht
    refine (h.codChart.extend IT).injOn
      (by rw [h.codChart.extend_source]; exact h.source_subset_preimage_source hγt_src)
      (by rw [h.codChart.extend_source]; exact h.mem_codChart_source) ?_
    rw [h.codChart_extend_apply hγt_src, h.codChart_extend_apply h.mem_domChart_source,
      h.projection_apply, h.projection_apply]
    change (h.equiv (e (e.symm (α t)))).1 = (h.equiv u₀).1
    rw [e.right_inv ht]
    simp only [α, map_add, map_smul, Prod.fst_add, Prod.smul_fst, hw1, smul_zero, add_zero]
  have hγ_vel : mfderiv 𝓘(ℝ, ℝ) IB γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = v := by
    have he_inv : (mfderiv IB 𝓘(ℝ, EB) e b).IsInvertible :=
      isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas)
        h.mem_domChart_source
    have he_mdiff : MDifferentiableAt IB 𝓘(ℝ, EB) e b :=
      (h.domChart.contMDiffAt_extend h.domChart_mem_maximalAtlas
        h.mem_domChart_source).mdifferentiableAt (by simp)
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) IB γ 0 := hγ_smooth.mdifferentiableAt (by simp)
    have heγ_eq : e ∘ γ =ᶠ[𝓝 (0 : ℝ)] α := by
      filter_upwards [hV] with t ht
      exact e.right_inv ht
    have hleft : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EB) (e ∘ γ) 0
        ((mfderiv IB 𝓘(ℝ, EB) e b).comp (mfderiv 𝓘(ℝ, ℝ) IB γ 0)) := by
      have hγ_has := hγ_mdiff.hasMFDerivAt
      have he_has : HasMFDerivAt IB 𝓘(ℝ, EB) e (γ 0) (mfderiv IB 𝓘(ℝ, EB) e b) := by
        rw [hγ0]
        exact he_mdiff.hasMFDerivAt
      exact he_has.comp 0 hγ_has
    have hα_fderiv : HasFDerivAt α ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add u₀
    have hright := hα_fderiv.hasMFDerivAt.congr_of_eventuallyEq heγ_eq
    have huniq := DFunLike.congr_fun (hasMFDerivAt_unique hleft hright)
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
    have hrhs : ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 1 = w := by simp
    change (mfderiv IB 𝓘(ℝ, EB) e b)
        (mfderiv 𝓘(ℝ, ℝ) IB γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 1 at huniq
    rw [hrhs] at huniq
    exact he_inv.injective huniq
  exact ⟨γ, hγ0, hγ_smooth, hγ_fiber, hγ_vel⟩

/-- On a boundaryless bundle `B`, at every lift `b ∈ B` of a point `π_T b ∈ T (sel i).1`, every
vector `v ∈ D b` pushes forward under `dπ_M` to a tangent vector annihilated by the differential of
the `i`-th induced coordinate function `x ↦ ι_M' (ϕ x) i`. -/
theorem mfderiv_inducedCoord_apply_mfderiv_base_eq_zero [IB.Boundaryless]
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) {b : B} (hb : π_T b ∈ T (sel i).1)
    {v : TangentSpace IB b} (hv : v ∈ D b) :
    mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ ι_M' (ϕ x) i) (π_M b) (mfderiv IB IM π_M b v) = 0 := by
  have hv_ker : v ∈ LinearMap.ker (mfderiv IB IT π_T b).toLinearMap := by
    rw [hCoord.twistorQuotient.ker_twistor_eq b]
    exact hv
  obtain ⟨γ, rfl, hγ_smooth, hγ_fiber, rfl⟩ :=
    exists_vertical_curve_of_mem_ker_submersion hCoord.twistorQuotient.isSubmersion_twistor b
      hv_ker
  let f : M → ℝ := fun x ↦ ι_M' (ϕ x) i
  have hf_smooth : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f := by
    change ContMDiff IM 𝓘(ℝ, ℝ) ∞ ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) ∘ ι_M' ∘ ϕ)
    exact (ContinuousLinearMap.proj i).contDiff.contMDiff.comp
      (hCoord.contMDiff_target_coord.comp ϕ.contMDiff)
  have hπM_smooth : ContMDiff IB IM ∞ π_M :=
    hCoord.twistorQuotient.isSubmersion_base.contMDiff
  have hf_mdiff : MDifferentiableAt IM 𝓘(ℝ, ℝ) f (π_M (γ 0)) :=
    (hf_smooth (π_M (γ 0))).mdifferentiableAt (by simp)
  have hπM_mdiff : MDifferentiableAt IB IM π_M (γ 0) :=
    (hπM_smooth (γ 0)).mdifferentiableAt (by simp)
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) IB γ 0 :=
    hγ_smooth.mdifferentiableAt (by simp)
  have hcomp_has : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ π_M ∘ γ) 0
      ((mfderiv IM 𝓘(ℝ, ℝ) f (π_M (γ 0))).comp
        ((mfderiv IB IM π_M (γ 0)).comp (mfderiv 𝓘(ℝ, ℝ) IB γ 0))) :=
    hf_mdiff.hasMFDerivAt.comp 0 (hπM_mdiff.hasMFDerivAt.comp 0 hγ_mdiff.hasMFDerivAt)
  have hconst_eq :
      (f ∘ π_M ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ coords (sel i).1 (π_T (γ 0)) (sel i).2 := by
    filter_upwards [hγ_fiber] with t ht
    exact inducedCoord_comp_base_eq_of_mem_submanifold hCoord i hb ht
  have hconst_has : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ π_M ∘ γ) 0 0 :=
    (hasFDerivAt_const (coords (sel i).1 (π_T (γ 0)) (sel i).2)
      (0 : ℝ)).hasMFDerivAt.congr_of_eventuallyEq hconst_eq
  have huniq := DFunLike.congr_fun (hasMFDerivAt_unique hcomp_has hconst_has)
    ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
  simpa only [f, ContinuousLinearMap.comp_apply, zero_apply] using huniq

/-- On a boundaryless bundle `B`, at every lift `b ∈ B` of `π_T b ∈ T (sel i).1`, the projected
Lax distribution `dπ_M(D b)` is contained in the kernel `ker(d(x^i))` of the differential of the
`i`-th induced coordinate `x^i = ι_M' (ϕ x) i` at `π_M b`. -/
theorem map_distribution_le_ker_mfderiv_inducedCoord [IB.Boundaryless]
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) {b : B} (hb : π_T b ∈ T (sel i).1) :
    Submodule.map (mfderiv IB IM π_M b).toLinearMap (D b) ≤
      LinearMap.ker (mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ ι_M' (ϕ x) i) (π_M b)).toLinearMap := by
  rintro _ ⟨v, hv, rfl⟩
  exact mfderiv_inducedCoord_apply_mfderiv_base_eq_zero hCoord i hb hv

/-- On a boundaryless bundle `B` over a finite-dimensional base `M`, when `D b` has codimension
`1` in `M` (`finrank ℝ EM = finrank ℝ (D b) + 1`, as when `dim Tw = 2`) and the `i`-th induced
coordinate has nonzero differential at `π_M b`, the projected Lax distribution `dπ_M(D b)` equals
the full kernel `ker(d(x^i))` of the level-set foliation `x^i = const`. -/
theorem map_distribution_eq_ker_mfderiv_inducedCoord [FiniteDimensional ℝ EM] [IB.Boundaryless]
    (hCoord : IsInducedCoordinates IM IB IT IM' π_M π_T D T coords sel ι_M' ϕ)
    (i : Fin n) {b : B} (hb : π_T b ∈ T (sel i).1)
    (hdim : Module.finrank ℝ EM = Module.finrank ℝ (D b) + 1)
    (hnc : mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ ι_M' (ϕ x) i) (π_M b) ≠ 0) :
    Submodule.map (mfderiv IB IM π_M b).toLinearMap (D b) =
      LinearMap.ker (mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ ι_M' (ϕ x) i) (π_M b)).toLinearMap := by
  have hle := map_distribution_le_ker_mfderiv_inducedCoord hCoord i hb
  have hinj := hCoord.twistorQuotient.injOn_mfderiv_base_distribution b
  have hmap_eq : Submodule.map (mfderiv IB IM π_M b).toLinearMap (D b) =
      LinearMap.range ((mfderiv IB IM π_M b).toLinearMap.comp (D b).subtype) := by
    ext w
    simp
  have hfin_map :
      Module.finrank ℝ (Submodule.map (mfderiv IB IM π_M b).toLinearMap (D b)) =
        Module.finrank ℝ (D b) := by
    rw [hmap_eq]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm
  let c₀ : ℝ := ι_M' (ϕ (π_M b)) i
  let eR : TangentSpace 𝓘(ℝ, ℝ) c₀ ≃L[ℝ] ℝ := NormedSpace.fromTangentSpace c₀
  let Lf : TangentSpace IM (π_M b) →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) c₀ :=
    (mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ ι_M' (ϕ x) i) (π_M b)).toLinearMap
  have hsurj : Function.Surjective Lf := by
    have hex : ∃ w, eR (Lf w) ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hnc
      ext w
      exact eR.injective ((hzero w).trans (map_zero eR).symm)
    obtain ⟨w, hw⟩ := hex
    intro y
    refine ⟨(eR y / eR (Lf w)) • w, ?_⟩
    apply eR.injective
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  have hrng : LinearMap.range Lf = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker Lf
  have hfin_R : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) c₀) = 1 := by
    rw [eR.toLinearEquiv.finrank_eq, Module.finrank_self]
  rw [hrng, finrank_top, hfin_R] at hrn
  change 1 + Module.finrank ℝ (LinearMap.ker Lf) = Module.finrank ℝ EM at hrn
  have hfin_ker : Module.finrank ℝ (LinearMap.ker Lf) = Module.finrank ℝ (D b) := by omega
  have : FiniteDimensional ℝ (TangentSpace IM (π_M b)) := ‹FiniteDimensional ℝ EM›
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_map.trans hfin_ker.symm)

/-- Specialization of `map_distribution_eq_ker_mfderiv_inducedCoord` to Euclidean target
coordinates `M' = (Fin n → ℝ)` with `ι_M' = id`, where nonvanishing of `d(ϕ^i)` holds
automatically because `ϕ` is a diffeomorphism. -/
theorem map_distribution_eq_ker_mfderiv_inducedCoord_euclidean
    [FiniteDimensional ℝ EM] [IB.Boundaryless]
    {ϕ_E : M ≃ₘ^∞⟮IM, 𝓘(ℝ, Fin n → ℝ)⟯ (Fin n → ℝ)}
    (hCoord : IsInducedCoordinates IM IB IT 𝓘(ℝ, Fin n → ℝ) π_M π_T D T coords sel id ϕ_E)
    (i : Fin n) {b : B} (hb : π_T b ∈ T (sel i).1)
    (hdim : Module.finrank ℝ EM = Module.finrank ℝ (D b) + 1) :
    Submodule.map (mfderiv IB IM π_M b).toLinearMap (D b) =
      LinearMap.ker (mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ ϕ_E x i) (π_M b)).toLinearMap := by
  refine map_distribution_eq_ker_mfderiv_inducedCoord hCoord i hb hdim ?_
  intro hzero
  let y₀ : Fin n → ℝ := ϕ_E (π_M b)
  let eᵢ : TangentSpace 𝓘(ℝ, Fin n → ℝ) y₀ := stdBasisVec i
  let v : TangentSpace IM (π_M b) := mfderiv 𝓘(ℝ, Fin n → ℝ) IM ϕ_E.symm y₀ eᵢ
  have hv_apply : mfderiv IM 𝓘(ℝ, Fin n → ℝ) ϕ_E (π_M b) v = eᵢ :=
    ϕ_E.mfderiv_apply_mfderiv_symm_apply (by simp) (π_M b) eᵢ
  have hproj_f : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ)
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) y₀
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := y₀)).hasMFDerivAt
  have hcomp : mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ id (ϕ_E x) i) (π_M b) v =
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) y₀
        (mfderiv IM 𝓘(ℝ, Fin n → ℝ) ϕ_E (π_M b) v) :=
    mfderiv_comp_apply (π_M b) hproj_f.mdifferentiableAt
      (ϕ_E.mdifferentiable (by simp) (π_M b)) v
  rw [hv_apply, hproj_f.mfderiv] at hcomp
  have h0 : mfderiv IM 𝓘(ℝ, ℝ) (fun x ↦ id (ϕ_E x) i) (π_M b) v = 0 := by
    rw [hzero, zero_apply]
  have h1 : (0 : ℝ) = stdBasisVec i i := h0.symm.trans hcomp
  rw [stdBasisVec_apply_self] at h1
  exact zero_ne_one h1

end InducedCoordFoliation

/-! ### Pullback Lax systems under coordinate diffeomorphisms -/

section PullbackLaxEquivalence

variable {EM HM M EM' HM' M' ES HS S : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [TopologicalSpace HM']
  {IM' : ModelWithCorners ℝ EM' HM'} [TopologicalSpace M'] [ChartedSpace HM' M']
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]

/-- Transport of a Lax operator family `L` on `M × S` to `M' × S` along the product diffeomorphism
`ϕ × id_S : M × S ≃ₘ^∞ M' × S` associated to a base coordinate diffeomorphism
`ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'`. -/
noncomputable def pullbackLaxOperator (IM : ModelWithCorners ℝ EM HM)
    (IM' : ModelWithCorners ℝ EM' HM') (IS : ModelWithCorners ℝ ES HS) {F ι : Type*}
    (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M')
    (L : ι → (M × S → F) → ∀ b : M × S, TangentSpace (IM.prod IS) b)
    (i : ι) (v' : M' × S → F) (b' : M' × S) : TangentSpace (IM'.prod IS) b' :=
  VectorField.mpullback (IM'.prod IS) (IM.prod IS)
    (ϕ.prodCongr (Diffeomorph.refl IS S ∞)).symm
    (L i (v' ∘ ϕ.prodCongr (Diffeomorph.refl IS S ∞))) b'

theorem pullbackLaxOperator_def (IM : ModelWithCorners ℝ EM HM)
    (IM' : ModelWithCorners ℝ EM' HM') (IS : ModelWithCorners ℝ ES HS) {F ι : Type*}
    (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M')
    (L : ι → (M × S → F) → ∀ b : M × S, TangentSpace (IM.prod IS) b)
    (i : ι) (v' : M' × S → F) (b' : M' × S) :
    pullbackLaxOperator IM IM' IS ϕ L i v' b' =
      VectorField.mpullback (IM'.prod IS) (IM.prod IS)
        (ϕ.prodCongr (Diffeomorph.refl IS S ∞)).symm
        (L i (v' ∘ ϕ.prodCongr (Diffeomorph.refl IS S ∞))) b' := by
  rfl

/-- Germ locality (`IsLocalLaxOperator`) is preserved when transporting a Lax operator along
`ϕ × id_S`. -/
theorem IsLocalLaxOperator.pullback {F ι : Type*} (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M')
    {L : ι → (M × S → F) → ∀ b : M × S, TangentSpace (IM.prod IS) b} {i : ι}
    (hLoc : IsLocalLaxOperator (IB := IM.prod IS) (L i)) :
    IsLocalLaxOperator (IB := IM'.prod IS) (pullbackLaxOperator IM IM' IS ϕ L i) := by
  rw [isLocalLaxOperator_def] at hLoc ⊢
  intro s₁ s₂ b' hs
  let Φ := ϕ.prodCongr (Diffeomorph.refl IS S ∞)
  have htend : Tendsto Φ (𝓝 (Φ.symm b')) (𝓝 (Φ (Φ.symm b'))) :=
    Φ.continuous.continuousAt.tendsto
  rw [Φ.apply_symm_apply b'] at htend
  have hcomp : ∀ᶠ z in 𝓝 (Φ.symm b'), (s₁ ∘ Φ) z = (s₂ ∘ Φ) z := htend.eventually hs
  simp only [pullbackLaxOperator_def, VectorField.mpullback]
  congr 1
  exact hLoc hcomp

/-- At every point `b ∈ M × S`, the differential of `Φ = ϕ × id_S` maps the Lax distribution of
`(L, u)` onto the Lax distribution of `(pullbackLaxOperator ϕ L, u ∘ ϕ⁻¹)`. -/
theorem mfderiv_mem_trivialLaxDistribution_pullbackLaxOperator_iff {F ι : Type*}
    (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M')
    (L : ι → (M × S → F) → ∀ b : M × S, TangentSpace (IM.prod IS) b)
    (u : M → F) (b : M × S) (v : TangentSpace (IM.prod IS) b) :
    v ∈ trivialLaxDistribution (IM.prod IS) Prod.fst L u b ↔
      mfderiv (IM.prod IS) (IM'.prod IS) (ϕ.prodCongr (Diffeomorph.refl IS S ∞)) b v ∈
        trivialLaxDistribution (IM'.prod IS) Prod.fst
          (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u)
          ((ϕ.prodCongr (Diffeomorph.refl IS S ∞)) b) := by
  let Φ := ϕ.prodCongr (Diffeomorph.refl IS S ∞)
  let A := (mfderiv (IM.prod IS) (IM'.prod IS) Φ b).toLinearMap
  let uhat : M × S → F := pullbackBundleSection (U := fun _ ↦ F) Prod.fst u
  let uhat' : M' × S → F :=
    pullbackBundleSection (U := fun _ ↦ F) Prod.fst (pulledBackSection ϕ u)
  have hsec : uhat' ∘ Φ = uhat := by
    ext ⟨x, s⟩
    change pullbackBundleSection (U := fun _ ↦ F) Prod.fst (pulledBackSection ϕ u) (Φ (x, s)) =
      pullbackBundleSection (U := fun _ ↦ F) Prod.fst u (x, s)
    rw [pullbackBundleSection_apply, pullbackBundleSection_apply]
    change pulledBackSection ϕ u (ϕ x) = u x
    simp
  have hgen (i : ι) : A (L i uhat b) = pullbackLaxOperator IM IM' IS ϕ L i uhat' (Φ b) := by
    apply (Φ.symm.isInvertible_mfderiv (by simp) (x := Φ b)).injective
    have h1 := Φ.mfderiv_symm_apply_mfderiv_apply (by simp) b (L i uhat b)
    have h2 : mfderiv (IM'.prod IS) (IM.prod IS) Φ.symm (Φ b)
        (pullbackLaxOperator IM IM' IS ϕ L i uhat' (Φ b)) =
        L i uhat (Φ.symm (Φ b)) := by
      rw [pullbackLaxOperator_def, hsec]
      exact Φ.symm.mfderiv_apply_mpullback (by simp) (L i uhat) (Φ b)
    change mfderiv (IM'.prod IS) (IM.prod IS) Φ.symm (Φ b)
        (mfderiv (IM.prod IS) (IM'.prod IS) Φ b (L i uhat b)) = _
    rw [h1, h2]
    have hb_eq : Φ.symm (Φ b) = b := Φ.symm_apply_apply b
    clear h1 h2
    rw [hb_eq]
  have hA_inj : Function.Injective A :=
    (Φ.isInvertible_mfderiv (by simp) (x := b)).injective
  have hd₁ : trivialLaxDistribution (IM.prod IS) Prod.fst L u b =
      Submodule.span ℝ (Set.range fun i ↦ L i uhat b) :=
    laxDistribution_def (IM.prod IS) Prod.fst (U := fun _ ↦ F) L u b
  have hd₂ : trivialLaxDistribution (IM'.prod IS) Prod.fst
        (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u) (Φ b) =
      Submodule.span ℝ
        (Set.range fun i ↦ pullbackLaxOperator IM IM' IS ϕ L i uhat' (Φ b)) :=
    laxDistribution_def (IM'.prod IS) Prod.fst (U := fun _ ↦ F)
      (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u) (Φ b)
  have hmap : Submodule.map A (trivialLaxDistribution (IM.prod IS) Prod.fst L u b) =
      trivialLaxDistribution (IM'.prod IS) Prod.fst
        (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u) (Φ b) := by
    rw [hd₁, hd₂, LinearMap.map_span]
    congr 1
    ext w
    simp only [mem_image, mem_range, exists_exists_eq_and]
    exact exists_congr fun i ↦ by rw [← hgen i]
  rw [← hmap]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hwv⟩ ↦ hA_inj hwv ▸ hw⟩

/-- Pulling back a Lax system on `M × S` along a smooth coordinate diffeomorphism
`ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M'` preserves Lax solutions: `u` solves `L`
if and only if `u_* = u ∘ ϕ⁻¹` solves `pullbackLaxOperator IM IM' IS ϕ L`. -/
theorem isTrivialLaxSolution_pullbackLaxOperator_iff
    [CompleteSpace EM] [CompleteSpace EM'] [CompleteSpace ES]
    [IsManifold IM 2 M] [IsManifold IM' 2 M'] [IsManifold IS 2 S] {F ι : Type*}
    (ϕ : M ≃ₘ^∞⟮IM, IM'⟯ M')
    (L : ι → (M × S → F) → ∀ b : M × S, TangentSpace (IM.prod IS) b) (u : M → F) :
    have : IsManifold (IM.prod IS) 1 (M × S) := IsManifold.of_le (n := 2) (by norm_num)
    have : IsManifold (IM'.prod IS) 1 (M' × S) := IsManifold.of_le (n := 2) (by norm_num)
    IsTrivialLaxSolution (IM.prod IS) Prod.fst L u ↔
      IsTrivialLaxSolution (IM'.prod IS) Prod.fst
        (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u) := by
  have : IsManifold (IM.prod IS) 1 (M × S) := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold (IM'.prod IS) 1 (M' × S) := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold (IM.prod IS) (minSmoothness ℝ 2) (M × S) :=
    IsManifold.of_le (n := 2) (by simp)
  have : IsManifold (IM'.prod IS) (minSmoothness ℝ 2) (M' × S) :=
    IsManifold.of_le (n := 2) (by simp)
  change IsTrivialLaxSolution (IM.prod IS) Prod.fst L u ↔
    IsTrivialLaxSolution (IM'.prod IS) Prod.fst
      (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u)
  let Φ := ϕ.prodCongr (Diffeomorph.refl IS S ∞)
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  have hmid :
      TauCeti.IsInvolutiveDistribution (IM.prod IS)
          (laxDistribution (IM.prod IS) Prod.fst (U := fun _ ↦ F) L u) ↔
        TauCeti.IsInvolutiveDistribution (IM'.prod IS)
          (laxDistribution (IM'.prod IS) Prod.fst (U := fun _ ↦ F)
            (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u)) := by
    constructor
    · intro hD
      exact hD.diffeomorph Φ hn
        (mfderiv_mem_trivialLaxDistribution_pullbackLaxOperator_iff ϕ L u)
    · intro hD'
      refine hD'.diffeomorph Φ.symm hn fun b' w ↦ ?_
      have hiff := mfderiv_mem_trivialLaxDistribution_pullbackLaxOperator_iff ϕ L u (Φ.symm b')
        (mfderiv (IM'.prod IS) (IM.prod IS) Φ.symm b' w)
      have hinv := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) b' w
      have hss : Φ.symm.symm = Φ := by ext x <;> rfl
      rw [hss] at hinv
      change _ ↔ mfderiv (IM.prod IS) (IM'.prod IS) Φ (Φ.symm b')
        (mfderiv (IM'.prod IS) (IM.prod IS) Φ.symm b' w) ∈
          trivialLaxDistribution (IM'.prod IS) Prod.fst
            (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u) (Φ (Φ.symm b')) at hiff
      rw [hinv] at hiff
      have hb'_eq : Φ (Φ.symm b') = b' := Φ.apply_symm_apply b'
      revert hiff
      clear hinv
      rw [hb'_eq]
      exact fun h ↦ h.symm
  exact (isLaxSolution_iff (IM.prod IS) Prod.fst (U := fun _ ↦ F) L u).trans
    (hmid.trans
      (isLaxSolution_iff (IM'.prod IS) Prod.fst (U := fun _ ↦ F)
        (pullbackLaxOperator IM IM' IS ϕ L) (pulledBackSection ϕ u)).symm)

end PullbackLaxEquivalence

/-! ### Bijection of solution spaces and two-transversal transitions -/

section DeformationEquivalence

variable {EM HM M EB HB B EM' HM' M' EB' HB' B' : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [TopologicalSpace HM']
  {IM' : ModelWithCorners ℝ EM' HM'} [TopologicalSpace M'] [ChartedSpace HM' M']
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' 1 B']
  {π_M : B → M} {π_M' : B' → M'} {F ι ι' : Type*}
  {L : ι → (B → F) → ∀ b : B, TangentSpace IB b}
  {L' : ι' → (B' → F) → ∀ b' : B', TangentSpace IB' b'}
  {n : ℕ} {ι_M : M → Fin n → ℝ} {ι_M' : M' → Fin n → ℝ}
  {ϕ : (M → F) → (M ≃ₘ^∞⟮IM, IM'⟯ M')}
  {ψ : (M' → F) → (M' ≃ₘ^∞⟮IM', IM⟯ M)}

/-- Explicit equivalence between Lax solution spaces induced by a deformation `hDef` between Lax
systems `L` on `M` and `L'` on `M'`, sending each solution `u` to `u ∘ (ϕ u)⁻¹` with inverse
`u' ↦ u' ∘ (ψ u')⁻¹`. -/
noncomputable def deformationSolutionEquiv
    (hDef : IsDeformation IM IB IM' IB' π_M π_M' L L' ι_M ι_M' ϕ ψ) :
    {u : M → F // IsTrivialLaxSolution IB π_M L u} ≃
      {u' : M' → F // IsTrivialLaxSolution IB' π_M' L' u'} where
  toFun u := ⟨pulledBackSection (ϕ u.1) u.1, hDef.weak_forward.maps_solutions u.1 u.2⟩
  invFun u' := ⟨pulledBackSection (ψ u'.1) u'.1, hDef.weak_backward.maps_solutions u'.1 u'.2⟩
  left_inv u := Subtype.ext (hDef.left_inv_on_solutions u.1 u.2)
  right_inv u' := Subtype.ext (hDef.right_inv_on_solutions u'.1 u'.2)

@[simp]
theorem coe_deformationSolutionEquiv_apply
    (hDef : IsDeformation IM IB IM' IB' π_M π_M' L L' ι_M ι_M' ϕ ψ)
    (u : {u : M → F // IsTrivialLaxSolution IB π_M L u}) :
    ((deformationSolutionEquiv hDef u : {u' : M' → F // IsTrivialLaxSolution IB' π_M' L' u'}) :
      M' → F) = pulledBackSection (ϕ u.1) u.1 := by
  rfl

@[simp]
theorem coe_deformationSolutionEquiv_symm_apply
    (hDef : IsDeformation IM IB IM' IB' π_M π_M' L L' ι_M ι_M' ϕ ψ)
    (u' : {u' : M' → F // IsTrivialLaxSolution IB' π_M' L' u'}) :
    (((deformationSolutionEquiv hDef).symm u' : {u : M → F // IsTrivialLaxSolution IB π_M L u}) :
      M → F) = pulledBackSection (ψ u'.1) u'.1 := by
  rfl

/-- For a deformation `hDef` between Lax systems `L` on `M` and `L'` on `M'`, the induced
pullback equivalence `deformationSolutionEquiv hDef` (`u ↦ u ∘ (ϕ u)⁻¹`) is a bijection from the
solution space of `L` onto the solution space of `L'`. -/
theorem bijective_deformationSolutionEquiv
    (hDef : IsDeformation IM IB IM' IB' π_M π_M' L L' ι_M ι_M' ϕ ψ) :
    Function.Bijective (deformationSolutionEquiv hDef) :=
  (deformationSolutionEquiv hDef).bijective

/-- Existence of a bijection between the Lax solution spaces of `L` and `L'` whenever `L'` is a
deformation of `L` via `(ϕ, ψ)`. -/
theorem exists_solution_bijection_of_isDeformation
    (hDef : IsDeformation IM IB IM' IB' π_M π_M' L L' ι_M ι_M' ϕ ψ) :
    Nonempty ({u : M → F // IsTrivialLaxSolution IB π_M L u} ≃
      {u' : M' → F // IsTrivialLaxSolution IB' π_M' L' u'}) :=
  ⟨deformationSolutionEquiv hDef⟩

end DeformationEquivalence

section TwoTransversalTransition

variable {EM HM M EB HB B ET HT Tw EM₁ HM₁ M₁ EM₂ HM₂ M₂ : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace Tw] [ChartedSpace HT Tw]
  [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁] [TopologicalSpace HM₁]
  {IM₁ : ModelWithCorners ℝ EM₁ HM₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁]
  [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂] [TopologicalSpace HM₂]
  {IM₂ : ModelWithCorners ℝ EM₂ HM₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂]

/-- Forward-backward transition involution for two coordinate diffeomorphisms
`ϕ₁ : M ≃ₘ^∞⟮IM, IM₁⟯ M₁` and `ϕ₂ : M ≃ₘ^∞⟮IM, IM₂⟯ M₂` on `M`: pulling back along
`ϕ₁₂ = ϕ₁.symm.trans ϕ₂` and then `ϕ₂₁ = ϕ₂.symm.trans ϕ₁` (and vice versa) recovers `u₁` and
`u₂`, i.e., `(u₁_*)_* = u₁` and `(u₂_*)_* = u₂`. -/
theorem pulledBackSection_two_transversal_involution {F : Type*}
    (ϕ₁ : M ≃ₘ^∞⟮IM, IM₁⟯ M₁) (ϕ₂ : M ≃ₘ^∞⟮IM, IM₂⟯ M₂)
    (u₁ : M₁ → F) (u₂ : M₂ → F) :
    pulledBackSection (ϕ₂.symm.trans ϕ₁) (pulledBackSection (ϕ₁.symm.trans ϕ₂) u₁) = u₁ ∧
      pulledBackSection (ϕ₁.symm.trans ϕ₂) (pulledBackSection (ϕ₂.symm.trans ϕ₁) u₂) = u₂ := by
  constructor
  · ext y₁
    simp
  · ext y₂
    simp

/-- Transporting `pulledBackSection ϕ₁ u` along the transition diffeomorphism
`ϕ₁.symm.trans ϕ₂ : M₁ ≃ₘ^∞ M₂` between two transversal-induced coordinate systems on the same
twistor space `Tw` yields `pulledBackSection ϕ₂ u`, with target coordinates given by the second
transversal intersection map. -/
theorem pulledBackSection_two_transversal_transition
    {π_M : B → M} {π_T : B → Tw} {D : ∀ b : B, Submodule ℝ (TangentSpace IB b)}
    {m₁ k₁ m₂ k₂ n : ℕ} {T₁ : Fin m₁ → Set Tw} {T₂ : Fin m₂ → Set Tw}
    {coords₁ : Fin m₁ → Tw → Fin k₁ → ℝ} {coords₂ : Fin m₂ → Tw → Fin k₂ → ℝ}
    {sel₁ : Fin n → Fin m₁ × Fin k₁} {sel₂ : Fin n → Fin m₂ × Fin k₂}
    {ι_M₁ : M₁ → Fin n → ℝ} {ι_M₂ : M₂ → Fin n → ℝ}
    {ϕ₁ : M ≃ₘ^∞⟮IM, IM₁⟯ M₁} {ϕ₂ : M ≃ₘ^∞⟮IM, IM₂⟯ M₂}
    (_hCoord₁ : IsInducedCoordinates IM IB IT IM₁ π_M π_T D T₁ coords₁ sel₁ ι_M₁ ϕ₁)
    (hCoord₂ : IsInducedCoordinates IM IB IT IM₂ π_M π_T D T₂ coords₂ sel₂ ι_M₂ ϕ₂)
    {F : Type*} (u : M → F) :
    pulledBackSection (ϕ₁.symm.trans ϕ₂) (pulledBackSection ϕ₁ u) = pulledBackSection ϕ₂ u ∧
      ∀ y₁ : M₁, ι_M₂ ((ϕ₁.symm.trans ϕ₂) y₁) =
        inducedCoordMap hCoord₂.transversal coords₂ sel₂ (ϕ₁.symm y₁) := by
  refine ⟨?_, fun y₁ ↦ hCoord₂.coord_eq (ϕ₁.symm y₁)⟩
  ext y₂
  simp

end TwoTransversalTransition

/-! ### Global 3D smooth manifold realization and joint non-vacuity -/

section GlobalThreeDimRealization

/-- Linear-slope dispersionless Hirota/Veronese Lax pair on `B = (Fin 3 → ℝ) × ℝ` over
`M = (Fin 3 → ℝ)` associated to spectral parameters `Λ : Fin 3 → ℝ` (at
unit gradient ratios `u_3 / u_1 = u_2 / u_1 = 1`). -/
noncomputable def veroneseLinearLax (Λ : Fin 3 → ℝ) (k : Fin 2)
    (_v : ((Fin 3 → ℝ) × ℝ) → ℝ) (b : (Fin 3 → ℝ) × ℝ) :
    TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) b :=
  show (Fin 3 → ℝ) × ℝ from
    if k = 0 then
      ((b.2 - Λ 0) • stdBasisVec 0 - (b.2 - Λ 2) • stdBasisVec 2, 0)
    else
      ((b.2 - Λ 0) • stdBasisVec 0 - (b.2 - Λ 1) • stdBasisVec 1, 0)

theorem veroneseLinearLax_def (Λ : Fin 3 → ℝ) (k : Fin 2)
    (v : ((Fin 3 → ℝ) × ℝ) → ℝ) (b : (Fin 3 → ℝ) × ℝ) :
    veroneseLinearLax Λ k v b =
      (show (Fin 3 → ℝ) × ℝ from
        if k = 0 then
          ((b.2 - Λ 0) • stdBasisVec 0 - (b.2 - Λ 2) • stdBasisVec 2, 0)
        else
          ((b.2 - Λ 0) • stdBasisVec 0 - (b.2 - Λ 1) • stdBasisVec 1, 0)) := by
  rfl

/-- Each generator of `veroneseLinearLax Λ` is a germ-local Lax operator on `(Fin 3 → ℝ) × ℝ`. -/
theorem isLocalLaxOperator_veroneseLinearLax (Λ : Fin 3 → ℝ) (k : Fin 2) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)) (veroneseLinearLax Λ k) := by
  rw [isLocalLaxOperator_def]
  intro _ _ _ _
  rfl

/-- Polynomial Veronese twistor submersion `π_T : (Fin 3 → ℝ) × ℝ → (Fin 2 → ℝ)` whose fibers are
the global 2-dimensional integral planes of `veroneseLinearLax Λ`. -/
def veroneseTwistorMap (Λ : Fin 3 → ℝ) (b : (Fin 3 → ℝ) × ℝ) : Fin 2 → ℝ :=
  ![(b.2 - Λ 1) * (b.2 - Λ 2) * b.1 0 +
      (b.2 - Λ 0) * (b.2 - Λ 2) * b.1 1 +
      (b.2 - Λ 0) * (b.2 - Λ 1) * b.1 2,
    b.2]

theorem veroneseTwistorMap_def (Λ : Fin 3 → ℝ) (b : (Fin 3 → ℝ) × ℝ) :
    veroneseTwistorMap Λ b =
      ![(b.2 - Λ 1) * (b.2 - Λ 2) * b.1 0 +
          (b.2 - Λ 0) * (b.2 - Λ 2) * b.1 1 +
          (b.2 - Λ 0) * (b.2 - Λ 1) * b.1 2,
        b.2] := by
  rfl

/-- Spectral hyperplane slice `T_l = {p ∈ ℝ² | p_1 = Θ_l}` in the twistor space `Fin 2 → ℝ`. -/
def veroneseTransversalSlice (Θ : Fin 3 → ℝ) (l : Fin 3) : Set (Fin 2 → ℝ) :=
  (fun p : Fin 2 → ℝ ↦ p 1) ⁻¹' {Θ l}

theorem veroneseTransversalSlice_def (Θ : Fin 3 → ℝ) (l : Fin 3) :
    veroneseTransversalSlice Θ l = (fun p : Fin 2 → ℝ ↦ p 1) ⁻¹' {Θ l} := by
  rfl

@[simp]
theorem mem_veroneseTransversalSlice (Θ : Fin 3 → ℝ) (l : Fin 3) (p : Fin 2 → ℝ) :
    p ∈ veroneseTransversalSlice Θ l ↔ p 1 = Θ l := by
  rfl

private noncomputable def lagrangeDualVec (Λ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((Λ 0 - Λ 1) * (Λ 0 - Λ 2))⁻¹,
    ((Λ 1 - Λ 0) * (Λ 1 - Λ 2))⁻¹,
    ((Λ 2 - Λ 0) * (Λ 2 - Λ 1))⁻¹]

private theorem lagrangeDualVec_pairing {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2) (μ : ℝ) :
    (μ - Λ 1) * (μ - Λ 2) * lagrangeDualVec Λ 0 +
      (μ - Λ 0) * (μ - Λ 2) * lagrangeDualVec Λ 1 +
      (μ - Λ 0) * (μ - Λ 1) * lagrangeDualVec Λ 2 = 1 := by
  have h01' : Λ 0 - Λ 1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : Λ 0 - Λ 2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : Λ 1 - Λ 2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : Λ 1 - Λ 0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : Λ 2 - Λ 0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : Λ 2 - Λ 1 ≠ 0 := sub_ne_zero.2 h12.symm
  simp only [lagrangeDualVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

private theorem contMDiff_veroneseTwistorMap (Λ : Fin 3 → ℝ) :
    ContMDiff 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (veroneseTwistorMap Λ) := by
  refine contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · change ContDiff ℝ ∞ (fun b : (Fin 3 → ℝ) × ℝ ↦
      (b.2 - Λ 1) * (b.2 - Λ 2) * b.1 0 +
        (b.2 - Λ 0) * (b.2 - Λ 2) * b.1 1 +
        (b.2 - Λ 0) * (b.2 - Λ 1) * b.1 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun b : (Fin 3 → ℝ) × ℝ ↦ b.2)
    fun_prop

private noncomputable def veroneseTwistorCLM (Λ : Fin 3 → ℝ) (b : (Fin 3 → ℝ) × ℝ) :
    ((Fin 3 → ℝ) × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![
    ((b.2 - Λ 1) * (b.2 - Λ 2)) •
        ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)) +
      ((b.2 - Λ 0) * (b.2 - Λ 2)) •
        ((ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)) +
      ((b.2 - Λ 0) * (b.2 - Λ 1)) •
        ((ContinuousLinearMap.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)) +
      (((b.2 - Λ 2) + (b.2 - Λ 1)) * b.1 0 +
        ((b.2 - Λ 2) + (b.2 - Λ 0)) * b.1 1 +
        ((b.2 - Λ 1) + (b.2 - Λ 0)) * b.1 2) •
        ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ,
    ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ]

private theorem hasFDerivAt_veroneseTwistorMap (Λ : Fin 3 → ℝ) (b : (Fin 3 → ℝ) × ℝ) :
    HasFDerivAt (veroneseTwistorMap Λ) (veroneseTwistorCLM Λ b) b := by
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · have hμ1 := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt (x := b) |>.sub_const (Λ 1)
    have hμ2 := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt (x := b) |>.sub_const (Λ 2)
    have hμ0 := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt (x := b) |>.sub_const (Λ 0)
    have hx0 := ((ContinuousLinearMap.proj (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).hasFDerivAt (x := b)
    have hx1 := ((ContinuousLinearMap.proj (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).hasFDerivAt (x := b)
    have hx2 := ((ContinuousLinearMap.proj (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).hasFDerivAt (x := b)
    refine ((((hμ1.mul hμ2).mul hx0).add ((hμ0.mul hμ2).mul hx1)).add
      ((hμ0.mul hμ1).mul hx2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, r⟩ ↦ ?_
    simp
    ring
  · exact (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt

private theorem surjective_veroneseTwistorCLM {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2) (b : (Fin 3 → ℝ) × ℝ) :
    Function.Surjective (veroneseTwistorCLM Λ b) := by
  intro w
  let s : ℝ := (((b.2 - Λ 2) + (b.2 - Λ 1)) * b.1 0 +
      ((b.2 - Λ 2) + (b.2 - Λ 0)) * b.1 1 +
      ((b.2 - Λ 1) + (b.2 - Λ 0)) * b.1 2) * w 1
  refine ⟨((w 0 - s) • lagrangeDualVec Λ, w 1), ?_⟩
  ext i
  fin_cases i
  · have hlag := lagrangeDualVec_pairing h01 h02 h12 b.2
    simp only [veroneseTwistorCLM, ContinuousLinearMap.pi_apply]
    change (b.2 - Λ 1) * (b.2 - Λ 2) * ((w 0 - s) * lagrangeDualVec Λ 0) +
        (b.2 - Λ 0) * (b.2 - Λ 2) * ((w 0 - s) * lagrangeDualVec Λ 1) +
        (b.2 - Λ 0) * (b.2 - Λ 1) * ((w 0 - s) * lagrangeDualVec Λ 2) + s = w 0
    linear_combination (w 0 - s) * hlag
  · rfl

private theorem ker_veroneseTwistorMap_eq_laxDistribution {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2)
    (u : (Fin 3 → ℝ) → ℝ) (b : (Fin 3 → ℝ) × ℝ) :
    LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).toLinearMap =
      trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u b := by
  have hmf := (hasFDerivAt_veroneseTwistorMap Λ b).hasMFDerivAt.mfderiv
  have hd := laxDistribution_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
    (veroneseLinearLax Λ) u b
  have hle : trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u b ≤
      LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).toLinearMap := by
    change laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (veroneseLinearLax Λ) u b ≤ _
    rw [hd, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hmf]
    change veroneseTwistorCLM Λ b
      (if k = 0 then ((b.2 - Λ 0) • stdBasisVec 0 - (b.2 - Λ 2) • stdBasisVec 2, 0)
       else ((b.2 - Λ 0) • stdBasisVec 0 - (b.2 - Λ 1) • stdBasisVec 1, 0)) = 0
    fin_cases k <;>
      { ext i
        fin_cases i
        · simp [veroneseTwistorCLM, stdBasisVec_def]
          ring
        · simp [veroneseTwistorCLM] }
  have hli : LinearIndependent ℝ
      (fun k : Fin 2 ↦ veroneseLinearLax Λ k
        (pullbackBundleSection (U := fun _ ↦ ℝ) Prod.fst u) b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • ((b.2 - Λ 0) • stdBasisVec (n := 3) 0 - (b.2 - Λ 2) • stdBasisVec 2) +
        c 1 • ((b.2 - Λ 0) • stdBasisVec (n := 3) 0 - (b.2 - Λ 1) • stdBasisVec 1) = 0 := by
      let π₁ : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) b →ₗ[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun z : (Fin 3 → ℝ) × ℝ ↦ z.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let uhat := pullbackBundleSection (B := (Fin 3 → ℝ) × ℝ) (U := fun _ ↦ ℝ) Prod.fst u
      have h0 : c 0 • π₁ (veroneseLinearLax Λ 0 uhat b) +
          c 1 • π₁ (veroneseLinearLax Λ 1 uhat b) = 0 := by
        simpa [uhat, Fin.sum_univ_two, map_add, map_smul, map_zero] using congrArg π₁ hc
      exact h0
    have eq0 : (c 0 + c 1) * (b.2 - Λ 0) = 0 := by
      have h := congrArg (fun f : Fin 3 → ℝ ↦ f 0) hc'
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        stdBasisVec_def, Pi.single_apply] at h
      norm_num at h
      linarith
    have eq1 : c 1 * (b.2 - Λ 1) = 0 := by
      have h := congrArg (fun f : Fin 3 → ℝ ↦ f 1) hc'
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        stdBasisVec_def, Pi.single_apply] at h
      norm_num at h
      rcases h with h | h
      · simp [h]
      · have hb : b.2 - Λ 1 = 0 := by linarith
        simp [hb]
    have eq2 : c 0 * (b.2 - Λ 2) = 0 := by
      have h := congrArg (fun f : Fin 3 → ℝ ↦ f 2) hc'
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        stdBasisVec_def, Pi.single_apply] at h
      norm_num at h
      rcases h with h | h
      · simp [h]
      · have hb : b.2 - Λ 2 = 0 := by linarith
        simp [hb]
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hb1 : b.2 = Λ 1 := by linarith [(mul_eq_zero.1 eq1).resolve_left h1]
      rw [hb1] at eq0 eq2
      have hc0 : c 0 = 0 := (mul_eq_zero.1 eq2).resolve_right (sub_ne_zero.2 h12)
      rw [hc0, zero_add] at eq0
      exact sub_ne_zero.2 h01.symm ((mul_eq_zero.1 eq0).resolve_left h1)
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hb2 : b.2 = Λ 2 := by linarith [(mul_eq_zero.1 eq2).resolve_left h0]
      rw [hc1, add_zero, hb2] at eq0
      exact sub_ne_zero.2 h02.symm ((mul_eq_zero.1 eq0).resolve_left h0)
    intro k
    fin_cases k
    · exact hc0
    · exact hc1
  have hdim_D : Module.finrank ℝ
      (trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u b) = 2 := by
    change Module.finrank ℝ
      (laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (veroneseLinearLax Λ) u b) = 2
    rw [hd, finrank_span_eq_card hli, Fintype.card_fin]
  have hsurj_mf : Function.Surjective
      (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).toLinearMap := by
    rw [hmf]
    exact surjective_veroneseTwistorCLM h01 h02 h12 b
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj_mf, finrank_top] at hrn
  have hfin_cod : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ b)) = 2 := by
    rw [(NormedSpace.fromTangentSpace (veroneseTwistorMap Λ b)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun]
  have hfin_dom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) b) = 4 := by
    rw [(NormedSpace.fromTangentSpace b).toLinearEquiv.finrank_eq, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_self]
  rw [hfin_cod, hfin_dom] at hrn
  have hdim_ker : Module.finrank ℝ
      (LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).toLinearMap) =
      2 := by omega
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) b) :=
    (NormedSpace.fromTangentSpace b).symm.toLinearEquiv.finiteDimensional
  exact (Submodule.eq_of_le_of_finrank_eq hle (hdim_D.trans hdim_ker.symm)).symm

/-- Every `u : (Fin 3 → ℝ) → ℝ` solves the global 3D Lax system `veroneseLinearLax Λ` for pairwise
distinct parameters `Λ : Fin 3 → ℝ`. -/
theorem isTrivialLaxSolution_veroneseLinearLax {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2) (u : (Fin 3 → ℝ) → ℝ) :
    IsTrivialLaxSolution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u := by
  refine (isLaxSolution_iff 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
    (veroneseLinearLax Λ) u).2 ?_
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD b hb
  change VectorField.mlieBracket 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) V W b ∈
    trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u b
  rw [← ker_veroneseTwistorMap_eq_laxDistribution h01 h02 h12 u b]
  change VectorField.mlieBracket 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) V W b ∈
    (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).ker
  rw [← TauCeti.ker_mvfderiv, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hf_at := (contMDiff_veroneseTwistorMap Λ).contMDiffAt (x := b)
  have hV_at := (hV b hb).mdifferentiableAt (hU.mem_nhds hb)
  have hW_at := (hW b hb).mdifferentiableAt (hU.mem_nhds hb)
  rw [mvfderiv_mlieBracket hf_at (by simp) hV_at hW_at]
  have hzero_field (X : ∀ z : (Fin 3 → ℝ) × ℝ, TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) z)
      (hXD : ∀ z ∈ U, X z ∈
        trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u z) :
      mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
        (fun z ↦ mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (veroneseTwistorMap Λ) z (X z)) b = 0 := by
    let F_X : (Fin 3 → ℝ) × ℝ → Fin 2 → ℝ :=
      fun z ↦ mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (veroneseTwistorMap Λ) z (X z)
    have hX0 : F_X =ᶠ[𝓝 b] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hb] with z hz
      change X z ∈ (mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (veroneseTwistorMap Λ) z).ker
      rw [TauCeti.ker_mvfderiv]
      change X z ∈ LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) z).toLinearMap
      rw [ker_veroneseTwistorMap_eq_laxDistribution h01 h02 h12 u z]
      exact hXD z hz
    have hmf0 : mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) F_X b = 0 := by
      rw [((hasFDerivAt_const (0 : Fin 2 → ℝ) b).hasMFDerivAt.congr_of_eventuallyEq hX0).mfderiv]
      exact ContinuousLinearMap.comp_zero _
    ext v i
    change (NormedSpace.fromTangentSpace (F_X b))
      (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) F_X b v) i = 0
    rw [hmf0]
    simp
  rw [hzero_field W hWD, hzero_field V hVD]
  simp

/-- Global 3D realization of `IsTwistorQuotient` on `M = Fin 3 → ℝ`, `B = (Fin 3 → ℝ) × ℝ`, and
`Tw = Fin 2 → ℝ`. -/
theorem isTwistorQuotient_veroneseLinearLax {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2) (u : (Fin 3 → ℝ) → ℝ) :
    IsTwistorQuotient 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      Prod.fst (veroneseTwistorMap Λ)
      (trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ) u) where
  isSubmersion_base := by
    have hf : ContMDiff 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (@Prod.fst (Fin 3 → ℝ) ℝ) :=
      contMDiff_iff_contDiff.2 contDiff_fst
    refine (hf.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun b w ↦ ?_).isSubmersion
    refine ⟨(show (Fin 3 → ℝ) × ℝ from (w, 0)), ?_⟩
    change mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ) b _ = w
    rw [((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv]
    rfl
  surjective_base x := ⟨(x, 0), rfl⟩
  fiber_rank_one := by
    rw [Module.finrank_prod, Module.finrank_self]
  isSubmersion_twistor := by
    refine ((contMDiff_veroneseTwistorMap Λ).isSubmersionOfComplement_of_surjective_mfderiv
      (by simp) fun b ↦ ?_).isSubmersion
    rw [(hasFDerivAt_veroneseTwistorMap Λ b).hasMFDerivAt.mfderiv]
    exact surjective_veroneseTwistorCLM h01 h02 h12 b
  surjective_twistor p := by
    refine ⟨(p 0 • lagrangeDualVec Λ, p 1), ?_⟩
    ext i
    fin_cases i
    · have hlag := lagrangeDualVec_pairing h01 h02 h12 (p 1)
      simp only [veroneseTwistorMap_def, Pi.smul_apply, smul_eq_mul]
      change (p 1 - Λ 1) * (p 1 - Λ 2) * (p 0 * lagrangeDualVec Λ 0) +
          (p 1 - Λ 0) * (p 1 - Λ 2) * (p 0 * lagrangeDualVec Λ 1) +
          (p 1 - Λ 0) * (p 1 - Λ 1) * (p 0 * lagrangeDualVec Λ 2) = p 0
      linear_combination p 0 * hlag
    · rfl
  ker_twistor_eq := ker_veroneseTwistorMap_eq_laxDistribution h01 h02 h12 u
  fibers_disjoint b := by
    rw [← ker_veroneseTwistorMap_eq_laxDistribution h01 h02 h12 u b, Disjoint]
    intro S hS₁ hS₂ v hv
    rw [Submodule.mem_bot]
    have hvM : mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ) b v = 0 := hS₁ hv
    have hvT : mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b v = 0 :=
      hS₂ hv
    rw [((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv]
      at hvM
    rw [(hasFDerivAt_veroneseTwistorMap Λ b).hasMFDerivAt.mfderiv] at hvT
    let v' : (Fin 3 → ℝ) × ℝ := v
    have hv1 : v'.1 = 0 := hvM
    have hv2 : v'.2 = 0 := congrArg (fun f : Fin 2 → ℝ ↦ f 1) hvT
    exact Prod.ext hv1 hv2

/-- Global 3D realization of `IsTransversalSubmanifoldFamily` for any spectral slice triple
`Θ : Fin 3 → ℝ` in `Tw = Fin 2 → ℝ`. -/
theorem isTransversalSubmanifoldFamily_veroneseSlice (Λ Θ : Fin 3 → ℝ) :
    IsTransversalSubmanifoldFamily 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      Prod.fst (veroneseTwistorMap Λ) (veroneseTransversalSlice Θ) := by
  have hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : Fin 2 → ℝ ↦ p 1) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hreg (l : Fin 3) :
      TauCeti.IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) (fun p : Fin 2 → ℝ ↦ p 1) (Θ l) := by
    rw [TauCeti.isRegularValue_iff]
    intro p _
    rw [TauCeti.isRegularPoint_iff]
    intro r
    refine ⟨(show Fin 2 → ℝ from ![0, r]), ?_⟩
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) p _ = r
    rw [((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
      (x := p)).hasMFDerivAt.mfderiv]
    rfl
  refine
    { one_le_dim := by simp
      isCorankOneSubmanifold := fun l ↦ ?_
      unique_intersection := ?_
      transverse_at_intersection := ?_ }
  · simpa only [veroneseTransversalSlice_def, Module.finrank_self] using
      Manifold.isEmbeddedSubmanifold_preimage_regularValue (I := 𝓘(ℝ, Fin 2 → ℝ))
        (J := 𝓘(ℝ, ℝ)) (r := ∞) (by simp) hf (ModelWithCorners.isInteriorPoint_iff.2 (by simp))
        (hreg l) (by simp)
  · intro γ hγ l
    rw [mem_twistorCurveFamily] at hγ
    obtain ⟨x, rfl⟩ := hγ
    refine ⟨veroneseTwistorMap Λ (x, Θ l),
      ⟨(mem_twistorCurve Prod.fst (veroneseTwistorMap Λ) x _).2 ⟨(x, Θ l), rfl, rfl⟩, rfl⟩, ?_⟩
    rintro p ⟨hpγ, hpT⟩
    obtain ⟨⟨x', μ⟩, rfl, rfl⟩ :=
      (mem_twistorCurve Prod.fst (veroneseTwistorMap Λ) x p).1 hpγ
    have hμ : μ = Θ l := hpT
    rw [hμ]
  · intro b l hb
    rw [veroneseTransversalSlice_def,
      Manifold.submanifoldTangentSubspace_preimage_regularValue (I := 𝓘(ℝ, Fin 2 → ℝ))
        (J := 𝓘(ℝ, ℝ)) (r := ∞) (by simp) hf (ModelWithCorners.isInteriorPoint_iff.2 (by simp))
        (hreg l) hb,
      eq_top_iff]
    intro w _
    let p := veroneseTwistorMap Λ b
    let w' : Fin 2 → ℝ := w
    let vB : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) b := ((0 : Fin 3 → ℝ), w' 1)
    have hvB_ker : vB ∈ LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) Prod.fst b).toLinearMap := by
      change mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ) b vB = 0
      rw [((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv]
      rfl
    let u₁ : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) p :=
      mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b vB
    have hu₁_mem : u₁ ∈ (LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) Prod.fst b).toLinearMap).map
        (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b).toLinearMap :=
      ⟨vB, hvB_ker, rfl⟩
    have hu₁_snd : (show Fin 2 → ℝ from u₁) 1 = w' 1 := by
      change (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (veroneseTwistorMap Λ) b vB :
        Fin 2 → ℝ) 1 = w' 1
      rw [(hasFDerivAt_veroneseTwistorMap Λ b).hasMFDerivAt.mfderiv]
      rfl
    have hw_sub : w - u₁ ∈ LinearMap.ker
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) (fun q : Fin 2 → ℝ ↦ q 1) p).toLinearMap := by
      change mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) p (w - u₁) = 0
      rw [((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
        (x := p)).hasMFDerivAt.mfderiv]
      exact sub_eq_zero.2 hu₁_snd.symm
    rw [(add_sub_cancel u₁ w).symm]
    exact Submodule.add_mem_sup hu₁_mem hw_sub

/-- Explicit non-identity smooth coordinate diffeomorphism on `Fin 3 → ℝ` induced by transitioning
between the spectral slice systems `Λ₁ = ![1, 2, 3]` and `Λ₂ = ![4, 5, 6]` in `Tw = Fin 2 → ℝ`. -/
noncomputable def veroneseInducedCLE : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦
        ![x 0 + (3 / 2 : ℝ) * x 1 + 3 * x 2,
          -6 * x 0 - 8 * x 1 - 12 * x 2,
          6 * x 0 + (15 / 2 : ℝ) * x 1 + 10 * x 2]
      invFun := fun y ↦
        ![10 * y 0 + (15 / 2 : ℝ) * y 1 + 6 * y 2,
          -12 * y 0 - 8 * y 1 - 6 * y 2,
          3 * y 0 + (3 / 2 : ℝ) * y 1 + y 2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun x₁ x₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- `veroneseInducedCLE` as a smooth manifold diffeomorphism of `Fin 3 → ℝ`. -/
noncomputable def veroneseInducedDiffeomorph :
    (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ) :=
  veroneseInducedCLE.toDiffeomorph

/-- `veroneseInducedDiffeomorph` is genuinely non-trivial (distinct from `Diffeomorph.refl`). -/
theorem veroneseInducedDiffeomorph_ne_refl :
    veroneseInducedDiffeomorph ≠ Diffeomorph.refl 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ := by
  intro h
  have hval := congrArg
    (fun f : (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ) ↦ f ![1, 0, 0] 1) h
  simp [veroneseInducedDiffeomorph, veroneseInducedCLE] at hval

private theorem injective_veroneseTwistorCurve {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2) :
    Function.Injective (twistorCurve Prod.fst (veroneseTwistorMap Λ)) := by
  intro x y hxy
  have hpt (μ : ℝ) : veroneseTwistorMap Λ (x, μ) 0 = veroneseTwistorMap Λ (y, μ) 0 := by
    have hmem : veroneseTwistorMap Λ (x, μ) ∈ twistorCurve Prod.fst (veroneseTwistorMap Λ) y := by
      rw [← hxy]
      exact (mem_twistorCurve Prod.fst (veroneseTwistorMap Λ) x _).2 ⟨(x, μ), rfl, rfl⟩
    obtain ⟨⟨y', μ'⟩, rfl, htw⟩ :=
      (mem_twistorCurve Prod.fst (veroneseTwistorMap Λ) y _).1 hmem
    have hμ' : μ' = μ := congrArg (fun p : Fin 2 → ℝ ↦ p 1) htw
    subst hμ'
    exact (congrArg (fun p : Fin 2 → ℝ ↦ p 0) htw).symm
  have h01' : Λ 0 - Λ 1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : Λ 0 - Λ 2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : Λ 1 - Λ 2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : Λ 1 - Λ 0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : Λ 2 - Λ 0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : Λ 2 - Λ 1 ≠ 0 := sub_ne_zero.2 h12.symm
  ext i
  fin_cases i
  · have h0 := hpt (Λ 0)
    have h0' : (Λ 0 - Λ 1) * (Λ 0 - Λ 2) * x 0 = (Λ 0 - Λ 1) * (Λ 0 - Λ 2) * y 0 := by
      simpa [veroneseTwistorMap_def] using h0
    exact mul_left_cancel₀ (mul_ne_zero h01' h02') h0'
  · have h1 := hpt (Λ 1)
    have h1' : (Λ 1 - Λ 0) * (Λ 1 - Λ 2) * x 1 = (Λ 1 - Λ 0) * (Λ 1 - Λ 2) * y 1 := by
      simpa [veroneseTwistorMap_def] using h1
    exact mul_left_cancel₀ (mul_ne_zero h10' h12') h1'
  · have h2 := hpt (Λ 2)
    have h2' : (Λ 2 - Λ 0) * (Λ 2 - Λ 1) * x 2 = (Λ 2 - Λ 0) * (Λ 2 - Λ 1) * y 2 := by
      simpa [veroneseTwistorMap_def] using h2
    exact mul_left_cancel₀ (mul_ne_zero h20' h21') h2'

/-- Global 3D joint non-vacuity of `IsTwistorQuotient`, `IsTransversalSubmanifoldFamily`, and
`IsInducedCoordinates` for both forward (`![1, 2, 3] → ![4, 5, 6]`) and inverse
(`![4, 5, 6] → ![1, 2, 3]`) spectral transversal systems on `M = Fin 3 → ℝ`,
`B = (Fin 3 → ℝ) × ℝ`, and `Tw = Fin 2 → ℝ`. -/
theorem global_threeDim_inducedCoordinates_and_pullback_nonvacuous
    (u u' : (Fin 3 → ℝ) → ℝ) :
    IsInducedCoordinates 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        𝓘(ℝ, Fin 3 → ℝ) Prod.fst (veroneseTwistorMap ![1, 2, 3])
        (trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax ![1, 2, 3]) u)
        (veroneseTransversalSlice ![4, 5, 6])
        (fun l p (_ : Fin 1) ↦ (![(1 / 2 : ℝ), -1, 1 / 2] : Fin 3 → ℝ) l * p 0)
        (fun i ↦ (i, (0 : Fin 1))) id veroneseInducedDiffeomorph ∧
      IsInducedCoordinates 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        𝓘(ℝ, Fin 3 → ℝ) Prod.fst (veroneseTwistorMap ![4, 5, 6])
        (trivialLaxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax ![4, 5, 6]) u')
        (veroneseTransversalSlice ![1, 2, 3])
        (fun l p (_ : Fin 1) ↦ (![(1 / 2 : ℝ), -1, 1 / 2] : Fin 3 → ℝ) l * p 0)
        (fun i ↦ (i, (0 : Fin 1))) id veroneseInducedDiffeomorph.symm ∧
      IsTrivialLaxSolution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax ![4, 5, 6])
        (pulledBackSection veroneseInducedDiffeomorph u) ∧
      IsTrivialLaxSolution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax ![1, 2, 3])
        (pulledBackSection veroneseInducedDiffeomorph.symm u') ∧
      pulledBackSection veroneseInducedDiffeomorph.symm
        (pulledBackSection veroneseInducedDiffeomorph u) = u ∧
      pulledBackSection veroneseInducedDiffeomorph
        (pulledBackSection veroneseInducedDiffeomorph.symm u') = u' := by
  have h12 : (![1, 2, 3] : Fin 3 → ℝ) 0 ≠ (![1, 2, 3] : Fin 3 → ℝ) 1 := by norm_num
  have h13 : (![1, 2, 3] : Fin 3 → ℝ) 0 ≠ (![1, 2, 3] : Fin 3 → ℝ) 2 := by norm_num
  have h23 : (![1, 2, 3] : Fin 3 → ℝ) 1 ≠ (![1, 2, 3] : Fin 3 → ℝ) 2 := by norm_num
  have h45 : (![4, 5, 6] : Fin 3 → ℝ) 0 ≠ (![4, 5, 6] : Fin 3 → ℝ) 1 := by norm_num
  have h46 : (![4, 5, 6] : Fin 3 → ℝ) 0 ≠ (![4, 5, 6] : Fin 3 → ℝ) 2 := by norm_num
  have h56 : (![4, 5, 6] : Fin 3 → ℝ) 1 ≠ (![4, 5, 6] : Fin 3 → ℝ) 2 := by norm_num
  let hT₁ := isTransversalSubmanifoldFamily_veroneseSlice ![1, 2, 3] ![4, 5, 6]
  let hT₂ := isTransversalSubmanifoldFamily_veroneseSlice ![4, 5, 6] ![1, 2, 3]
  refine ⟨?_, ?_,
    isTrivialLaxSolution_veroneseLinearLax h45 h46 h56 _,
    isTrivialLaxSolution_veroneseLinearLax h12 h13 h23 _,
    pulledBackSection_symm_cancel veroneseInducedDiffeomorph u,
    pulledBackSection_symm_cancel veroneseInducedDiffeomorph.symm u'⟩
  · refine
      { twistorQuotient := isTwistorQuotient_veroneseLinearLax h12 h13 h23 u
        transversal := hT₁
        curve_injective := injective_veroneseTwistorCurve h12 h13 h23
        sel_injective := fun i j hij ↦ congrArg Prod.fst hij
        target_coord_injective := Function.injective_id
        contMDiff_target_coord := contMDiff_id
        coord_eq := fun x ↦ ?_ }
    ext i
    have hp : veroneseTwistorMap ![1, 2, 3] (x, (![4, 5, 6] : Fin 3 → ℝ) i) =
        pointIntersection hT₁ x i :=
      pointIntersection_eq_of_mem hT₁
        ((mem_twistorCurve Prod.fst (veroneseTwistorMap ![1, 2, 3]) x _).2 ⟨_, rfl, rfl⟩) rfl
    rw [inducedCoordMap_apply, ← hp]
    fin_cases i <;>
      simp [veroneseInducedDiffeomorph, veroneseInducedCLE, veroneseTwistorMap_def] <;> ring
  · refine
      { twistorQuotient := isTwistorQuotient_veroneseLinearLax h45 h46 h56 u'
        transversal := hT₂
        curve_injective := injective_veroneseTwistorCurve h45 h46 h56
        sel_injective := fun i j hij ↦ congrArg Prod.fst hij
        target_coord_injective := Function.injective_id
        contMDiff_target_coord := contMDiff_id
        coord_eq := fun y ↦ ?_ }
    ext i
    have hp : veroneseTwistorMap ![4, 5, 6] (y, (![1, 2, 3] : Fin 3 → ℝ) i) =
        pointIntersection hT₂ y i :=
      pointIntersection_eq_of_mem hT₂
        ((mem_twistorCurve Prod.fst (veroneseTwistorMap ![4, 5, 6]) y _).2 ⟨_, rfl, rfl⟩) rfl
    rw [inducedCoordMap_apply, ← hp]
    fin_cases i <;>
      simp [veroneseInducedDiffeomorph, veroneseInducedCLE, veroneseTwistorMap_def] <;> ring

/-- Global 3D realization of the Bäcklund relation `D_u = D̃_{u'}` on
`B = (Fin 3 → ℝ) × ℝ` over `M = Fin 3 → ℝ` for any pair of functions `u, u' : (Fin 3 → ℝ) → ℝ`
(in particular for distinct `u ≠ u'`). -/
theorem isBacklundTransform_veroneseLinearLax {Λ : Fin 3 → ℝ}
    (h01 : Λ 0 ≠ Λ 1) (h02 : Λ 0 ≠ Λ 2) (h12 : Λ 1 ≠ Λ 2) (u u' : (Fin 3 → ℝ) → ℝ) :
    IsBacklundTransform 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (veroneseLinearLax Λ)
      (veroneseLinearLax Λ) u u' := by
  rw [isBacklundTransform_def]
  refine
    { sol_left := (isLaxSolutionOn_univ _ _ _ _).2
        (isTrivialLaxSolution_veroneseLinearLax h01 h02 h12 u)
      sol_right := (isLaxSolutionOn_univ _ _ _ _).2
        (isTrivialLaxSolution_veroneseLinearLax h01 h02 h12 u')
      dist_eq := fun b _ ↦ ?_ }
  rw [← ker_veroneseTwistorMap_eq_laxDistribution h01 h02 h12 u b,
    ← ker_veroneseTwistorMap_eq_laxDistribution h01 h02 h12 u' b]

end GlobalThreeDimRealization

end Papers.arxiv_2212_11013
