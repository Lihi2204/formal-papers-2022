module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bartl and Miklós Pintér,
   "The κ-core and the κ-balancedness of TU games", arXiv:2211.05843 (v1),
   https://arxiv.org/abs/2211.05843. Original paper copyright (c) 2022 David Bartl and
   Miklós Pintér, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05843.BalancednessLemma

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2211_05843.KappaExamples
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Generalized Bondareva–Shapley Theorem and Finite-Player Reductions

This module formalizes Section 5 ("The main result") and the finite-player core equivalence note
from Section 4 of David Bartl and Miklós Pintér, *"The $\kappa$-core and the
$\kappa$-balancedness of TU games"* (`arXiv:2211.05843v1`).

For any transferable utility game $v \in \mathcal{G}^{\mathcal{A}'}$ on an arbitrary player set $N$
and any cardinal $\kappa$, we identify dual LP feasibility over
$Y^* = \mathrm{ba}^\kappa(\mathcal{A})$ and $P = \mathbb{R}_*^{(\mathcal{A}')}$ with
$\kappa\text{-}\mathrm{core}(v)$, deduce from strong supervalue duality that
$\kappa\text{-}\mathrm{core}(v) \neq \emptyset$ iff $v$ is $\kappa$-balanced, and establish the
finite-player reductions (automatic $\kappa$-additivity, weak closedness of $K_v$ and $K_v^+$,
equivalence of all balancedness and core notions via field-hull atoms, and the classical
Bondareva–Shapley theorem with and without restricted cooperation), along with finite and
countably-infinite non-vacuity benchmarks.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `TUGame.mem_dualFeasibleSet_starWeightCone_iff`,
  `TUGame.isDualConsistent_starWeightCone_iff_nonempty_kappaCore`,
  `TUGame.isDualConsistent_and_isFiniteDualValue_iff_nonempty_kappaCore`,
  `TUGame.dualValue_starWeightCone_of_nonempty`, `TUGame.dualValue_starWeightCone_of_eq_empty`:
  dual LP feasibility and value characterization via `v.kappaCore κ`.
- `TUGame.nonempty_kappaCore_iff_isKappaBalanced`,
  `TUGame.nonempty_caCore_iff_isKappaBalanced_aleph0`: generalized Bondareva–Shapley theorem and
  its $\sigma$-additive specialization at $\kappa = \aleph_0$.
- `IsAdditiveSetFun.isKappaContinuous_of_finite`, `IsAdditiveSetFun.isKappaAdditive_of_finite`,
  `kappaAdditiveSubmodule_eq_top_of_finite`, `countablyAdditiveSubmodule_eq_top_of_finite`,
  `kappaDualSubmodule_eq_top_of_finite`, `TUGame.kappaCore_eq_baCore_of_finite`,
  `TUGame.caCore_eq_baCore_of_finite`: finite-player collapse of $\kappa$-additive charges.
- `TUGame.isClosed_gameCone_of_finite`, `TUGame.isClosed_posGameCone_of_finite`,
  `TUGame.isKappaBalanced_iff_isSchmeidlerKappaBalanced_of_finite`,
  `TUGame.isKappaBalanced_iff_isSchmeidlerBalanced_of_finite`,
  `TUGame.isKappaBalanced_iff_isOrdinarilyBalanced_of_finite`: closedness of $K_v$ and $K_v^+$ and
  collapse of all balancedness notions on finite player sets.
- `allocationCharge`, `atomSet`, `chargeToAllocation`, `TUGame.allocationCharge_mem_baCore_iff`,
  `TUGame.nonempty_ordinaryCore_iff_nonempty_kappaCore`, `TUGame.ordinaryCoreEquivKappaCore`,
  `TUGame.bondareva_shapley`: correspondence between allocations and charges via field-hull atoms,
  and the classical Bondareva–Shapley theorem.
- `restrictedThreePlayerGame`, `restrictedThreePlayerGame_benchmark`, `infiniteDiracGame`,
  `infiniteDiracGame_nonempty_kappaCore_and_isKappaBalanced`: intended-domain benchmarks.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`):
  - Line 404: `kappaAdditiveSubmodule_eq_top_of_finite`, `TUGame.kappaCore_eq_baCore_of_finite`,
    `TUGame.caCore_eq_baCore_of_finite`, `allocationCharge`, `chargeToAllocation`,
    `TUGame.nonempty_ordinaryCore_iff_nonempty_kappaCore`, `TUGame.ordinaryCoreEquivKappaCore`.
  - Lines 656–668 (Theorem 17, ):
    `TUGame.mem_dualFeasibleSet_starWeightCone_iff`,
    `TUGame.isDualConsistent_starWeightCone_iff_nonempty_kappaCore`,
    `TUGame.isDualConsistent_and_isFiniteDualValue_iff_nonempty_kappaCore`,
    `TUGame.dualValue_starWeightCone_of_nonempty`, `TUGame.dualValue_starWeightCone_of_eq_empty`,
    `TUGame.nonempty_kappaCore_iff_isKappaBalanced`,
    `TUGame.nonempty_caCore_iff_isKappaBalanced_aleph0`.
  - Lines 673–689: `TUGame.isClosed_gameCone_of_finite`, `TUGame.isClosed_posGameCone_of_finite`,
    `TUGame.isKappaBalanced_iff_isSchmeidlerKappaBalanced_of_finite`,
    `TUGame.isKappaBalanced_iff_isSchmeidlerBalanced_of_finite`,
    `TUGame.isKappaBalanced_iff_isOrdinarilyBalanced_of_finite`.
  - Lines 691–693 (Corollary 18, ): `TUGame.bondareva_shapley`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

/-! ### 1. Dual LP feasibility, dual value, and generalized Bondareva–Shapley -/

section MainTheorem

variable {N : Type u} {𝒜' : Set (Set N)}

namespace TUGame

/-- An algebraic linear functional `y` on `SimpleSetFun (generateSetAlgebra 𝒜')` is feasible for
the dual linear program over `kappaDualSubmodule κ` and `v.starWeightCone` if and only if `y` is
induced via `BoundedCharge.toStrongDual` by an element `μ ∈ v.kappaCore κ`. -/
theorem mem_dualFeasibleSet_starWeightCone_iff (v : TUGame 𝒜') (κ : Cardinal.{v})
    (y : Module.Dual ℝ (SimpleSetFun (generateSetAlgebra 𝒜'))) :
    y ∈ dualFeasibleSet (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') v.objectiveLinearMap ↔
      ∃ μ ∈ v.kappaCore κ,
        (BoundedCharge.toStrongDual isSetAlgebra_generateSetAlgebra μ :
          Module.Dual ℝ (SimpleSetFun (generateSetAlgebra 𝒜'))) = y := by
  let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')
  rw [mem_dualFeasibleSet_iff, mem_kappaDualSubmodule_iff, coneGE_transpose_iff]
  constructor
  · rintro ⟨⟨μ, hμ_kappa, hy_eq⟩, hge⟩
    have hy_apply : ∀ f : SimpleSetFun (generateSetAlgebra 𝒜'),
        y f = BoundedCharge.toStrongDual h𝒜 μ f := fun f ↦ by rw [← hy_eq]; rfl
    have hN_ge : v.grandValue ≤ μ ⟨Set.univ, h𝒜.univ_mem⟩ := by
      have h1 := hge (Finsupp.single v.grandCoalition 1)
        (v.single_grandCoalition_mem_starWeightCone 1)
      rwa [v.objectiveLinearMap_single, one_mul, ← v.grandValue_def,
        v.coalitionalLinearMap_single_grandCoalition, hy_apply, toStrongDual_grandIndicator] at h1
    have hN_le : μ ⟨Set.univ, h𝒜.univ_mem⟩ ≤ v.grandValue := by
      have h2 := hge (Finsupp.single v.grandCoalition (-1))
        (v.single_grandCoalition_mem_starWeightCone (-1))
      rw [v.objectiveLinearMap_single, neg_one_mul, ← v.grandValue_def, coalitionalLinearMap_single,
        v.toFieldHull_grandCoalition, hy_apply, map_smul, BoundedCharge.toStrongDual_indicator,
        smul_eq_mul, neg_one_mul] at h2
      linarith
    have hS_ge : ∀ S : 𝒜', v S ≤ μ (toFieldHull S) := fun S ↦ by
      have hS := hge (Finsupp.single S 1) (v.single_mem_starWeightCone_of_nonneg S zero_le_one)
      rwa [v.objectiveLinearMap_single, one_mul, coalitionalLinearMap_single, one_smul, hy_apply,
        BoundedCharge.toStrongDual_indicator] at hS
    exact ⟨μ, (v.mem_kappaCore_iff κ μ).mpr ⟨hμ_kappa, le_antisymm hN_le hN_ge, hS_ge⟩, hy_eq⟩
  · rintro ⟨μ, hμ, rfl⟩
    rcases (v.mem_kappaCore_iff κ μ).mp hμ with ⟨hμ_kappa, hN_eq, hS_ge⟩
    refine ⟨⟨μ, hμ_kappa, rfl⟩, fun w hw ↦ ?_⟩
    change v.objectiveLinearMap w ≤ BoundedCharge.toStrongDual h𝒜 μ (coalitionalLinearMap 𝒜' w)
    rw [v.objectiveLinearMap_apply, toStrongDual_coalitionalLinearMap, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hS : S = v.grandCoalition
    · subst hS; rw [v.toFieldHull_grandCoalition, hN_eq, v.grandValue_def]
    · exact mul_le_mul_of_nonneg_left (hS_ge S) ((v.mem_starWeightCone_iff.mp hw) S hS)

private lemma apply_grandIndicator_of_mem_dualFeasibleSet (v : TUGame 𝒜') {κ : Cardinal.{v}}
    {y : Module.Dual ℝ (SimpleSetFun (generateSetAlgebra 𝒜'))}
    (hy : y ∈ dualFeasibleSet (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      v.starWeightCone (coalitionalLinearMap 𝒜') v.objectiveLinearMap) :
    y (grandIndicator 𝒜') = v.grandValue := by
  obtain ⟨μ, hμ, rfl⟩ := (v.mem_dualFeasibleSet_starWeightCone_iff κ y).mp hy
  change BoundedCharge.toStrongDual isSetAlgebra_generateSetAlgebra μ (grandIndicator 𝒜') =
    v.grandValue
  rw [toStrongDual_grandIndicator, ((v.mem_kappaCore_iff κ μ).mp hμ).2.1]

/-- The dual linear program over `kappaDualSubmodule κ` and `v.starWeightCone` is consistent if and
only if `v.kappaCore κ` is nonempty. -/
theorem isDualConsistent_starWeightCone_iff_nonempty_kappaCore
    (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    IsDualConsistent (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') v.objectiveLinearMap ↔
      (v.kappaCore κ).Nonempty := by
  rw [isDualConsistent_iff_nonempty]
  exact ⟨fun ⟨y, hy⟩ ↦ let ⟨μ, hμ, _⟩ := (v.mem_dualFeasibleSet_starWeightCone_iff κ y).mp hy
      ⟨μ, hμ⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨(BoundedCharge.toStrongDual isSetAlgebra_generateSetAlgebra μ : Module.Dual ℝ _),
      (v.mem_dualFeasibleSet_starWeightCone_iff κ _).mpr ⟨μ, hμ, rfl⟩⟩⟩

/-- The dual linear program over `kappaDualSubmodule κ` and `v.starWeightCone` is consistent with
finite value `v.grandValue` if and only if `v.kappaCore κ` is nonempty. -/
theorem isDualConsistent_and_isFiniteDualValue_iff_nonempty_kappaCore
    (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    (IsDualConsistent (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') v.objectiveLinearMap ∧
      IsFiniteDualValue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜') v.objectiveLinearMap
        v.grandValue) ↔
      (v.kappaCore κ).Nonempty := by
  refine ⟨fun ⟨hcons, _⟩ ↦ (v.isDualConsistent_starWeightCone_iff_nonempty_kappaCore κ).mp hcons,
    fun hne ↦ ?_⟩
  have hcons := (v.isDualConsistent_starWeightCone_iff_nonempty_kappaCore κ).mpr hne
  obtain ⟨y₀, hy₀⟩ := isDualConsistent_iff_nonempty.mp hcons
  refine ⟨hcons, isFiniteDualValue_iff.mpr ⟨?_, fun w hw ↦ ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (apply_grandIndicator_of_mem_dualFeasibleSet v hy).ge
  · have hle : w ≤ y₀ (grandIndicator 𝒜') := hw ⟨y₀, hy₀, rfl⟩
    rwa [apply_grandIndicator_of_mem_dualFeasibleSet v hy₀] at hle

/-- Whenever `v.kappaCore κ` is nonempty, the dual linear program has extended-real value
`(v.grandValue : EReal)`. -/
theorem dualValue_starWeightCone_of_nonempty (v : TUGame 𝒜') {κ : Cardinal.{v}}
    (h : (v.kappaCore κ).Nonempty) :
    dualValue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜') v.objectiveLinearMap =
      (v.grandValue : EReal) :=
  isDualConsistent_and_isFiniteDualValue_iff_dualValue_eq_coe.mp
    ((v.isDualConsistent_and_isFiniteDualValue_iff_nonempty_kappaCore κ).mpr h)

/-- Whenever `v.kappaCore κ` is empty, the dual linear program has extended-real value `⊤`. -/
theorem dualValue_starWeightCone_of_eq_empty (v : TUGame 𝒜') {κ : Cardinal.{v}}
    (h : v.kappaCore κ = ∅) :
    dualValue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜') v.objectiveLinearMap = ⊤ :=
  dualValue_eq_top_iff_not_isDualConsistent.mpr fun hcons ↦
    Set.not_nonempty_empty
      (h ▸ (v.isDualConsistent_starWeightCone_iff_nonempty_kappaCore κ).mp hcons)

/-- Generalized Bondareva–Shapley theorem: for any transferable utility game `v : TUGame 𝒜'` and
any cardinal `κ`, the $\kappa$-core `v.kappaCore κ` is nonempty if and only if `v` is
$\kappa$-balanced. -/
theorem nonempty_kappaCore_iff_isKappaBalanced (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    (v.kappaCore κ).Nonempty ↔ v.IsKappaBalanced κ := by
  rw [← v.isDualConsistent_and_isFiniteDualValue_iff_nonempty_kappaCore κ,
    ← isPrimalSuperconsistent_and_isFiniteSupervalue_iff,
    and_iff_right (v.isPrimalSuperconsistent_gameCone κ),
    ← v.isKappaBalanced_iff_isFiniteSupervalue κ]

/-- Countable-additivity specialization of the generalized Bondareva–Shapley theorem: the
$\sigma$-additive core `v.caCore` is nonempty if and only if `v` is $\aleph_0$-balanced. -/
theorem nonempty_caCore_iff_isKappaBalanced_aleph0 (v : TUGame 𝒜') :
    v.caCore.Nonempty ↔ v.IsKappaBalanced (ℵ₀ : Cardinal.{v}) := by
  rw [← v.kappaCore_aleph0_eq_caCore.{u, v}, v.nonempty_kappaCore_iff_isKappaBalanced]

end TUGame

end MainTheorem

/-! ### 2. Finite-player collapse of $\kappa$-additivity, cones, and balancedness -/

section FinitePlayerReductions

variable {N : Type u}

private lemma exists_finset_ub_of_directed {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] {α : Type u} (idx : α → I) (s : Finset α) :
    ∃ i₀ : I, ∀ x ∈ s, idx x ≤ i₀ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary I, by simp⟩
  | insert a t _ ih =>
    obtain ⟨i₁, hi₁⟩ := ih
    obtain ⟨i₂, hi₁₂, ha₂⟩ := directed_of (· ≤ ·) i₁ (idx a)
    exact ⟨i₂, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ha₂)
      (fun hxt ↦ (hi₁ x hxt).trans hi₁₂)⟩

/-- On a finite player set `N`, every finitely additive real-valued set function on an algebra of
sets `𝒜` is automatically `κ`-continuous for every cardinal `κ`. -/
theorem IsAdditiveSetFun.isKappaContinuous_of_finite [Finite N] {𝒜 : Set (Set N)}
    {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ} (hμ : IsAdditiveSetFun h𝒜 μ) (κ : Cardinal.{v}) :
    IsKappaContinuous κ 𝒜 μ := by
  rw [hμ.isKappaContinuous_iff_isUpperKappaContinuousAt_empty κ, isUpperKappaContinuousAt_def]
  intro I _ _ _ _ F hanti hinter
  cases nonempty_fintype N
  rw [hμ.apply_empty_eq_zero]
  have hex : ∀ x : N, ∃ i : I, x ∉ (F i : Set N) := fun x ↦ by
    have hxnot : x ∉ ⋂ i : I, (F i : Set N) := by simp [hinter]
    rwa [Set.mem_iInter, not_forall] at hxnot
  choose idx hidx using hex
  obtain ⟨i₀, hi₀⟩ := exists_finset_ub_of_directed idx Finset.univ
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_ge_atTop i₀] with i hi
  have hemp : (F i : Set N) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hxi ↦
    hidx x (hanti ((hi₀ x (Finset.mem_univ x)).trans hi) hxi)
  rw [show F i = ⟨∅, h𝒜.empty_mem⟩ from Subtype.ext hemp, hμ.apply_empty_eq_zero]

/-- On a finite player set `N`, every finitely additive real-valued set function on an algebra of
sets `𝒜` is `κ`-additive for every cardinal `κ`. -/
theorem IsAdditiveSetFun.isKappaAdditive_of_finite [Finite N] {𝒜 : Set (Set N)}
    {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ} (hμ : IsAdditiveSetFun h𝒜 μ) (κ : Cardinal.{v}) :
    IsKappaAdditive h𝒜 κ μ :=
  ⟨hμ, hμ.isKappaContinuous_of_finite κ⟩

/-- On a finite player set `N`, `kappaAdditiveSubmodule κ h𝒜` equals the entire space
`BoundedCharge 𝒜` for every cardinal `κ`. -/
theorem kappaAdditiveSubmodule_eq_top_of_finite [Finite N] (κ : Cardinal.{v}) {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) :
    kappaAdditiveSubmodule κ h𝒜 = ⊤ :=
  eq_top_iff.mpr fun μ _ ↦ (mem_kappaAdditiveSubmodule_iff κ h𝒜 μ).mpr
    ((μ.isAdditiveSetFun h𝒜).isKappaAdditive_of_finite κ)

/-- On a finite player set `N`, `countablyAdditiveSubmodule h𝒜` equals `BoundedCharge 𝒜`. -/
theorem countablyAdditiveSubmodule_eq_top_of_finite [Finite N] {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) :
    countablyAdditiveSubmodule h𝒜 = ⊤ := by
  rw [← kappaAdditiveSubmodule_aleph0_eq.{u, 0} h𝒜]
  exact kappaAdditiveSubmodule_eq_top_of_finite (ℵ₀ : Cardinal.{0}) h𝒜

/-- On a finite player set `N`, `kappaDualSubmodule κ h𝒜` equals the entire algebraic dual
`Module.Dual ℝ (SimpleSetFun 𝒜)`. -/
theorem kappaDualSubmodule_eq_top_of_finite [Finite N] (κ : Cardinal.{v}) {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) :
    kappaDualSubmodule κ h𝒜 = ⊤ := by
  have : Finite 𝒜 := Set.toFinite 𝒜
  have : Module.Finite ℝ (𝒜 →₀ ℝ) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℝ ℝ 𝒜).symm
  have : FiniteDimensional ℝ (SimpleSetFun 𝒜) :=
    Module.Finite.of_surjective (SimpleSetFun.ofFinsupp 𝒜) (SimpleSetFun.surjective_ofFinsupp 𝒜)
  rw [eq_top_iff]
  intro y _
  let φ : StrongDual ℝ (SimpleSetFun 𝒜) := LinearMap.toContinuousLinearMap y
  refine (mem_kappaDualSubmodule_iff κ h𝒜 y).mpr ⟨(BoundedCharge.toStrongDual h𝒜).symm φ, ?_, ?_⟩
  · rw [kappaAdditiveSubmodule_eq_top_of_finite κ h𝒜]; trivial
  · rw [(BoundedCharge.toStrongDual h𝒜).apply_symm_apply]
    exact LinearMap.coe_toContinuousLinearMap y

private lemma finsupp_eq_univ_sum_single {α : Type*} [Fintype α] (w : α →₀ ℝ) :
    w = ∑ a : α, w a • Finsupp.single a 1 := by
  ext b
  simp

private lemma fg_positive_finsupp [Finite N] (𝒜' : Set (Set N)) :
    (PointedCone.positive ℝ (𝒜' →₀ ℝ)).FG := by
  have : Finite 𝒜' := Set.toFinite 𝒜'
  cases nonempty_fintype 𝒜'
  classical
  let G : Finset (𝒜' →₀ ℝ) := Finset.univ.image (fun S : 𝒜' ↦ Finsupp.single S 1)
  refine ⟨G, le_antisymm (Submodule.span_le.mpr fun w hw ↦ ?_) fun w hw ↦ ?_⟩
  · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact (PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr (Finsupp.single_nonneg.mpr zero_le_one)
  · have hw_nn : 0 ≤ w := (PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mp hw
    rw [finsupp_eq_univ_sum_single w]
    refine Submodule.sum_mem _ fun S _ ↦ (PointedCone.hull ℝ (G : Set (𝒜' →₀ ℝ))).smul_mem
      (hw_nn S) (PointedCone.subset_hull
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ S))))

private lemma fg_starWeightCone [Finite N] {𝒜' : Set (Set N)} (v : TUGame 𝒜') :
    v.starWeightCone.FG := by
  have heq : v.starWeightCone =
      PointedCone.positive ℝ (𝒜' →₀ ℝ) ⊔
        PointedCone.hull ℝ {Finsupp.single v.grandCoalition (-1 : ℝ)} := by
    refine le_antisymm (fun w hw ↦ ?_) (sup_le v.positive_le_starWeightCone ?_)
    · by_cases hwN : 0 ≤ w v.grandCoalition
      · refine Submodule.mem_sup_left ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr fun S ↦ ?_)
        by_cases hS : S = v.grandCoalition
        · exact hS ▸ hwN
        · exact (v.mem_starWeightCone_iff.mp hw) S hS
      · push Not at hwN
        let wPos := w - Finsupp.single v.grandCoalition (w v.grandCoalition)
        have hwPos : wPos ∈ PointedCone.positive ℝ (𝒜' →₀ ℝ) :=
          (PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr fun S ↦ by
            by_cases hS : S = v.grandCoalition
            · subst hS; simp [wPos]
            · dsimp only [wPos]
              rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hS),
                sub_zero]
              exact (v.mem_starWeightCone_iff.mp hw) S hS
        have hwNeg : (-w v.grandCoalition) • Finsupp.single v.grandCoalition (-1 : ℝ) ∈
            PointedCone.hull ℝ {Finsupp.single v.grandCoalition (-1 : ℝ)} :=
          (PointedCone.hull ℝ _).smul_mem (by linarith) (PointedCone.subset_hull rfl)
        have hsum : wPos + (-w v.grandCoalition) • Finsupp.single v.grandCoalition (-1 : ℝ) = w :=
          by ext S; by_cases hS : S = v.grandCoalition <;> simp [wPos, hS]
        exact hsum ▸ Submodule.add_mem_sup hwPos hwNeg
    · rw [Submodule.span_singleton_le_iff_mem]
      exact v.single_grandCoalition_mem_starWeightCone (-1)
  rw [heq]
  exact (fg_positive_finsupp 𝒜').sup (Submodule.fg_span_singleton _)

private lemma isClosed_primalCone_of_fg [Finite N] {𝒜' : Set (Set N)} (κ : Cardinal.{v})
    {P : PointedCone ℝ (𝒜' →₀ ℝ)} (hP : P.FG)
    (A : (𝒜' →₀ ℝ) →ₗ[ℝ] SimpleSetFun (generateSetAlgebra 𝒜')) (c : (𝒜' →₀ ℝ) →ₗ[ℝ] ℝ) :
    IsClosed (primalCone (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      P A c) := by
  let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')
  let Y_star := kappaDualSubmodule κ h𝒜
  let V := WeakBilin (dualPairPairing Y_star) × ℝ
  let Φ : (𝒜' →₀ ℝ) →ₗ[ℝ] V := ((toWeakDualPair Y_star).toLinearMap.comp A).prod c
  let C : PointedCone ℝ V := P.map Φ
  have hC_fg : C.FG := hP.map (Φ : (𝒜' →₀ ℝ) →ₗ[Nonneg ℝ] V)
  have hC_set : (C : Set V) = primalCone Y_star P A c := by
    ext p; rw [PointedCone.coe_map, Set.mem_image, mem_primalCone_iff]; rfl
  rw [← hC_set, ← closure_subset_iff_isClosed]
  intro x hx_cl
  by_contra hxC
  obtain ⟨f, hf_nonneg, hfx_neg⟩ := hC_fg.exists_cone_dual_nonneg_and_lt_zero hxC
  let y₀ : Module.Dual ℝ (SimpleSetFun (generateSetAlgebra 𝒜')) :=
    f.comp ((LinearMap.inl ℝ (WeakBilin (dualPairPairing Y_star)) ℝ).comp
      (toWeakDualPair Y_star).toLinearMap)
  have hy₀_mem : y₀ ∈ Y_star := by
    change y₀ ∈ kappaDualSubmodule κ h𝒜
    rw [kappaDualSubmodule_eq_top_of_finite κ h𝒜]; trivial
  have hf_decomp : ∀ p : V,
      f p = y₀ ((toWeakDualPair Y_star).symm p.1) + p.2 * f (0, 1) := fun ⟨u, r⟩ ↦ by
    dsimp only
    have hpair : ((u, r) : V) = (u, 0) + r • ((0 : WeakBilin (dualPairPairing Y_star)), (1 : ℝ)) :=
      by ext <;> simp
    have hu : y₀ ((toWeakDualPair Y_star).symm u) = f (u, 0) := by
      change f (toWeakDualPair Y_star ((toWeakDualPair Y_star).symm u), 0) = f (u, 0)
      rw [toWeakDualPair_apply_symm_apply]
    rw [hpair, map_add, map_smul, smul_eq_mul, hu]
  have hf_cont : Continuous f := by
    rw [show (⇑f : V → ℝ) = fun p ↦ y₀ ((toWeakDualPair Y_star).symm p.1) + p.2 * f (0, 1) from
      funext hf_decomp]
    exact ((continuous_eval_weakDualPair Y_star ⟨y₀, hy₀_mem⟩).comp continuous_fst).add
      (continuous_snd.mul continuous_const)
  have hx_nonneg : 0 ≤ f x :=
    closure_minimal (fun y hy ↦ hf_nonneg y hy) (isClosed_le continuous_const hf_cont) hx_cl
  linarith

namespace TUGame

variable {𝒜' : Set (Set N)}

/-- On a finite player set `N`, `v.kappaCore κ` coincides with `v.baCore` for every cardinal `κ`. -/
theorem kappaCore_eq_baCore_of_finite [Finite N] (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.kappaCore κ = v.baCore := by
  rw [v.kappaCore_eq_inter_baCore,
    kappaAdditiveSubmodule_eq_top_of_finite κ isSetAlgebra_generateSetAlgebra,
    Submodule.top_coe, Set.univ_inter]

/-- On a finite player set `N`, `v.caCore` coincides with `v.baCore`. -/
theorem caCore_eq_baCore_of_finite [Finite N] (v : TUGame 𝒜') :
    v.caCore = v.baCore := by
  rw [← v.kappaCore_aleph0_eq_caCore.{u, 0}, v.kappaCore_eq_baCore_of_finite]

/-- On a finite player set `N`, the primal game cone `v.gameCone κ` is closed in the product of the
weak topology and `ℝ` for every cardinal `κ`. -/
theorem isClosed_gameCone_of_finite [Finite N] (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    IsClosed (v.gameCone κ) := by
  rw [v.gameCone_def]
  exact isClosed_primalCone_of_fg κ (fg_starWeightCone v) (coalitionalLinearMap 𝒜')
    v.objectiveLinearMap

/-- On a finite player set `N`, the non-negative primal cone `v.posGameCone κ` is closed in the
product of the weak topology and `ℝ` for every cardinal `κ`. -/
theorem isClosed_posGameCone_of_finite [Finite N] (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    IsClosed (v.posGameCone κ) := by
  rw [v.posGameCone_def]
  exact isClosed_primalCone_of_fg κ (fg_positive_finsupp 𝒜') (coalitionalLinearMap 𝒜')
    v.objectiveLinearMap

/-- On a finite player set `N`, $\kappa$-balancedness and Schmeidler balancedness coincide. -/
theorem isKappaBalanced_iff_isSchmeidlerBalanced_of_finite [Finite N] (v : TUGame 𝒜')
    (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ ↔ v.IsSchmeidlerBalanced := by
  refine ⟨fun h ↦ h.isSchmeidlerBalanced, fun h ↦ ?_⟩
  rw [v.isKappaBalanced_iff]
  intro z hz
  rw [(v.isClosed_gameCone_of_finite κ).closure_eq, v.mem_gameCone_iff] at hz
  rcases hz with ⟨w, hw, hAw, rfl⟩
  exact v.isSchmeidlerBalanced_iff_forall_starWeightCone.mp h w hw (toWeakDualPair_inj.mp hAw)

/-- On a finite player set `N`, $\kappa$-balancedness and Schmeidler $\kappa$-balancedness
coincide. -/
theorem isKappaBalanced_iff_isSchmeidlerKappaBalanced_of_finite [Finite N] (v : TUGame 𝒜')
    (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ ↔ v.IsSchmeidlerKappaBalanced κ :=
  ⟨fun h ↦ h.isSchmeidlerKappaBalanced,
    fun h ↦ (v.isKappaBalanced_iff_isSchmeidlerBalanced_of_finite κ).mpr h.isSchmeidlerBalanced⟩

/-- On a finite player set `N`, $\kappa$-balancedness and classical (ordinary) balancedness
coincide. -/
theorem isKappaBalanced_iff_isOrdinarilyBalanced_of_finite [Finite N] (v : TUGame 𝒜')
    (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ ↔ v.IsOrdinarilyBalanced := by
  rw [v.isKappaBalanced_iff_isSchmeidlerBalanced_of_finite κ,
    v.isOrdinarilyBalanced_iff_isSchmeidlerBalanced]

end TUGame

end FinitePlayerReductions

/-! ### 3. Finite-player allocations, field-hull atoms, and classical Bondareva–Shapley -/

section ClassicalBondarevaShapley

variable {N : Type u}

private lemma boundedCharge_sum_apply {ι : Type*} {𝒜 : Set (Set N)} (s : Finset ι)
    (f : ι → BoundedCharge 𝒜) (S : 𝒜) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

/-- Bounded additive charge $\sum_{i \in N} x_i \delta_i \in \mathrm{ba}(\mathcal{A})$ induced by a
payoff vector `x : N → ℝ` on a finite player set `N`. -/
noncomputable def allocationCharge [Fintype N] (𝒜 : Set (Set N)) (x : N → ℝ) :
    BoundedCharge 𝒜 :=
  ∑ i : N, x i • BoundedCharge.dirac 𝒜 i

/-- Definitional unfolding of `allocationCharge`. -/
lemma allocationCharge_def [Fintype N] (𝒜 : Set (Set N)) (x : N → ℝ) :
    allocationCharge 𝒜 x = ∑ i : N, x i • BoundedCharge.dirac 𝒜 i := by rfl

/-- Pointwise evaluation of `allocationCharge 𝒜 x` on `S : 𝒜` equals
`∑ i : N, S.1.indicator x i`. -/
@[simp, grind =]
theorem allocationCharge_apply [Fintype N] (𝒜 : Set (Set N)) (x : N → ℝ) (S : 𝒜) :
    allocationCharge 𝒜 x S = ∑ i : N, S.1.indicator x i := by
  rw [allocationCharge_def, boundedCharge_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S.1 <;> simp [hi]

/-- The minimal `𝒜`-measurable atom containing player `i : N`, defined as the intersection of all
sets in `𝒜` that contain `i`. -/
def atomSet (𝒜 : Set (Set N)) (i : N) : Set N :=
  ⋂ S ∈ {T : Set N | T ∈ 𝒜 ∧ i ∈ T}, S

/-- Definitional unfolding of `atomSet`. -/
lemma atomSet_def (𝒜 : Set (Set N)) (i : N) :
    atomSet 𝒜 i = ⋂ S ∈ {T : Set N | T ∈ 𝒜 ∧ i ∈ T}, S := by rfl

@[simp, grind =]
theorem mem_atomSet_iff {𝒜 : Set (Set N)} {i j : N} :
    j ∈ atomSet 𝒜 i ↔ ∀ S ∈ 𝒜, i ∈ S → j ∈ S := by
  simp [atomSet_def]

/-- Every player `i : N` belongs to `atomSet 𝒜 i`. -/
theorem self_mem_atomSet (𝒜 : Set (Set N)) (i : N) : i ∈ atomSet 𝒜 i :=
  mem_atomSet_iff.mpr fun _ _ hi ↦ hi

/-- On a finite player set `N`, every atom `atomSet 𝒜 i` of an algebra of sets `𝒜` lies in `𝒜`. -/
theorem atomSet_mem [Finite N] {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (i : N) :
    atomSet 𝒜 i ∈ 𝒜 := by
  let hfin := Set.toFinite {T : Set N | T ∈ 𝒜 ∧ i ∈ T}
  rw [show atomSet 𝒜 i = ⋂ S ∈ hfin.toFinset, S by ext j; simp [atomSet_def]]
  exact h𝒜.biInter_mem hfin.toFinset fun S hS ↦ ((hfin.mem_toFinset).mp hS).1

private lemma atomSet_subset_of_mem {𝒜 : Set (Set N)} {S : Set N} (hS : S ∈ 𝒜) {i : N}
    (hi : i ∈ S) : atomSet 𝒜 i ⊆ S :=
  fun _ hj ↦ mem_atomSet_iff.mp hj S hS hi

private lemma atomSet_eq_of_mem {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) {i j : N}
    (hj : j ∈ atomSet 𝒜 i) : atomSet 𝒜 j = atomSet 𝒜 i := by
  have hiff : ∀ S ∈ 𝒜, i ∈ S ↔ j ∈ S := fun S hS ↦
    ⟨fun hi ↦ mem_atomSet_iff.mp hj S hS hi, fun hjS ↦ by
      by_contra hiS; exact mem_atomSet_iff.mp hj Sᶜ (h𝒜.compl_mem hS) hiS hjS⟩
  ext k; simp only [mem_atomSet_iff]
  exact forall₂_congr fun S hS ↦ imp_congr_left (hiff S hS).symm

private lemma disjoint_atomSet_of_ne {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) {i j : N}
    (hne : atomSet 𝒜 i ≠ atomSet 𝒜 j) : Disjoint (atomSet 𝒜 i) (atomSet 𝒜 j) :=
  Set.disjoint_left.mpr fun _ hki hkj ↦
    hne ((atomSet_eq_of_mem h𝒜 hki).symm.trans (atomSet_eq_of_mem h𝒜 hkj))

/-- Canonical right-inverse from `BoundedCharge 𝒜` to `N → ℝ` on a finite player set `N` for an
arbitrary algebra of sets `𝒜`, splitting the charge of each atom `atomSet 𝒜 i` equally across its
nonempty player fiber. -/
noncomputable def chargeToAllocation [Fintype N] {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (i : N) : ℝ :=
  μ ⟨atomSet 𝒜 i, atomSet_mem h𝒜 i⟩ / ((Set.toFinite (atomSet 𝒜 i)).toFinset.card : ℝ)

/-- Definitional unfolding of `chargeToAllocation`. -/
lemma chargeToAllocation_def [Fintype N] {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (i : N) :
    chargeToAllocation h𝒜 μ i =
      μ ⟨atomSet 𝒜 i, atomSet_mem h𝒜 i⟩ /
        ((Set.toFinite (atomSet 𝒜 i)).toFinset.card : ℝ) := by rfl

/-- For every algebra of sets `𝒜` on a finite player set `N` (with or without singleton coalitions
in `𝒜`), `allocationCharge 𝒜 (chargeToAllocation h𝒜 μ)` recovers `μ` exactly. -/
@[simp]
theorem allocationCharge_chargeToAllocation [Fintype N] {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) :
    allocationCharge 𝒜 (chargeToAllocation h𝒜 μ) = μ := by
  classical
  apply DFunLike.ext; intro S
  rw [allocationCharge_apply]
  let sS : Finset N := Finset.univ.filter (· ∈ S.1)
  have hsum_filter : ∑ i : N, S.1.indicator (chargeToAllocation h𝒜 μ) i =
      ∑ i ∈ sS, chargeToAllocation h𝒜 μ i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S.1 <;> simp [hi]
  let atomOf : N → 𝒜 := fun i ↦ ⟨atomSet 𝒜 i, atomSet_mem h𝒜 i⟩
  let atomsS : Finset 𝒜 := sS.image atomOf
  rw [hsum_filter, ← Finset.sum_fiberwise_of_maps_to (fun _ hi ↦ Finset.mem_image_of_mem atomOf hi)]
  have hfiber_sum : ∀ A ∈ atomsS,
      (∑ i ∈ sS with atomOf i = A, chargeToAllocation h𝒜 μ i) = μ A := by
    intro A hA
    obtain ⟨i₀, hi₀_sS, rfl⟩ := Finset.mem_image.mp hA
    let finA : Finset N := (Set.toFinite (atomSet 𝒜 i₀)).toFinset
    have hfib_eq : {i ∈ sS | atomOf i = atomOf i₀} = finA := by
      ext i
      simp only [Finset.mem_filter, sS, Finset.mem_univ, true_and, finA, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨_, hEq⟩ ↦ ?_,
        fun hi_atom ↦ ⟨atomSet_subset_of_mem S.2 (Finset.mem_filter.mp hi₀_sS).2 hi_atom,
          Subtype.ext (atomSet_eq_of_mem h𝒜 hi_atom)⟩⟩
      have hval : atomSet 𝒜 i = atomSet 𝒜 i₀ := congrArg Subtype.val hEq
      rw [← hval]
      exact self_mem_atomSet 𝒜 i
    have hterm_eq : ∀ i ∈ finA,
        chargeToAllocation h𝒜 μ i = μ (atomOf i₀) / (finA.card : ℝ) := fun i hi ↦ by
      have hEq_set := atomSet_eq_of_mem h𝒜 ((Set.Finite.mem_toFinset _).mp hi)
      have hEq_card : (Set.toFinite (atomSet 𝒜 i)).toFinset = finA := by ext k; simp [finA, hEq_set]
      rw [chargeToAllocation_def, hEq_card]
      exact congrArg (· / (finA.card : ℝ)) (congrArg μ (Subtype.ext hEq_set))
    have hcard_pos : (0 : ℝ) < (finA.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, (Set.Finite.mem_toFinset _).mpr
        (self_mem_atomSet 𝒜 i₀)⟩)
    rw [hfib_eq, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne']
  rw [Finset.sum_congr rfl hfiber_sum]
  have hdisj : (atomsS : Set 𝒜).PairwiseDisjoint (fun A ↦ (A : Set N)) := by
    intro A₁ h₁ A₂ h₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    exact disjoint_atomSet_of_ne h𝒜 fun hEq ↦ hne (Subtype.ext hEq)
  have hunion : (⋃ A ∈ atomsS, (A : Set N)) = S.1 := by
    ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨A, hA, hxA⟩ ↦ ?_,
      fun hxS ↦ ⟨atomOf x, Finset.mem_image_of_mem atomOf
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS⟩), self_mem_atomSet 𝒜 x⟩⟩
    obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hA
    have hval : atomSet 𝒜 i = (A : Set N) := congrArg Subtype.val hEq
    rw [← hval] at hxA
    exact atomSet_subset_of_mem S.2 (Finset.mem_filter.mp hi).2 hxA
  have hadd := (μ.isAdditiveSetFun h𝒜).apply_biUnion_finset_coe atomsS (fun A ↦ A) hdisj
  have hsub_eq : (⟨⋃ A ∈ atomsS, (A : Set N), h𝒜.biUnion_mem atomsS (fun A _ ↦ A.2)⟩ : 𝒜) = S :=
    Subtype.ext hunion
  rw [hsub_eq] at hadd
  exact hadd.symm

/-- Whenever every singleton `{i}` belongs to `𝒜`, `chargeToAllocation h𝒜` is also a left-inverse
to `allocationCharge 𝒜`. -/
theorem chargeToAllocation_allocationCharge [Fintype N] {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (hsing : ∀ i : N, {i} ∈ 𝒜) (x : N → ℝ) :
    chargeToAllocation h𝒜 (allocationCharge 𝒜 x) = x := by
  ext i
  have hatom_eq : atomSet 𝒜 i = {i} := Set.Subset.antisymm
    (atomSet_subset_of_mem (hsing i) (Set.mem_singleton i))
    (Set.singleton_subset_iff.mpr (self_mem_atomSet 𝒜 i))
  have hcard : (Set.toFinite (atomSet 𝒜 i)).toFinset = {i} := by ext j; simp [hatom_eq]
  rw [chargeToAllocation_def, hcard, Finset.card_singleton, Nat.cast_one, div_one,
    allocationCharge_apply, show (⟨atomSet 𝒜 i, atomSet_mem h𝒜 i⟩ : 𝒜).1 = {i} from hatom_eq,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

namespace TUGame

variable {𝒜' : Set (Set N)}

/-- For a finite-player game `v`, `allocationCharge (generateSetAlgebra 𝒜') x` belongs to `v.baCore`
if and only if `x` belongs to `v.ordinaryCore`. -/
theorem allocationCharge_mem_baCore_iff [Fintype N] (v : TUGame 𝒜') (x : N → ℝ) :
    allocationCharge (generateSetAlgebra 𝒜') x ∈ v.baCore ↔ x ∈ v.ordinaryCore := by
  rw [v.mem_baCore_iff, v.mem_ordinaryCore_iff]
  simp only [allocationCharge_apply, Set.indicator_univ, coe_toFieldHull]

/-- For a finite-player game `v` and any cardinal `κ`,
`allocationCharge (generateSetAlgebra 𝒜') x` belongs to `v.kappaCore κ` if and only if `x` belongs
to `v.ordinaryCore`. -/
theorem allocationCharge_mem_kappaCore_iff [Fintype N] (v : TUGame 𝒜') (κ : Cardinal.{v})
    (x : N → ℝ) :
    allocationCharge (generateSetAlgebra 𝒜') x ∈ v.kappaCore κ ↔ x ∈ v.ordinaryCore := by
  rw [v.kappaCore_eq_baCore_of_finite κ, v.allocationCharge_mem_baCore_iff]

/-- On a finite player set `N` (with or without restricted cooperation), `v.ordinaryCore` is
nonempty if and only if `v.baCore` is nonempty. -/
theorem nonempty_ordinaryCore_iff_nonempty_baCore [Fintype N] (v : TUGame 𝒜') :
    v.ordinaryCore.Nonempty ↔ v.baCore.Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨allocationCharge (generateSetAlgebra 𝒜') x,
      (v.allocationCharge_mem_baCore_iff x).mpr hx⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨chargeToAllocation isSetAlgebra_generateSetAlgebra μ, by
      rwa [← v.allocationCharge_mem_baCore_iff, allocationCharge_chargeToAllocation]⟩⟩

/-- On a finite player set `N` (with or without restricted cooperation), `v.ordinaryCore` is
nonempty if and only if `v.kappaCore κ` is nonempty. -/
theorem nonempty_ordinaryCore_iff_nonempty_kappaCore [Fintype N] (v : TUGame 𝒜')
    (κ : Cardinal.{v}) :
    v.ordinaryCore.Nonempty ↔ (v.kappaCore κ).Nonempty := by
  rw [v.kappaCore_eq_baCore_of_finite κ, v.nonempty_ordinaryCore_iff_nonempty_baCore]

/-- On a finite player set `N` (with or without restricted cooperation), `v.ordinaryCore` is
nonempty if and only if `v.caCore` is nonempty. -/
theorem nonempty_ordinaryCore_iff_nonempty_caCore [Fintype N] (v : TUGame 𝒜') :
    v.ordinaryCore.Nonempty ↔ v.caCore.Nonempty := by
  rw [v.caCore_eq_baCore_of_finite, v.nonempty_ordinaryCore_iff_nonempty_baCore]

/-- Explicit bijection between `v.ordinaryCore` and `v.kappaCore κ` on a finite player set `N`
whenever every singleton `{i}` lies in the field hull `generateSetAlgebra 𝒜'`. -/
noncomputable def ordinaryCoreEquivKappaCore [Fintype N] (v : TUGame 𝒜') (κ : Cardinal.{v})
    (hsing : ∀ i : N, {i} ∈ generateSetAlgebra 𝒜') :
    v.ordinaryCore ≃ v.kappaCore κ where
  toFun x := ⟨allocationCharge (generateSetAlgebra 𝒜') x.1,
    (v.allocationCharge_mem_kappaCore_iff κ x.1).mpr x.2⟩
  invFun μ := ⟨chargeToAllocation isSetAlgebra_generateSetAlgebra μ.1, by
    have hmem : allocationCharge (generateSetAlgebra 𝒜')
        (chargeToAllocation isSetAlgebra_generateSetAlgebra μ.1) ∈ v.kappaCore κ := by
      rw [allocationCharge_chargeToAllocation]
      exact μ.2
    exact (v.allocationCharge_mem_kappaCore_iff κ _).mp hmem⟩
  left_inv x := Subtype.ext
    (chargeToAllocation_allocationCharge isSetAlgebra_generateSetAlgebra hsing x.1)
  right_inv _ := Subtype.ext (allocationCharge_chargeToAllocation isSetAlgebra_generateSetAlgebra _)

@[simp]
theorem ordinaryCoreEquivKappaCore_apply [Fintype N] (v : TUGame 𝒜') (κ : Cardinal.{v})
    (hsing : ∀ i : N, {i} ∈ generateSetAlgebra 𝒜') (x : v.ordinaryCore) :
    ((v.ordinaryCoreEquivKappaCore κ hsing x) : BoundedCharge (generateSetAlgebra 𝒜')) =
      allocationCharge (generateSetAlgebra 𝒜') x.1 := by rfl

@[simp]
theorem ordinaryCoreEquivKappaCore_symm_apply [Fintype N] (v : TUGame 𝒜') (κ : Cardinal.{v})
    (hsing : ∀ i : N, {i} ∈ generateSetAlgebra 𝒜') (μ : v.kappaCore κ) :
    ((v.ordinaryCoreEquivKappaCore κ hsing).symm μ : N → ℝ) =
      chargeToAllocation isSetAlgebra_generateSetAlgebra μ.1 := by rfl

/-- Classical Bondareva–Shapley theorem: on a finite player set `N`, the ordinary core of a
transferable utility game (with or without restricted cooperation) is nonempty if and only if the
game is ordinarily balanced. -/
theorem bondareva_shapley [Fintype N] (v : TUGame 𝒜') :
    v.ordinaryCore.Nonempty ↔ v.IsOrdinarilyBalanced := by
  rw [v.nonempty_ordinaryCore_iff_nonempty_kappaCore (ℵ₀ : Cardinal.{0}),
    v.nonempty_kappaCore_iff_isKappaBalanced,
    v.isKappaBalanced_iff_isOrdinarilyBalanced_of_finite]

end TUGame

end ClassicalBondarevaShapley

/-! ### 4. Intended-domain finite and infinite non-vacuity benchmarks -/

section Benchmarks

/-- Restricted coalition family `{∅, {0, 1}, {1, 2}, Set.univ}` on `Fin 3`, omitting all singletons
and `{0, 2}`. -/
def restrictedThreePlayerCoalitions : Set (Set (Fin 3)) :=
  {∅, {0, 1}, {1, 2}, Set.univ}

/-- Non-additive 3-player veto game on `restrictedThreePlayerCoalitions`: player `1` generates worth
`1` whenever paired with at least one of players `0` or `2` (`v({0, 1}) = v({1, 2}) = v(N) = 1`,
`v(∅) = 0`, so `v({0, 1}) + v({1, 2}) = 2 > 1 = v(N)`). -/
private lemma empty_mem_restrictedThreePlayerCoalitions :
    ∅ ∈ restrictedThreePlayerCoalitions := by simp [restrictedThreePlayerCoalitions]

private lemma univ_mem_restrictedThreePlayerCoalitions :
    Set.univ ∈ restrictedThreePlayerCoalitions := by simp [restrictedThreePlayerCoalitions]

/-- Non-additive 3-player veto game on `restrictedThreePlayerCoalitions`: player `1` generates worth
`1` whenever paired with at least one of players `0` or `2` (`v({0, 1}) = v({1, 2}) = v(N) = 1`,
`v(∅) = 0`, so `v({0, 1}) + v({1, 2}) = 2 > 1 = v(N)`). -/
noncomputable def restrictedThreePlayerGame : TUGame restrictedThreePlayerCoalitions :=
  TUGame.mk
    (fun S ↦ @ite ℝ ((1 : Fin 3) ∈ S.1 ∧ ((0 : Fin 3) ∈ S.1 ∨ (2 : Fin 3) ∈ S.1))
      (Classical.propDecidable _) 1 0)
    empty_mem_restrictedThreePlayerCoalitions
    univ_mem_restrictedThreePlayerCoalitions
    (by simp)

private lemma restrictedThreePlayerGame_apply (S : restrictedThreePlayerCoalitions) :
    restrictedThreePlayerGame S =
      @ite ℝ ((1 : Fin 3) ∈ S.1 ∧ ((0 : Fin 3) ∈ S.1 ∨ (2 : Fin 3) ∈ S.1))
        (Classical.propDecidable _) 1 0 := by
  rw [restrictedThreePlayerGame, TUGame.coe_mk]

/-- `restrictedThreePlayerGame` is a genuine game with restricted cooperation whose generated field
hull contains all singletons of `Fin 3`, and whose ordinary core and ordinary balancedness both hold
non-vacuously. -/
theorem restrictedThreePlayerGame_benchmark :
    restrictedThreePlayerGame.WithRestrictedCooperation ∧
      (∀ i : Fin 3, {i} ∈ generateSetAlgebra restrictedThreePlayerCoalitions) ∧
      restrictedThreePlayerGame.ordinaryCore.Nonempty ∧
      restrictedThreePlayerGame.IsOrdinarilyBalanced := by
  have hrc : restrictedThreePlayerGame.WithRestrictedCooperation := by
    rw [TUGame.withRestrictedCooperation_iff]
    intro halg
    have hc := halg.compl_mem (by simp [restrictedThreePlayerCoalitions] :
      ({0, 1} : Set (Fin 3)) ∈ restrictedThreePlayerCoalitions)
    rcases hc with h0 | h01 | h12 | huniv
    · exact Set.notMem_empty (2 : Fin 3) (h0 ▸ (by decide : (2 : Fin 3) ∈ ({0, 1} : Set _)ᶜ))
    · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3))ᶜ := by decide
      rw [h01] at h2; simp at h2
    · have h1 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by decide
      rw [← h12] at h1; simp at h1
    · have h0' : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ _
      rw [← huniv] at h0'; simp at h0'
  have hsing : ∀ i : Fin 3, {i} ∈ generateSetAlgebra restrictedThreePlayerCoalitions := by
    have h01 : ({0, 1} : Set (Fin 3)) ∈ generateSetAlgebra restrictedThreePlayerCoalitions :=
      self_subset_generateSetAlgebra (by simp [restrictedThreePlayerCoalitions])
    have h12 : ({1, 2} : Set (Fin 3)) ∈ generateSetAlgebra restrictedThreePlayerCoalitions :=
      self_subset_generateSetAlgebra (by simp [restrictedThreePlayerCoalitions])
    intro i; fin_cases i
    · change ({0} : Set (Fin 3)) ∈ generateSetAlgebra restrictedThreePlayerCoalitions
      rw [show ({0} : Set (Fin 3)) = {0, 1} \ {1, 2} by ext x; fin_cases x <;> decide]
      exact isSetAlgebra_generateSetAlgebra.sdiff_mem h01 h12
    · change ({1} : Set (Fin 3)) ∈ generateSetAlgebra restrictedThreePlayerCoalitions
      rw [show ({1} : Set (Fin 3)) = {0, 1} ∩ {1, 2} by ext x; fin_cases x <;> decide]
      exact isSetAlgebra_generateSetAlgebra.inter_mem h01 h12
    · change ({2} : Set (Fin 3)) ∈ generateSetAlgebra restrictedThreePlayerCoalitions
      rw [show ({2} : Set (Fin 3)) = {1, 2} \ {0, 1} by ext x; fin_cases x <;> decide]
      exact isSetAlgebra_generateSetAlgebra.sdiff_mem h12 h01
  have hcore : restrictedThreePlayerGame.ordinaryCore.Nonempty := by
    let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
    refine ⟨x, TUGame.mem_ordinaryCore_iff _ _ |>.mpr ⟨?_, fun S ↦ ?_⟩⟩
    · rw [TUGame.grandValue_eq, restrictedThreePlayerGame_apply, Fin.sum_univ_three]
      simp [x]
    · have hsum : ∑ i : Fin 3, S.1.indicator x i = S.1.indicator x 1 := by
        rw [Fin.sum_univ_three]
        have h0 : S.1.indicator x 0 = 0 := by simp [x]
        have h2 : S.1.indicator x 2 = 0 := by simp [x]
        linarith
      rw [restrictedThreePlayerGame_apply, hsum]
      by_cases h1 : (1 : Fin 3) ∈ S.1
      · rw [Set.indicator_of_mem h1]
        have hx1 : x 1 = 1 := rfl
        rw [hx1]
        split_ifs <;> norm_num
      · rw [Set.indicator_of_notMem h1]
        simp [h1]
  exact ⟨hrc, hsing, hcore, restrictedThreePlayerGame.bondareva_shapley.mp hcore⟩

private noncomputable def restrictUnivBoundedCharge {X : Type u}
    (μ : BoundedCharge (Set.univ : Set (Set X))) (𝒜 : Set (Set X)) : BoundedCharge 𝒜 where
  toFun S := μ ⟨S.1, Set.mem_univ S.1⟩
  map_empty' _ := μ.apply_empty (Set.mem_univ ∅)
  map_union_disjoint' S T _ _ _ hd :=
    μ.apply_union_disjoint (Set.mem_univ S) (Set.mem_univ T) (Set.mem_univ (S ∪ T)) hd
  bdd' := let ⟨M, hM⟩ := μ.bdd'; ⟨M, fun S ↦ hM ⟨S.1, Set.mem_univ S.1⟩⟩

private lemma restrictUnivBoundedCharge_apply {X : Type u}
    (μ : BoundedCharge (Set.univ : Set (Set X))) (𝒜 : Set (Set X)) (S : 𝒜) :
    restrictUnivBoundedCharge μ 𝒜 S = μ ⟨S.1, Set.mem_univ S.1⟩ := by rfl

private lemma restrictUnivBoundedCharge_mem_kappaAdditiveSubmodule {X : Type u} (κ : Cardinal.{v})
    {μ : BoundedCharge (Set.univ : Set (Set X))}
    (hμ : μ ∈ kappaAdditiveSubmodule κ (isSetAlgebra_univ (N := X)))
    {𝒜 : Set (Set X)} (h𝒜 : IsSetAlgebra 𝒜) :
    restrictUnivBoundedCharge μ 𝒜 ∈ kappaAdditiveSubmodule κ h𝒜 := by
  rw [mem_kappaAdditiveSubmodule_iff] at hμ ⊢
  have hadd := (restrictUnivBoundedCharge μ 𝒜).isAdditiveSetFun h𝒜
  refine ⟨hadd, (hadd.isKappaContinuous_iff_isUpperKappaContinuousAt_empty κ).mpr ?_⟩
  rw [isUpperKappaContinuousAt_def]
  intro I _ _ _ hI F hanti hinter
  have haddU := μ.isAdditiveSetFun isSetAlgebra_univ
  have hemp := (haddU.isKappaContinuous_iff_isUpperKappaContinuousAt_empty κ).mp hμ.2
  rw [isUpperKappaContinuousAt_def] at hemp
  exact hemp I hI (fun i ↦ ⟨(F i : Set X), Set.mem_univ _⟩) hanti hinter

/-- Countably-infinite-player veto game on `(ℕ, Set.univ)`: player `0` is a veto player and every
coalition `S` containing `0` earns the geometric $\ell^1$-Dirac worth
$\sum_{n = 0}^\infty 2^{-n} \mathbf{1}_{n \in S}$ (`v(ℕ) = 2`, while `v({0}) + v({1}) = 1 < 3/2 =
v({0, 1})`). -/
noncomputable def infiniteDiracGame : TUGame (Set.univ : Set (Set ℕ)) :=
  TUGame.mk
    (fun S ↦ @ite ℝ ((0 : ℕ) ∈ S.1) (Classical.propDecidable _)
      (BoundedCharge.l1DiracSeries (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two
        (fun n ↦ n) S) 0)
    (Set.mem_univ ∅)
    (Set.mem_univ Set.univ)
    (by simp)

private lemma infiniteDiracGame_apply (S : (Set.univ : Set (Set ℕ))) :
    infiniteDiracGame S =
      @ite ℝ ((0 : ℕ) ∈ S.1) (Classical.propDecidable _)
        (BoundedCharge.l1DiracSeries (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two
          (fun n ↦ n) S) 0 := by
  rw [infiniteDiracGame, TUGame.coe_mk]

/-- `infiniteDiracGame` is a game without restricted cooperation on `ℕ` that is strictly
superadditive (`v({0}) + v({1}) < v({0, 1})`) and possesses a nonempty $\kappa$-core — hence is
$\kappa$-balanced — for every cardinal `κ`. -/
theorem infiniteDiracGame_nonempty_kappaCore_and_isKappaBalanced (κ : Cardinal.{v}) :
    infiniteDiracGame.WithoutRestrictedCooperation ∧
      infiniteDiracGame ⟨{0}, Set.mem_univ _⟩ + infiniteDiracGame ⟨{1}, Set.mem_univ _⟩ <
        infiniteDiracGame ⟨{0, 1}, Set.mem_univ _⟩ ∧
      (infiniteDiracGame.kappaCore κ).Nonempty ∧
      infiniteDiracGame.IsKappaBalanced κ := by
  classical
  let μ₀ : BoundedCharge (Set.univ : Set (Set ℕ)) :=
    BoundedCharge.l1DiracSeries (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two (fun n ↦ n)
  have hμ₀_nonneg : ∀ S : (Set.univ : Set (Set ℕ)), 0 ≤ μ₀ S := fun S ↦ by
    rw [BoundedCharge.l1DiracSeries_apply]
    refine tsum_nonneg fun n ↦ mul_nonneg (by positivity) ?_
    by_cases hn : n ∈ S.1 <;> simp [hn]
  have hcore : (infiniteDiracGame.kappaCore κ).Nonempty := by
    refine ⟨restrictUnivBoundedCharge μ₀ (generateSetAlgebra (Set.univ : Set (Set ℕ))), ?_⟩
    rw [TUGame.mem_kappaCore_iff]
    refine ⟨restrictUnivBoundedCharge_mem_kappaAdditiveSubmodule κ
      (BoundedCharge.l1DiracSeries_mem_kappaAdditiveSubmodule κ _ _ _)
      isSetAlgebra_generateSetAlgebra, ?_, fun S ↦ ?_⟩
    · rw [restrictUnivBoundedCharge_apply, TUGame.grandValue_eq, infiniteDiracGame_apply]
      simp [μ₀]
    · rw [restrictUnivBoundedCharge_apply, infiniteDiracGame_apply]
      have hS_eq : (⟨(toFieldHull S : Set ℕ), Set.mem_univ _⟩ : (Set.univ : Set (Set ℕ))) = S :=
        Subtype.ext (coe_toFieldHull S)
      rw [hS_eq]
      split_ifs
      · exact le_rfl
      · exact hμ₀_nonneg S
  have hsuper :
      infiniteDiracGame ⟨{0}, Set.mem_univ _⟩ + infiniteDiracGame ⟨{1}, Set.mem_univ _⟩ <
        infiniteDiracGame ⟨{0, 1}, Set.mem_univ _⟩ := by
    have hv0 : infiniteDiracGame ⟨{0}, Set.mem_univ _⟩ = 1 := by
      have hite : infiniteDiracGame ⟨{0}, Set.mem_univ _⟩ =
          BoundedCharge.l1DiracSeries (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two
            (fun n ↦ n) ⟨{0}, Set.mem_univ _⟩ := by
        simp [infiniteDiracGame_apply]
      rw [hite, BoundedCharge.l1DiracSeries_apply]
      have hterm : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
          BoundedCharge.dirac Set.univ n ⟨{0}, Set.mem_univ _⟩) =
          fun n : ℕ ↦ if n = 0 then 1 else 0 := funext fun n ↦ by
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      rw [hterm, tsum_ite_eq]
    have hv1 : infiniteDiracGame ⟨{1}, Set.mem_univ _⟩ = 0 := by
      simp [infiniteDiracGame_apply]
    have hv01 : (3 / 2 : ℝ) ≤ infiniteDiracGame ⟨{0, 1}, Set.mem_univ _⟩ := by
      have hite : infiniteDiracGame ⟨{0, 1}, Set.mem_univ _⟩ =
          BoundedCharge.l1DiracSeries (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two
            (fun n ↦ n) ⟨{0, 1}, Set.mem_univ _⟩ := by
        simp [infiniteDiracGame_apply]
      rw [hite, BoundedCharge.l1DiracSeries_apply]
      have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
          BoundedCharge.dirac Set.univ n ⟨{0, 1}, Set.mem_univ _⟩) :=
        Summable.of_norm_bounded summable_geometric_two.norm fun n ↦ by
          rw [norm_mul, Real.norm_eq_abs (BoundedCharge.dirac _ _ _)]
          simpa using mul_le_mul_of_nonneg_left
            (BoundedCharge.abs_dirac_le_one n ⟨{0, 1}, Set.mem_univ _⟩)
            (norm_nonneg ((1 / 2 : ℝ) ^ n))
      have hle := hsum.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦ by
        refine mul_nonneg (by positivity) ?_
        by_cases hn : n ∈ ({0, 1} : Set ℕ) <;> simp [hn]
      have hfin : ∑ n ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ n *
          BoundedCharge.dirac Set.univ n ⟨{0, 1}, Set.mem_univ _⟩ = 3 / 2 := by
        rw [Finset.sum_pair (by decide)]
        have h0m : (0 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp
        have h1m : (1 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp
        rw [BoundedCharge.dirac_apply_of_mem h0m, BoundedCharge.dirac_apply_of_mem h1m]
        norm_num
      linarith
    linarith
  exact ⟨infiniteDiracGame.withoutRestrictedCooperation_iff.mpr isSetAlgebra_univ, hsuper, hcore,
    (infiniteDiracGame.nonempty_kappaCore_iff_isKappaBalanced κ).mp hcore⟩

end Benchmarks

end Papers.arxiv_2211_05843
