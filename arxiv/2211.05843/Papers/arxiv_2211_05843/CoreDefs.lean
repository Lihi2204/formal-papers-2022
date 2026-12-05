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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Papers.arxiv_2211_05843.Duality
public import Papers.arxiv_2211_05843.SimpleFunctions

/-!
# The $\kappa$-Core and $\kappa$-Balancedness of Transferable Utility Games

This module formalizes transferable utility (TU) cooperative games with and without restricted
cooperation, the additive core ($\mathrm{ba\text{-}core}$), the $\sigma$-additive core
($\mathrm{ca\text{-}core}$), the $\kappa$-core ($\kappa\text{-}\mathrm{core}$), the ordinary core
for finite player sets, Schmeidler balancedness, ordinary balancedness, Schmeidler
$\kappa$-balancedness, $\kappa$-balancedness, and the equivalence connecting $\kappa$-balancedness
and Schmeidler $\kappa$-balancedness to infinite linear programming supervalues, from Section 4 of
David Bartl and Miklós Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"*
(`arXiv:2211.05843v1`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `TUGame`, `TUGame.grandCoalition`, `TUGame.grandValue`, `TUGame.WithoutRestrictedCooperation`,
  `TUGame.WithRestrictedCooperation`, `TUGame.IsNonneg`: transferable utility games on a feasible
  coalition family `𝒜'` containing `∅` and `Set.univ`, and their cooperation regimes relative to
  the field hull `MeasureTheory.generateSetAlgebra 𝒜'`.
- `toFieldHull`, `TUGame.baCore`, `TUGame.caCore`, `TUGame.kappaCore`, `TUGame.ordinaryCore`,
  `TUGame.kappaCore_aleph0_eq_caCore`: the additive, $\sigma$-additive, $\kappa$-additive, and
  finite-player ordinary cores of a TU game.
- `TUGame.starWeightCone`, `coalitionalLinearMap`, `grandIndicator`, `TUGame.objectiveLinearMap`:
  the cones $\mathbb{R}_+^{(\mathcal{A}')}$ (`PointedCone.positive ℝ (𝒜' →₀ ℝ)`) and
  $\mathbb{R}_*^{(\mathcal{A}')}$, the coalitional indicator map $A$, target $\chi_N$, and payoff
  functional $c$.
- `TUGame.schmeidlerValue`, `TUGame.IsSchmeidlerBalanced`, `TUGame.IsOrdinarilyBalanced`,
  `TUGame.isOrdinarilyBalanced_iff_isSchmeidlerBalanced`: Schmeidler balancedness and its
  equivalence with ordinary balancedness on finite player sets.
- `TUGame.posGameCone`, `TUGame.gameCone`, `TUGame.IsSchmeidlerKappaBalanced`,
  `TUGame.IsKappaBalanced`: the primal cones $K_v^+$ and $K_v$, Schmeidler $\kappa$-balancedness,
  and $\kappa$-balancedness, together with their primal supervalue characterizations and implication
  hierarchy.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, ):
  - Line 365: `TUGame`, `TUGame.WithoutRestrictedCooperation`, `TUGame.WithRestrictedCooperation`.
  - Lines 375–405 (Definitions 9–11, , ): `TUGame.baCore`,
    `TUGame.caCore`, `TUGame.kappaCore`, `TUGame.kappaCore_aleph0_eq_caCore`, `TUGame.ordinaryCore`.
  - Lines 412–430 (Definition 12, , ):
    `TUGame.schmeidlerValue`, `TUGame.IsSchmeidlerBalanced`, `TUGame.IsOrdinarilyBalanced`,
    `TUGame.isOrdinarilyBalanced_iff_isSchmeidlerBalanced`.
  - Lines 436–488 (Definition 13, , ):
    `TUGame.posGameCone`, `TUGame.IsSchmeidlerKappaBalanced`,
    `TUGame.IsSchmeidlerKappaBalanced.isSchmeidlerBalanced`.
  - Lines 490–550 (Definition 14 & Remark 15, , ,
    ): `TUGame.starWeightCone`, `TUGame.gameCone`, `TUGame.IsKappaBalanced`,
    `TUGame.isSchmeidlerKappaBalanced_iff_primalSupervalue_le`,
    `TUGame.isKappaBalanced_iff_primalSupervalue_le`,
    `TUGame.IsKappaBalanced.isSchmeidlerKappaBalanced`.

## Formalization Notes

None. (In Remark 15, , line 529, "The cone $K_v$ or $K_v^+$ ... with
$P = \mathbb{R}_+^{(\mathcal{A}')}$ or $P = \mathbb{R}_*^{(\mathcal{A}')}$, respectively" inverts
the prose order of the two cones relative to equations (4) and (5); `posGameCone` pairs $K_v^+$
with $\mathbb{R}_+^{(\mathcal{A}')}$ and `gameCone` pairs $K_v$ with $\mathbb{R}_*^{(\mathcal{A}')}$
as defined in equations (4)–(5).)
-/

public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

/-! ### 1. Transferable utility games and cooperation regimes -/

section TUGames

variable {N : Type u}

/-- Canonical inclusion of a feasible coalition family `𝒜'` into its field hull
`MeasureTheory.generateSetAlgebra 𝒜'`. -/
def toFieldHull {𝒜' : Set (Set N)} (S : 𝒜') : generateSetAlgebra 𝒜' :=
  ⟨S.1, self_subset_generateSetAlgebra S.2⟩

/-- Definitional unfolding of `toFieldHull`. -/
lemma toFieldHull_def {𝒜' : Set (Set N)} (S : 𝒜') :
    toFieldHull S = ⟨S.1, self_subset_generateSetAlgebra S.2⟩ := by rfl

@[simp, grind =]
theorem coe_toFieldHull {𝒜' : Set (Set N)} (S : 𝒜') :
    (toFieldHull S : Set N) = S.1 := by rfl

/-- `toFieldHull` is injective on `𝒜'`. -/
theorem toFieldHull_injective (𝒜' : Set (Set N)) :
    Injective (toFieldHull (𝒜' := 𝒜')) := by
  intro S T h
  exact Subtype.ext (congrArg (Subtype.val : generateSetAlgebra 𝒜' → Set N) h)

/-- A transferable utility (TU) cooperative game on a coalition system `𝒜' : Set (Set N)`
containing `∅` and `Set.univ`, assigning a real worth to each feasible coalition with `v(∅) = 0`. -/
@[ext]
structure TUGame (𝒜' : Set (Set N)) where
  /-- Characteristic function assigning real coalitional worths on `𝒜'`. -/
  toFun : 𝒜' → ℝ
  /-- Feasibility of the empty coalition (`∅ ∈ 𝒜'`). -/
  empty_mem : ∅ ∈ 𝒜'
  /-- Feasibility of the grand coalition (`Set.univ ∈ 𝒜'`). -/
  univ_mem : Set.univ ∈ 𝒜'
  /-- Normalization at the empty coalition (`v(∅) = 0`). -/
  map_empty' : toFun ⟨∅, empty_mem⟩ = 0

namespace TUGame

variable {𝒜' : Set (Set N)}

/-- `FunLike` coercion of `TUGame 𝒜'` to `𝒜' → ℝ`. -/
instance instFunLike : FunLike (TUGame 𝒜') 𝒜' ℝ where
  coe := TUGame.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem toFun_eq_coe (v : TUGame 𝒜') : v.toFun = ⇑v := by rfl

@[simp, grind =]
theorem coe_mk (f : 𝒜' → ℝ) (h0 hN hemp) : ⇑(TUGame.mk f h0 hN hemp) = f := by rfl

/-- Worth of the empty coalition is `0`. -/
@[simp, grind =]
theorem apply_empty (v : TUGame 𝒜') : v ⟨∅, v.empty_mem⟩ = 0 := v.map_empty'

/-- Worth of `∅` with any proof `h : ∅ ∈ 𝒜'` is `0`. -/
theorem apply_empty_of_mem (v : TUGame 𝒜') (h : ∅ ∈ 𝒜') : v ⟨∅, h⟩ = 0 :=
  v.map_empty'

/-- The grand coalition `⟨Set.univ, v.univ_mem⟩` in `𝒜'`. -/
def grandCoalition (v : TUGame 𝒜') : 𝒜' := ⟨Set.univ, v.univ_mem⟩

/-- Definitional unfolding of `TUGame.grandCoalition`. -/
lemma grandCoalition_def (v : TUGame 𝒜') : v.grandCoalition = ⟨Set.univ, v.univ_mem⟩ := by rfl

@[simp, grind =]
theorem coe_grandCoalition (v : TUGame 𝒜') : (v.grandCoalition : Set N) = Set.univ := by rfl

@[simp]
theorem toFieldHull_grandCoalition (v : TUGame 𝒜') :
    toFieldHull v.grandCoalition = ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ := by rfl

/-- Worth `v(N)` of the grand coalition. -/
def grandValue (v : TUGame 𝒜') : ℝ := v v.grandCoalition

/-- Definitional unfolding of `TUGame.grandValue`. -/
lemma grandValue_def (v : TUGame 𝒜') : v.grandValue = v v.grandCoalition := by rfl

@[simp, grind =]
theorem grandValue_eq (v : TUGame 𝒜') : v.grandValue = v ⟨Set.univ, v.univ_mem⟩ := by rfl

/-- A game `v : TUGame 𝒜'` is *without restricted cooperation* if `𝒜'` is already a field of sets
(equivalently, `𝒜' = generateSetAlgebra 𝒜'`). -/
def WithoutRestrictedCooperation (_v : TUGame 𝒜') : Prop :=
  IsSetAlgebra 𝒜'

@[simp, grind =]
theorem withoutRestrictedCooperation_iff (v : TUGame 𝒜') :
    v.WithoutRestrictedCooperation ↔ IsSetAlgebra 𝒜' := by rfl

/-- Characterization of games without restricted cooperation via `𝒜' = generateSetAlgebra 𝒜'`. -/
theorem withoutRestrictedCooperation_iff_eq_generateSetAlgebra (v : TUGame 𝒜') :
    v.WithoutRestrictedCooperation ↔ 𝒜' = generateSetAlgebra 𝒜' :=
  ⟨fun h ↦ h.generateSetAlgebra_eq.symm,
    fun h ↦ by rw [withoutRestrictedCooperation_iff, h]; exact isSetAlgebra_generateSetAlgebra⟩

/-- A game `v : TUGame 𝒜'` is *with restricted cooperation* if `𝒜'` is not a field of sets
(equivalently, `𝒜' ≠ generateSetAlgebra 𝒜'`). -/
def WithRestrictedCooperation (_v : TUGame 𝒜') : Prop :=
  ¬ IsSetAlgebra 𝒜'

@[simp, grind =]
theorem withRestrictedCooperation_iff (v : TUGame 𝒜') :
    v.WithRestrictedCooperation ↔ ¬ IsSetAlgebra 𝒜' := by rfl

/-- Characterization of games with restricted cooperation via `𝒜' ≠ generateSetAlgebra 𝒜'`. -/
theorem withRestrictedCooperation_iff_ne_generateSetAlgebra (v : TUGame 𝒜') :
    v.WithRestrictedCooperation ↔ 𝒜' ≠ generateSetAlgebra 𝒜' := by
  rw [withRestrictedCooperation_iff, ← v.withoutRestrictedCooperation_iff,
    v.withoutRestrictedCooperation_iff_eq_generateSetAlgebra]

/-- Non-negativity of a TU game (`∀ S : 𝒜', 0 ≤ v S`). -/
def IsNonneg (v : TUGame 𝒜') : Prop :=
  ∀ S : 𝒜', 0 ≤ v S

@[simp, grind =]
theorem isNonneg_iff (v : TUGame 𝒜') : v.IsNonneg ↔ ∀ S : 𝒜', 0 ≤ v S := by rfl

/-! ### 2. Additive, $\sigma$-additive, $\kappa$-additive, and ordinary cores -/

/-- The additive core $\mathrm{ba\text{-}core}(v)$ consisting of bounded finitely additive charges
`μ ∈ ba(𝒜)` on the field hull `𝒜 = generateSetAlgebra 𝒜'` that are efficient (`μ(N) = v(N)`) and
coalitionally rational (`∀ S ∈ 𝒜', v(S) ≤ μ(S)`). -/
def baCore (v : TUGame 𝒜') : Set (BoundedCharge (generateSetAlgebra 𝒜')) :=
  {μ | μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
    ∀ S : 𝒜', v S ≤ μ (toFieldHull S)}

/-- Definitional unfolding of `TUGame.baCore`. -/
lemma baCore_def (v : TUGame 𝒜') :
    v.baCore =
      {μ | μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
        ∀ S : 𝒜', v S ≤ μ (toFieldHull S)} := by rfl

@[simp, grind =]
theorem mem_baCore_iff (v : TUGame 𝒜') (μ : BoundedCharge (generateSetAlgebra 𝒜')) :
    μ ∈ v.baCore ↔
      μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
        ∀ S : 𝒜', v S ≤ μ (toFieldHull S) := by rfl

/-- The $\sigma$-additive core $\mathrm{ca\text{-}core}(v)$ consisting of bounded countably
additive charges `μ ∈ ca(𝒜)` in `v.baCore`. -/
def caCore (v : TUGame 𝒜') : Set (BoundedCharge (generateSetAlgebra 𝒜')) :=
  {μ | μ ∈ countablyAdditiveSubmodule (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) ∧
    μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
    ∀ S : 𝒜', v S ≤ μ (toFieldHull S)}

/-- Definitional unfolding of `TUGame.caCore`. -/
lemma caCore_def (v : TUGame 𝒜') :
    v.caCore =
      {μ | μ ∈ countablyAdditiveSubmodule (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) ∧
        μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
        ∀ S : 𝒜', v S ≤ μ (toFieldHull S)} := by rfl

@[simp, grind =]
theorem mem_caCore_iff (v : TUGame 𝒜') (μ : BoundedCharge (generateSetAlgebra 𝒜')) :
    μ ∈ v.caCore ↔
      μ ∈ countablyAdditiveSubmodule (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) ∧
        μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
        ∀ S : 𝒜', v S ≤ μ (toFieldHull S) := by rfl

/-- `v.caCore` is the intersection of `countablyAdditiveSubmodule` with `v.baCore`. -/
theorem caCore_eq_inter_baCore (v : TUGame 𝒜') :
    v.caCore =
      (countablyAdditiveSubmodule (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) : Set _) ∩
        v.baCore := by rfl

/-- Every element of `v.caCore` belongs to `v.baCore`. -/
theorem caCore_subset_baCore (v : TUGame 𝒜') : v.caCore ⊆ v.baCore :=
  fun _ h ↦ h.2

/-- The $\kappa$-core $\kappa\text{-}\mathrm{core}(v)$ consisting of bounded $\kappa$-additive
charges `μ ∈ ba^κ(𝒜)` on the field hull `𝒜 = generateSetAlgebra 𝒜'` that satisfy efficiency and
coalitional rationality. -/
def kappaCore (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    Set (BoundedCharge (generateSetAlgebra 𝒜')) :=
  {μ | μ ∈ kappaAdditiveSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) ∧
    μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
    ∀ S : 𝒜', v S ≤ μ (toFieldHull S)}

/-- Definitional unfolding of `TUGame.kappaCore`. -/
lemma kappaCore_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.kappaCore κ =
      {μ | μ ∈ kappaAdditiveSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) ∧
        μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
        ∀ S : 𝒜', v S ≤ μ (toFieldHull S)} := by rfl

@[simp, grind =]
theorem mem_kappaCore_iff (v : TUGame 𝒜') (κ : Cardinal.{v})
    (μ : BoundedCharge (generateSetAlgebra 𝒜')) :
    μ ∈ v.kappaCore κ ↔
      μ ∈ kappaAdditiveSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) ∧
        μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ = v.grandValue ∧
        ∀ S : 𝒜', v S ≤ μ (toFieldHull S) := by rfl

/-- `v.kappaCore κ` is the intersection of `kappaAdditiveSubmodule κ` with `v.baCore`. -/
theorem kappaCore_eq_inter_baCore (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.kappaCore κ =
      (kappaAdditiveSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')) : Set _) ∩
        v.baCore := by rfl

/-- Every element of `v.kappaCore κ` belongs to `v.baCore`. -/
theorem kappaCore_subset_baCore (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.kappaCore κ ⊆ v.baCore :=
  fun _ h ↦ h.2

/-- At `κ = ℵ₀`, the $\kappa$-core coincides with the $\sigma$-additive core `v.caCore`. -/
@[simp]
theorem kappaCore_aleph0_eq_caCore (v : TUGame 𝒜') :
    v.kappaCore (ℵ₀ : Cardinal.{v}) = v.caCore := by
  ext μ
  simp [mem_kappaCore_iff, mem_caCore_iff]

/-- Antitone monotonicity of `TUGame.kappaCore` in the cardinal `κ`. -/
theorem kappaCore_anti (v : TUGame 𝒜') {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂) :
    v.kappaCore κ₂ ⊆ v.kappaCore κ₁ :=
  fun _ ⟨h₁, h₂, h₃⟩ ↦ ⟨kappaAdditiveSubmodule_anti hκ isSetAlgebra_generateSetAlgebra h₁, h₂, h₃⟩

/-- The classical (ordinary) core of a TU game on a finite player set `N`, consisting of payoff
vectors `x : N → ℝ` with total payoff `∑ i, x i = v(N)` and coalitional payoffs
`∑ i ∈ S, x i ≥ v(S)` for every feasible coalition `S ∈ 𝒜'`. -/
def ordinaryCore [Fintype N] (v : TUGame 𝒜') : Set (N → ℝ) :=
  {x | (∑ i : N, x i) = v.grandValue ∧ ∀ S : 𝒜', v S ≤ ∑ i : N, S.1.indicator x i}

/-- Definitional unfolding of `TUGame.ordinaryCore`. -/
lemma ordinaryCore_def [Fintype N] (v : TUGame 𝒜') :
    v.ordinaryCore =
      {x | (∑ i : N, x i) = v.grandValue ∧ ∀ S : 𝒜', v S ≤ ∑ i : N, S.1.indicator x i} := by rfl

@[simp, grind =]
theorem mem_ordinaryCore_iff [Fintype N] (v : TUGame 𝒜') (x : N → ℝ) :
    x ∈ v.ordinaryCore ↔
      (∑ i : N, x i) = v.grandValue ∧ ∀ S : 𝒜', v S ≤ ∑ i : N, S.1.indicator x i := by rfl

end TUGame

end TUGames

/-! ### 3. Primal linear maps, cones, and balancedness notions -/

section Balancedness

variable {N : Type u}

/-- Linear map $A \colon \mathbb{R}^{(\mathcal{A}')} \to \Lambda(\mathcal{A})$ sending a finitely
supported weight vector `w : 𝒜' →₀ ℝ` to $\sum_{S \in \mathcal{A}'} w_S \chi_S$ in
`SimpleSetFun (generateSetAlgebra 𝒜')`. -/
noncomputable def coalitionalLinearMap (𝒜' : Set (Set N)) :
    (𝒜' →₀ ℝ) →ₗ[ℝ] SimpleSetFun (generateSetAlgebra 𝒜') :=
  SimpleSetFun.ofFinsupp (generateSetAlgebra 𝒜') ∘ₗ
    Finsupp.lmapDomain ℝ ℝ (toFieldHull (𝒜' := 𝒜'))

/-- Definitional unfolding of `coalitionalLinearMap`. -/
lemma coalitionalLinearMap_def (𝒜' : Set (Set N)) :
    coalitionalLinearMap 𝒜' =
      SimpleSetFun.ofFinsupp (generateSetAlgebra 𝒜') ∘ₗ
        Finsupp.lmapDomain ℝ ℝ (toFieldHull (𝒜' := 𝒜')) := by rfl

@[simp, grind =]
theorem coalitionalLinearMap_single {𝒜' : Set (Set N)} (S : 𝒜') (r : ℝ) :
    coalitionalLinearMap 𝒜' (Finsupp.single S r) =
      r • SimpleSetFun.indicator (generateSetAlgebra 𝒜') (toFieldHull S) := by
  rw [coalitionalLinearMap_def, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, ← Finsupp.smul_single_one _ r, map_smul, SimpleSetFun.indicator_def]

@[simp, grind =]
theorem coe_coalitionalLinearMap_apply {𝒜' : Set (Set N)} (w : 𝒜' →₀ ℝ) (x : N) :
    (coalitionalLinearMap 𝒜' w).1 x =
      w.sum (fun S r ↦ r * S.1.indicator (fun _ ↦ (1 : ℝ)) x) := by
  rw [coalitionalLinearMap_def, LinearMap.comp_apply, SimpleSetFun.coe_ofFinsupp,
    finsuppToLp_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Action of `BoundedCharge.toStrongDual` on `coalitionalLinearMap 𝒜' w`. -/
@[simp, grind =]
theorem toStrongDual_coalitionalLinearMap {𝒜' : Set (Set N)}
    (μ : BoundedCharge (generateSetAlgebra 𝒜')) (w : 𝒜' →₀ ℝ) :
    BoundedCharge.toStrongDual isSetAlgebra_generateSetAlgebra μ (coalitionalLinearMap 𝒜' w) =
      w.sum (fun S r ↦ r * μ (toFieldHull S)) := by
  rw [coalitionalLinearMap_def, LinearMap.comp_apply, BoundedCharge.toStrongDual_ofFinsupp,
    Finsupp.lmapDomain_apply]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Characteristic function $\chi_N \in \Lambda(\mathcal{A})$ of the grand coalition `Set.univ` in
`SimpleSetFun (generateSetAlgebra 𝒜')`. -/
noncomputable def grandIndicator (𝒜' : Set (Set N)) :
    SimpleSetFun (generateSetAlgebra 𝒜') :=
  SimpleSetFun.indicator (generateSetAlgebra 𝒜')
    ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩

/-- Definitional unfolding of `grandIndicator`. -/
lemma grandIndicator_def (𝒜' : Set (Set N)) :
    grandIndicator 𝒜' =
      SimpleSetFun.indicator (generateSetAlgebra 𝒜')
        ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ := by rfl

@[simp, grind =]
theorem coe_grandIndicator_apply (𝒜' : Set (Set N)) (x : N) :
    (grandIndicator 𝒜').1 x = 1 := by
  rw [grandIndicator_def, SimpleSetFun.indicator_apply]
  simp

@[simp, grind =]
theorem toStrongDual_grandIndicator {𝒜' : Set (Set N)}
    (μ : BoundedCharge (generateSetAlgebra 𝒜')) :
    BoundedCharge.toStrongDual isSetAlgebra_generateSetAlgebra μ (grandIndicator 𝒜') =
      μ ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩ := by
  rw [grandIndicator_def, BoundedCharge.toStrongDual_indicator]

namespace TUGame

variable {𝒜' : Set (Set N)}

/-- Weight `1` on `v.grandCoalition` maps to `grandIndicator 𝒜'` under `coalitionalLinearMap`. -/
theorem coalitionalLinearMap_single_grandCoalition (v : TUGame 𝒜') :
    coalitionalLinearMap 𝒜' (Finsupp.single v.grandCoalition 1) = grandIndicator 𝒜' := by
  simp [grandIndicator_def]

/-- Linear functional $c \colon \mathbb{R}^{(\mathcal{A}')} \to \mathbb{R}$ sending a weight
vector `w : 𝒜' →₀ ℝ` to $\sum_{S \in \mathcal{A}'} w_S v(S)$. -/
noncomputable def objectiveLinearMap (v : TUGame 𝒜') : (𝒜' →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ ⇑v

/-- Definitional unfolding of `TUGame.objectiveLinearMap`. -/
lemma objectiveLinearMap_def (v : TUGame 𝒜') :
    v.objectiveLinearMap = Finsupp.linearCombination ℝ ⇑v := by rfl

@[grind =]
theorem objectiveLinearMap_apply (v : TUGame 𝒜') (w : 𝒜' →₀ ℝ) :
    v.objectiveLinearMap w = w.sum (fun S r ↦ r * v S) := by
  rw [objectiveLinearMap_def]
  exact Finsupp.linearCombination_apply _ w

@[simp, grind =]
theorem objectiveLinearMap_single (v : TUGame 𝒜') (S : 𝒜') (r : ℝ) :
    v.objectiveLinearMap (Finsupp.single S r) = r * v S := by
  simp [objectiveLinearMap_def]

/-- The pointed convex cone
$\mathbb{R}_*^{(\mathcal{A}')} = \{\lambda \in \mathbb{R}^{(\mathcal{A}')} :
\forall S \in \mathcal{A}' \setminus \{N\},\ \lambda_S \ge 0\}$ leaving the weight on the grand
coalition sign-unrestricted. -/
def starWeightCone (v : TUGame 𝒜') : PointedCone ℝ (𝒜' →₀ ℝ) where
  carrier := {w | ∀ S : 𝒜', S ≠ v.grandCoalition → 0 ≤ w S}
  add_mem' h₁ h₂ S hS := add_nonneg (h₁ S hS) (h₂ S hS)
  zero_mem' _ _ := le_rfl
  smul_mem' r {_} hw S hS := mul_nonneg r.2 (hw S hS)

@[simp, grind =]
theorem mem_starWeightCone_iff (v : TUGame 𝒜') {w : 𝒜' →₀ ℝ} :
    w ∈ v.starWeightCone ↔ ∀ S : 𝒜', S ≠ v.grandCoalition → 0 ≤ w S := by rfl

/-- Characterization of `TUGame.starWeightCone` via `S.1 ≠ Set.univ`. -/
theorem mem_starWeightCone_iff_val_ne_univ (v : TUGame 𝒜') {w : 𝒜' →₀ ℝ} :
    w ∈ v.starWeightCone ↔ ∀ S : 𝒜', S.1 ≠ Set.univ → 0 ≤ w S := by
  rw [mem_starWeightCone_iff]
  exact forall_congr' fun S ↦ imp_congr_left
    ⟨fun h hval ↦ h (Subtype.ext hval), fun h hsub ↦ h (congrArg Subtype.val hsub)⟩

/-- Every non-negative weight vector `w ∈ PointedCone.positive ℝ (𝒜' →₀ ℝ)` belongs to
`v.starWeightCone`. -/
theorem positive_le_starWeightCone (v : TUGame 𝒜') :
    PointedCone.positive ℝ (𝒜' →₀ ℝ) ≤ v.starWeightCone :=
  fun _ hw S _ ↦ ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mp hw) S

/-- Any non-negative multiple of a basis vector `Finsupp.single S r` (`r ≥ 0`) belongs to
`v.starWeightCone`. -/
theorem single_mem_starWeightCone_of_nonneg (v : TUGame 𝒜') (S : 𝒜') {r : ℝ} (hr : 0 ≤ r) :
    Finsupp.single S r ∈ v.starWeightCone :=
  v.positive_le_starWeightCone ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr
    (Finsupp.single_nonneg.mpr hr))

/-- Every scalar multiple (positive or negative) of `Finsupp.single v.grandCoalition 1` belongs to
`v.starWeightCone`. -/
theorem single_grandCoalition_mem_starWeightCone (v : TUGame 𝒜') (r : ℝ) :
    Finsupp.single v.grandCoalition r ∈ v.starWeightCone := by
  rw [mem_starWeightCone_iff]
  intro S hS
  rw [Finsupp.single_apply, ite_eq_right hS.symm]

/-- Extended-real supremum
$\sup \{\sum_{S \in \mathcal{A}'} \lambda_S v(S) :
\sum_{S \in \mathcal{A}'} \lambda_S \chi_S = \chi_N,\ \lambda \in \mathbb{R}_+^{(\mathcal{A}')}\}$
governing Schmeidler balancedness. -/
noncomputable def schmeidlerValue (v : TUGame 𝒜') : EReal :=
  sSup ((fun w : 𝒜' →₀ ℝ ↦ (v.objectiveLinearMap w : EReal)) ''
    {w | w ∈ PointedCone.positive ℝ (𝒜' →₀ ℝ) ∧ coalitionalLinearMap 𝒜' w = grandIndicator 𝒜'})

/-- Definitional unfolding of `TUGame.schmeidlerValue`. -/
lemma schmeidlerValue_def (v : TUGame 𝒜') :
    v.schmeidlerValue =
      sSup ((fun w : 𝒜' →₀ ℝ ↦ (v.objectiveLinearMap w : EReal)) ''
        {w | w ∈ PointedCone.positive ℝ (𝒜' →₀ ℝ) ∧
          coalitionalLinearMap 𝒜' w = grandIndicator 𝒜'}) := by rfl

/-- `v(N) ≤ v.schmeidlerValue` for every TU game `v`, witnessed by putting weight `1` on the grand
coalition. -/
theorem grandValue_le_schmeidlerValue (v : TUGame 𝒜') :
    (v.grandValue : EReal) ≤ v.schmeidlerValue := by
  rw [schmeidlerValue_def]
  refine le_sSup ⟨Finsupp.single v.grandCoalition 1, ⟨?_, ?_⟩, ?_⟩
  · exact (PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr (Finsupp.single_nonneg.mpr zero_le_one)
  · exact v.coalitionalLinearMap_single_grandCoalition
  · dsimp only
    rw [objectiveLinearMap_single, one_mul, grandValue_def]

/-- A game `v : TUGame 𝒜'` is *Schmeidler balanced* if `v.schmeidlerValue ≤ v(N)`. -/
def IsSchmeidlerBalanced (v : TUGame 𝒜') : Prop :=
  v.schmeidlerValue ≤ (v.grandValue : EReal)

/-- Definitional unfolding of `TUGame.IsSchmeidlerBalanced`. -/
lemma isSchmeidlerBalanced_def (v : TUGame 𝒜') :
    v.IsSchmeidlerBalanced = (v.schmeidlerValue ≤ (v.grandValue : EReal)) := by rfl

/-- Explicit quantifier characterization of Schmeidler balancedness, free of real `sSup`
totalization defaults. -/
@[simp, grind =]
theorem isSchmeidlerBalanced_iff (v : TUGame 𝒜') :
    v.IsSchmeidlerBalanced ↔
      ∀ w : 𝒜' →₀ ℝ, 0 ≤ w → coalitionalLinearMap 𝒜' w = grandIndicator 𝒜' →
        v.objectiveLinearMap w ≤ v.grandValue := by
  rw [isSchmeidlerBalanced_def, schmeidlerValue_def, sSup_le_iff]
  constructor
  · intro h w hw hAw
    exact EReal.coe_le_coe_iff.mp
      (h _ ⟨w, ⟨(PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr hw, hAw⟩, rfl⟩)
  · rintro h _ ⟨w, ⟨hw, hAw⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h w ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mp hw) hAw)

/-- Classical (ordinary) balancedness of a TU game on a finite player set `N` (Bondareva 1963;
Shapley 1967; Faigle 1989): for every non-negative weight system `w : 𝒜' → ℝ` balancing each
player (`∀ x : N, ∑ᶠ S, w S * χ_S(x) = 1`), the weighted coalitional worth satisfies
`∑ᶠ S, w S * v(S) ≤ v(N)`. -/
def IsOrdinarilyBalanced (v : TUGame 𝒜') : Prop :=
  ∀ w : 𝒜' → ℝ, (∀ S : 𝒜', 0 ≤ w S) →
    (∀ x : N, (∑ᶠ S : 𝒜', w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) = 1) →
    (∑ᶠ S : 𝒜', w S * v S) ≤ v.grandValue

/-- Definitional unfolding of `TUGame.IsOrdinarilyBalanced`. -/
lemma isOrdinarilyBalanced_def (v : TUGame 𝒜') :
    v.IsOrdinarilyBalanced =
      (∀ w : 𝒜' → ℝ, (∀ S : 𝒜', 0 ≤ w S) →
        (∀ x : N, (∑ᶠ S : 𝒜', w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) = 1) →
        (∑ᶠ S : 𝒜', w S * v S) ≤ v.grandValue) := by rfl

/-- For finite player sets, ordinary balancedness and Schmeidler balancedness coincide. -/
theorem isOrdinarilyBalanced_iff_isSchmeidlerBalanced [Finite N] (v : TUGame 𝒜') :
    v.IsOrdinarilyBalanced ↔ v.IsSchmeidlerBalanced := by
  have : Finite 𝒜' := Set.toFinite 𝒜'
  let _ : Fintype 𝒜' := Fintype.ofFinite 𝒜'
  rw [isOrdinarilyBalanced_def, isSchmeidlerBalanced_iff]
  have hsum_eq : ∀ (w : 𝒜' →₀ ℝ) (g : 𝒜' → ℝ),
      w.sum (fun S r ↦ r * g S) = ∑ᶠ S : 𝒜', w S * g S := by
    intro w g
    rw [finsum_eq_sum_of_fintype, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  have hA_iff : ∀ w : 𝒜' →₀ ℝ,
      coalitionalLinearMap 𝒜' w = grandIndicator 𝒜' ↔
        ∀ x : N, (∑ᶠ S : 𝒜', w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
    intro w
    constructor
    · intro h x
      have hx := congrFun (congrArg (fun f : SimpleSetFun (generateSetAlgebra 𝒜') ↦ ⇑f.1) h) x
      rwa [coe_coalitionalLinearMap_apply, coe_grandIndicator_apply, hsum_eq] at hx
    · intro h
      apply Subtype.ext; apply lp.ext; ext x
      rw [coe_coalitionalLinearMap_apply, coe_grandIndicator_apply, hsum_eq]
      exact h x
  constructor
  · intro h w hw hAw
    rw [objectiveLinearMap_apply, hsum_eq]
    exact h ⇑w hw ((hA_iff w).mp hAw)
  · intro h w hw hbal
    let wf : 𝒜' →₀ ℝ := Finsupp.equivFunOnFinite.symm w
    have hwf_coe : ⇑wf = w := Finsupp.equivFunOnFinite.apply_symm_apply w
    have hle := h wf (fun S ↦ by simpa [hwf_coe] using hw S)
      ((hA_iff wf).mpr (by simpa [hwf_coe] using hbal))
    rwa [objectiveLinearMap_apply, hsum_eq, hwf_coe] at hle

/-- The non-negative primal cone
$K_v^+ = \{(\sum_{S \in \mathcal{A}'} \lambda_S \chi_S, \sum_{S \in \mathcal{A}'} \lambda_S v(S)) :
\lambda \in \mathbb{R}_+^{(\mathcal{A}')}\}$ in
`WeakBilin (dualPairPairing (kappaDualSubmodule κ isSetAlgebra_generateSetAlgebra)) × ℝ`. -/
noncomputable def posGameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    Set (WeakBilin (dualPairPairing
      (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))) × ℝ) :=
  primalCone (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
    (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜') v.objectiveLinearMap

/-- Definitional unfolding of `TUGame.posGameCone`. -/
lemma posGameCone_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.posGameCone κ =
      primalCone (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜')
        v.objectiveLinearMap := by rfl

@[simp, grind =]
theorem mem_posGameCone_iff (v : TUGame 𝒜') (κ : Cardinal.{v})
    {p : WeakBilin (dualPairPairing
      (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))) × ℝ} :
    p ∈ v.posGameCone κ ↔
      ∃ w : 𝒜' →₀ ℝ, 0 ≤ w ∧
        (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (coalitionalLinearMap 𝒜' w), v.objectiveLinearMap w) = p := by
  simp [posGameCone_def, PointedCone.mem_positive]

/-- The primal cone
$K_v = \{(\sum_{S \in \mathcal{A}'} \lambda_S \chi_S, \sum_{S \in \mathcal{A}'} \lambda_S v(S)) :
\lambda \in \mathbb{R}_*^{(\mathcal{A}')}\}$ in
`WeakBilin (dualPairPairing (kappaDualSubmodule κ isSetAlgebra_generateSetAlgebra)) × ℝ`. -/
noncomputable def gameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    Set (WeakBilin (dualPairPairing
      (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))) × ℝ) :=
  primalCone (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
    v.starWeightCone (coalitionalLinearMap 𝒜') v.objectiveLinearMap

/-- Definitional unfolding of `TUGame.gameCone`. -/
lemma gameCone_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.gameCone κ =
      primalCone (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') v.objectiveLinearMap := by rfl

@[simp, grind =]
theorem mem_gameCone_iff (v : TUGame 𝒜') (κ : Cardinal.{v})
    {p : WeakBilin (dualPairPairing
      (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))) × ℝ} :
    p ∈ v.gameCone κ ↔
      ∃ w ∈ v.starWeightCone,
        (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))))
          (coalitionalLinearMap 𝒜' w) = p.1 ∧ v.objectiveLinearMap w = p.2 := by
  rw [gameCone_def, mem_primalCone_iff]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦ Prod.ext_iff

/-- Inclusion $K_v^+ \subseteq K_v$. -/
theorem posGameCone_subset_gameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.posGameCone κ ⊆ v.gameCone κ := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_gameCone_iff]
  exact ⟨w, v.positive_le_starWeightCone ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr hw), rfl, rfl⟩

/-- `(\chi_N, v(N))` belongs to `v.posGameCone κ`. -/
theorem grandPair_mem_posGameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (grandIndicator 𝒜'), v.grandValue) ∈ v.posGameCone κ := by
  rw [mem_posGameCone_iff]
  refine ⟨Finsupp.single v.grandCoalition 1, Finsupp.single_nonneg.mpr zero_le_one, ?_⟩
  rw [v.coalitionalLinearMap_single_grandCoalition, objectiveLinearMap_single, one_mul,
    grandValue_def]

/-- `(\chi_N, v(N))` belongs to `v.gameCone κ`. -/
theorem grandPair_mem_gameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (grandIndicator 𝒜'), v.grandValue) ∈ v.gameCone κ :=
  v.posGameCone_subset_gameCone κ (v.grandPair_mem_posGameCone κ)

/-- A game `v : TUGame 𝒜'` is *Schmeidler $\kappa$-balanced* if `z ≤ v(N)` for every `z : ℝ` such
that `(\chi_N, z) ∈ closure (v.posGameCone κ)`. -/
def IsSchmeidlerKappaBalanced (v : TUGame 𝒜') (κ : Cardinal.{v}) : Prop :=
  ∀ z : ℝ,
    (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      (grandIndicator 𝒜'), z) ∈ closure (v.posGameCone κ) →
      z ≤ v.grandValue

/-- Definitional unfolding of `TUGame.IsSchmeidlerKappaBalanced`. -/
lemma isSchmeidlerKappaBalanced_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsSchmeidlerKappaBalanced κ =
      (∀ z : ℝ,
        (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'), z) ∈ closure (v.posGameCone κ) →
          z ≤ v.grandValue) := by rfl

@[simp, grind =]
theorem isSchmeidlerKappaBalanced_iff (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsSchmeidlerKappaBalanced κ ↔
      ∀ z : ℝ,
        (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'), z) ∈ closure (v.posGameCone κ) →
          z ≤ v.grandValue := by rfl

/-- A game `v : TUGame 𝒜'` is *$\kappa$-balanced* if `z ≤ v(N)` for every `z : ℝ` such that
`(\chi_N, z) ∈ closure (v.gameCone κ)`. -/
def IsKappaBalanced (v : TUGame 𝒜') (κ : Cardinal.{v}) : Prop :=
  ∀ z : ℝ,
    (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      (grandIndicator 𝒜'), z) ∈ closure (v.gameCone κ) →
      z ≤ v.grandValue

/-- Definitional unfolding of `TUGame.IsKappaBalanced`. -/
lemma isKappaBalanced_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ =
      (∀ z : ℝ,
        (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'), z) ∈ closure (v.gameCone κ) →
          z ≤ v.grandValue) := by rfl

@[simp, grind =]
theorem isKappaBalanced_iff (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ ↔
      ∀ z : ℝ,
        (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'), z) ∈ closure (v.gameCone κ) →
          z ≤ v.grandValue := by rfl

/-! ### 4. Supervalue equivalences and balancedness hierarchy -/

/-- The primal LP associated with `posGameCone` is always superconsistent. -/
theorem isPrimalSuperconsistent_posGameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    IsPrimalSuperconsistent (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
      v.objectiveLinearMap := by
  rw [isPrimalSuperconsistent_iff, ← posGameCone_def]
  exact ⟨v.grandValue, subset_closure (v.grandPair_mem_posGameCone κ)⟩

/-- The primal LP associated with `gameCone` is always superconsistent. -/
theorem isPrimalSuperconsistent_gameCone (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    IsPrimalSuperconsistent (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜') v.objectiveLinearMap := by
  rw [isPrimalSuperconsistent_iff, ← gameCone_def]
  exact ⟨v.grandValue, subset_closure (v.grandPair_mem_gameCone κ)⟩

/-- Supervalue characterization of Schmeidler $\kappa$-balancedness: `v` is Schmeidler
$\kappa$-balanced if and only if the supervalue of the primal LP over
$\mathbb{R}_+^{(\mathcal{A}')}$ is at most `v(N)`. -/
theorem isSchmeidlerKappaBalanced_iff_primalSupervalue_le (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsSchmeidlerKappaBalanced κ ↔
      primalSupervalue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
        v.objectiveLinearMap ≤ (v.grandValue : EReal) := by
  rw [isSchmeidlerKappaBalanced_iff, primalSupervalue_def, sSup_le_iff]
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    rw [mem_primalSuperFiber_iff, ← posGameCone_def] at hz
    exact EReal.coe_le_coe_iff.mpr (h z hz)
  · intro h z hz
    have hmem : z ∈ primalSuperFiber
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
        v.objectiveLinearMap := by
      rwa [mem_primalSuperFiber_iff, ← posGameCone_def]
    exact EReal.coe_le_coe_iff.mp (h (z : EReal) ⟨z, hmem, rfl⟩)

/-- Schmeidler $\kappa$-balancedness is equivalent to the primal LP over
$\mathbb{R}_+^{(\mathcal{A}')}$ having finite supervalue equal to `v(N)`. -/
theorem isSchmeidlerKappaBalanced_iff_isFiniteSupervalue (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsSchmeidlerKappaBalanced κ ↔
      IsFiniteSupervalue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
        v.objectiveLinearMap v.grandValue := by
  rw [isSchmeidlerKappaBalanced_iff, isFiniteSupervalue_iff]
  have hgv : v.grandValue ∈ primalSuperFiber
      (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      (PointedCone.positive ℝ (𝒜' →₀ ℝ)) (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
      v.objectiveLinearMap := by
    rw [mem_primalSuperFiber_iff, ← posGameCone_def]
    exact subset_closure (v.grandPair_mem_posGameCone κ)
  constructor
  · intro h
    refine ⟨fun z hz ↦ h z ?_, fun w hw ↦ hw hgv⟩
    rwa [mem_primalSuperFiber_iff, ← posGameCone_def] at hz
  · intro hlub z hz
    refine hlub.1 ?_
    rwa [mem_primalSuperFiber_iff, ← posGameCone_def]

/-- Supervalue characterization of $\kappa$-balancedness: `v` is $\kappa$-balanced if and only if
the supervalue of the primal LP over $\mathbb{R}_*^{(\mathcal{A}')}$ is at most `v(N)`. -/
theorem isKappaBalanced_iff_primalSupervalue_le (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ ↔
      primalSupervalue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
        v.objectiveLinearMap ≤ (v.grandValue : EReal) := by
  rw [isKappaBalanced_iff, primalSupervalue_def, sSup_le_iff]
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    rw [mem_primalSuperFiber_iff, ← gameCone_def] at hz
    exact EReal.coe_le_coe_iff.mpr (h z hz)
  · intro h z hz
    have hmem : z ∈ primalSuperFiber
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜') v.objectiveLinearMap := by
      rwa [mem_primalSuperFiber_iff, ← gameCone_def]
    exact EReal.coe_le_coe_iff.mp (h (z : EReal) ⟨z, hmem, rfl⟩)

/-- $\kappa$-balancedness is equivalent to the primal LP over $\mathbb{R}_*^{(\mathcal{A}')}$
having finite supervalue equal to `v(N)`. -/
theorem isKappaBalanced_iff_isFiniteSupervalue (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsKappaBalanced κ ↔
      IsFiniteSupervalue (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜')
        v.objectiveLinearMap v.grandValue := by
  rw [isKappaBalanced_iff, isFiniteSupervalue_iff]
  have hgv : v.grandValue ∈ primalSuperFiber
      (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
      v.starWeightCone (coalitionalLinearMap 𝒜') (grandIndicator 𝒜') v.objectiveLinearMap := by
    rw [mem_primalSuperFiber_iff, ← gameCone_def]
    exact subset_closure (v.grandPair_mem_gameCone κ)
  constructor
  · intro h
    refine ⟨fun z hz ↦ h z ?_, fun w hw ↦ hw hgv⟩
    rwa [mem_primalSuperFiber_iff, ← gameCone_def] at hz
  · intro hlub z hz
    refine hlub.1 ?_
    rwa [mem_primalSuperFiber_iff, ← gameCone_def]

/-- Every $\kappa$-balanced game is Schmeidler $\kappa$-balanced (`K_v^+ ⊆ K_v`). -/
theorem IsKappaBalanced.isSchmeidlerKappaBalanced {v : TUGame 𝒜'} {κ : Cardinal.{v}}
    (h : v.IsKappaBalanced κ) : v.IsSchmeidlerKappaBalanced κ :=
  fun z hz ↦ h z (closure_mono (v.posGameCone_subset_gameCone κ) hz)

/-- Every Schmeidler $\kappa$-balanced game is Schmeidler balanced. -/
theorem IsSchmeidlerKappaBalanced.isSchmeidlerBalanced {v : TUGame 𝒜'} {κ : Cardinal.{v}}
    (h : v.IsSchmeidlerKappaBalanced κ) : v.IsSchmeidlerBalanced := by
  rw [isSchmeidlerBalanced_iff]
  intro w hw hAw
  exact h (v.objectiveLinearMap w) (subset_closure (by
    rw [mem_posGameCone_iff]
    exact ⟨w, hw, by simp [hAw]⟩))

/-- Every $\kappa$-balanced game is Schmeidler balanced. -/
theorem IsKappaBalanced.isSchmeidlerBalanced {v : TUGame 𝒜'} {κ : Cardinal.{v}}
    (h : v.IsKappaBalanced κ) : v.IsSchmeidlerBalanced :=
  h.isSchmeidlerKappaBalanced.isSchmeidlerBalanced

private lemma continuous_weakDualPair_anti {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂)
    (𝒜' : Set (Set N)) :
    let Y₁ := kappaDualSubmodule κ₁ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
    let Y₂ := kappaDualSubmodule κ₂ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
    Continuous (fun f : WeakBilin (dualPairPairing Y₁) ↦
      toWeakDualPair Y₂ ((toWeakDualPair Y₁).symm f)) := by
  intro Y₁ Y₂
  have hsub : Y₂ ≤ Y₁ := Submodule.map_mono
    (kappaAdditiveSubmodule_anti hκ isSetAlgebra_generateSetAlgebra)
  refine WeakBilin.continuous_of_continuous_eval _ fun y ↦ ?_
  have heq : (fun a : WeakBilin (dualPairPairing Y₁) ↦
      dualPairPairing Y₂ (toWeakDualPair Y₂ ((toWeakDualPair Y₁).symm a)) y) =
      (fun a : WeakBilin (dualPairPairing Y₁) ↦ y.1 ((toWeakDualPair Y₁).symm a)) := by
    ext a
    change dualPairPairing Y₂ ((toWeakDualPair Y₂).symm
      (toWeakDualPair Y₂ ((toWeakDualPair Y₁).symm a))) y = _
    rw [toWeakDualPair_symm_apply_apply, dualPairPairing_apply]
  rw [heq]
  exact continuous_eval_weakDualPair Y₁ ⟨y.1, hsub y.2⟩

/-- Antitone monotonicity of `TUGame.IsKappaBalanced` in `κ`: if `κ₁ ≤ κ₂`, then
$\mathrm{ba}^{\kappa_2}(\mathcal{A}) \le \mathrm{ba}^{\kappa_1}(\mathcal{A})$, so the
$\kappa_2$-weak topology is coarser than the $\kappa_1$-weak topology and $\kappa_2$-balancedness
implies $\kappa_1$-balancedness. -/
theorem IsKappaBalanced.anti {v : TUGame 𝒜'} {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂)
    (h : v.IsKappaBalanced κ₂) : v.IsKappaBalanced κ₁ := by
  intro z hz
  let Y₁ := kappaDualSubmodule κ₁ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  let Y₂ := kappaDualSubmodule κ₂ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  let φ : WeakBilin (dualPairPairing Y₁) → WeakBilin (dualPairPairing Y₂) :=
    fun f ↦ toWeakDualPair Y₂ ((toWeakDualPair Y₁).symm f)
  let Φ : WeakBilin (dualPairPairing Y₁) × ℝ → WeakBilin (dualPairPairing Y₂) × ℝ :=
    Prod.map φ id
  have hcont_Φ : Continuous Φ := (continuous_weakDualPair_anti hκ 𝒜').prodMap continuous_id
  have himg : Φ '' v.gameCone κ₁ ⊆ v.gameCone κ₂ := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_gameCone_iff] at hp ⊢
    rcases hp with ⟨w, hw, hp₁, hp₂⟩
    refine ⟨w, hw, ?_, hp₂⟩
    dsimp only [Φ, φ, Prod.map]
    rw [← hp₁]
    exact congrArg (toWeakDualPair Y₂) (toWeakDualPair_symm_apply_apply Y₁ _)
  have hmem₂ : Φ (toWeakDualPair Y₁ (grandIndicator 𝒜'), z) ∈ closure (v.gameCone κ₂) :=
    closure_mono himg (image_closure_subset_closure_image hcont_Φ ⟨_, hz, rfl⟩)
  refine h z ?_
  simpa only [Φ, φ, Prod.map, id_eq, toWeakDualPair_symm_apply_apply] using hmem₂

/-- Antitone monotonicity of `TUGame.IsSchmeidlerKappaBalanced` in `κ`. -/
theorem IsSchmeidlerKappaBalanced.anti {v : TUGame 𝒜'} {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂)
    (h : v.IsSchmeidlerKappaBalanced κ₂) : v.IsSchmeidlerKappaBalanced κ₁ := by
  intro z hz
  let Y₁ := kappaDualSubmodule κ₁ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  let Y₂ := kappaDualSubmodule κ₂ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  let φ : WeakBilin (dualPairPairing Y₁) → WeakBilin (dualPairPairing Y₂) :=
    fun f ↦ toWeakDualPair Y₂ ((toWeakDualPair Y₁).symm f)
  let Φ : WeakBilin (dualPairPairing Y₁) × ℝ → WeakBilin (dualPairPairing Y₂) × ℝ :=
    Prod.map φ id
  have hcont_Φ : Continuous Φ := (continuous_weakDualPair_anti hκ 𝒜').prodMap continuous_id
  have himg : Φ '' v.posGameCone κ₁ ⊆ v.posGameCone κ₂ := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_posGameCone_iff]
    exact ⟨w, hw, Prod.ext
      (congrArg (toWeakDualPair Y₂) (toWeakDualPair_symm_apply_apply Y₁ _)) rfl⟩
  have hmem₂ : Φ (toWeakDualPair Y₁ (grandIndicator 𝒜'), z) ∈ closure (v.posGameCone κ₂) :=
    closure_mono himg (image_closure_subset_closure_image hcont_Φ ⟨_, hz, rfl⟩)
  refine h z ?_
  simpa only [Φ, φ, Prod.map, id_eq, toWeakDualPair_symm_apply_apply] using hmem₂

end TUGame

end Balancedness

end Papers.arxiv_2211_05843
