module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taduri Srinivasa Siva Rama Krishna Rao,
   "Orthogonality for biadjoints of operators", arXiv:2212.05109,
   https://arxiv.org/abs/2212.05109v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Core Definitions and Duality Infrastructure for Biadjoint Orthogonality

This module sets up the Banach-space, Birkhoff–James orthogonality, continuous-dual annihilator,
and biadjoint infrastructure used throughout the formalization of T. S. S. R. K. Rao,
*Orthogonality for biadjoints of operators* (`arXiv:2212.05109`).

## Main declarations

* `Papers.arxiv_2212_05109.BirkhoffJamesOrthogonal`,
  `Papers.arxiv_2212_05109.BirkhoffJamesOrthogonalSubspace`,
  `Papers.arxiv_2212_05109.birkhoffJamesOrthogonalComplement`: Birkhoff–James orthogonality to
  a vector and to a linear subspace ($Z^\dagger$), together with the distance characterization
  `birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm`.
* `Papers.arxiv_2212_05109.dualMap`, `Papers.arxiv_2212_05109.biadjoint`: Banach-space adjoint
  $T^* : Y^* \toL[\mathbb{K}] X^*$ and biadjoint $T^{**} : X^{**} \toL[\mathbb{K}] Y^{**}$, with
  norm-preservation (`opNorm_dualMap`, `opNorm_biadjoint`) and canonical embedding compatibility
  (`biadjoint_inclusionInDoubleDual`).
* `Papers.arxiv_2212_05109.strongDualAnnihilator`, `Papers.arxiv_2212_05109.bidualAnnihilator`,
  `Papers.arxiv_2212_05109.quotientStrongDualEquivAnnihilator`,
  `Papers.arxiv_2212_05109.strongDualQuotientAnnihilatorEquiv`,
  `Papers.arxiv_2212_05109.bidualSubmoduleEquivBidualAnnihilator`,
  `Papers.arxiv_2212_05109.bidualQuotientEquivQuotientBidualAnnihilator`: continuous-dual
  annihilator $Z^\bot \subseteq Y^*$, bidual annihilator $Z^{\bot\bot} \subseteq Y^{**}$,
  isometric identifications $(Y / Z)^* \simeqₗᵢ[\mathbb{K}] Z^\bot$,
  $Y^* / Z^\bot \simeqₗᵢ[\mathbb{K}] Z^*$, $Z^{**} \simeqₗᵢ[\mathbb{K}] Z^{\bot\bot}$, and
  $(Y / Z)^{**} \simeqₗᵢ[\mathbb{K}] Y^{**} / Z^{\bot\bot}$, quotient-norm distance identity
  `infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL`, and $d(y, Z) = d(J_Y y, Z^{\bot\bot})$
  (`infDist_inclusionInDoubleDual_bidualAnnihilator`).
* `Papers.arxiv_2212_05109.rangeSubmodule`, `Papers.arxiv_2212_05109.compactRangeSubmodule`:
  operator subspaces $\mathcal{L}(X, Z) \subseteq \mathcal{L}(X, Y)$ and
  $\mathcal{K}(X, Z) \subseteq \mathcal{L}(X, Y)$, together with `biadjoint_mem_bidualAnnihilator`,
  Gantmacher's range inclusion `biadjoint_mem_range_inclusionInDoubleDual_of_isCompactOperator`,
  and the closed-subspace compact biadjoint range theorem
  `biadjoint_mem_inclusionInDoubleDual_image_of_compactRangeSubmodule`.

## Source correspondence

* `main.tex` Section 1 (`lines 77–88`) and Section 2
  (`lines 104, 172`).
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2212_05109

/-! ### Section 1: Birkhoff–James Orthogonality -/

section BirkhoffJames

variable (𝕜 : Type*) {E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A vector `x` is Birkhoff–James orthogonal to `y` over `𝕜` (`x ⊥ y`) if `‖x‖ ≤ ‖x + c • y‖`
for every scalar `c : 𝕜`. -/
def BirkhoffJamesOrthogonal (x y : E) : Prop :=
  ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖

/-- Definitional unfolding of `BirkhoffJamesOrthogonal`. -/
theorem birkhoffJamesOrthogonal_def (x y : E) :
    BirkhoffJamesOrthogonal 𝕜 x y ↔ ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖ := by
  rw [BirkhoffJamesOrthogonal]

/-- A vector `x` is Birkhoff–James orthogonal to a linear subspace `Z` (`x ⊥ Z`) if
`‖x‖ ≤ ‖x + z‖` for every `z ∈ Z`. -/
def BirkhoffJamesOrthogonalSubspace (x : E) (Z : Submodule 𝕜 E) : Prop :=
  ∀ z ∈ Z, ‖x‖ ≤ ‖x + z‖

/-- Definitional unfolding of `BirkhoffJamesOrthogonalSubspace`. -/
theorem birkhoffJamesOrthogonalSubspace_def (x : E) (Z : Submodule 𝕜 E) :
    BirkhoffJamesOrthogonalSubspace 𝕜 x Z ↔ ∀ z ∈ Z, ‖x‖ ≤ ‖x + z‖ := by
  rw [BirkhoffJamesOrthogonalSubspace]

/-- The Birkhoff–James orthogonal complement `Z†` of a linear subspace `Z`, consisting of all
vectors `y` satisfying `y ⊥ Z`. -/
def birkhoffJamesOrthogonalComplement (Z : Submodule 𝕜 E) : Set E :=
  { y : E | BirkhoffJamesOrthogonalSubspace 𝕜 y Z }

@[simp]
theorem mem_birkhoffJamesOrthogonalComplement_iff {y : E} {Z : Submodule 𝕜 E} :
    y ∈ birkhoffJamesOrthogonalComplement 𝕜 Z ↔ BirkhoffJamesOrthogonalSubspace 𝕜 y Z := by
  rw [birkhoffJamesOrthogonalComplement]
  rfl

theorem birkhoffJamesOrthogonalSubspace_iff_forall (x : E) (Z : Submodule 𝕜 E) :
    BirkhoffJamesOrthogonalSubspace 𝕜 x Z ↔ ∀ z ∈ Z, BirkhoffJamesOrthogonal 𝕜 x z := by
  refine ⟨fun h z hz c ↦ h (c • z) (Z.smul_mem c hz), fun h z hz ↦ ?_⟩
  simpa using h z hz 1

@[simp]
theorem birkhoffJamesOrthogonalSubspace_zero_left (Z : Submodule 𝕜 E) :
    BirkhoffJamesOrthogonalSubspace 𝕜 0 Z := fun z _ ↦ by
  simp

@[simp]
theorem birkhoffJamesOrthogonalSubspace_bot (x : E) :
    BirkhoffJamesOrthogonalSubspace 𝕜 x ⊥ := by
  intro z hz
  rw [Submodule.mem_bot] at hz
  simp [hz]

theorem birkhoffJamesOrthogonalSubspace_mono {x : E} {Z₁ Z₂ : Submodule 𝕜 E} (hZ : Z₁ ≤ Z₂)
    (hx : BirkhoffJamesOrthogonalSubspace 𝕜 x Z₂) :
    BirkhoffJamesOrthogonalSubspace 𝕜 x Z₁ :=
  fun z hz ↦ hx z (hZ hz)

/-- Distance characterization of Birkhoff–James orthogonality to a subspace: `x ⊥ Z` if and
only if `d(x, Z) = ‖x‖`. -/
theorem birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm (x : E) (Z : Submodule 𝕜 E) :
    BirkhoffJamesOrthogonalSubspace 𝕜 x Z ↔ Metric.infDist x (Z : Set E) = ‖x‖ := by
  have hne : (Z : Set E).Nonempty := ⟨0, Z.zero_mem⟩
  have hle : Metric.infDist x (Z : Set E) ≤ ‖x‖ := by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x) Z.zero_mem
  constructor
  · intro hx
    refine le_antisymm hle ((Metric.le_infDist hne).mpr fun z hz ↦ ?_)
    rw [dist_eq_norm, sub_eq_add_neg]
    exact hx (-z) (by simpa using Z.smul_mem (-1 : 𝕜) hz)
  · intro hdist z hz
    have hmem : -z ∈ (Z : Set E) := by simpa using Z.smul_mem (-1 : 𝕜) hz
    calc
      ‖x‖ = Metric.infDist x (Z : Set E) := hdist.symm
      _ ≤ dist x (-z) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖x + z‖ := by rw [dist_eq_norm, sub_neg_eq_add]

end BirkhoffJames

/-! ### Section 2: Banach-Space Adjoint and Biadjoint -/

section DualAndBiadjoint

variable {𝕜 X Y W : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The Banach-space adjoint `T* : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X` of a bounded linear
operator `T : X →L[𝕜] Y`, defined by precomposition `y' ↦ y' ∘ T`. -/
noncomputable def dualMap (T : X →L[𝕜] Y) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T

/-- The biadjoint `T** : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)`
of a bounded linear operator `T : X →L[𝕜] Y`. -/
noncomputable def biadjoint (T : X →L[𝕜] Y) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
  dualMap (dualMap T)

@[simp]
theorem dualMap_apply (T : X →L[𝕜] Y) (y' : StrongDual 𝕜 Y) (x : X) :
    dualMap T y' x = y' (T x) := by
  rw [dualMap]
  rfl

@[simp]
theorem biadjoint_apply (T : X →L[𝕜] Y) (Λ : StrongDual 𝕜 (StrongDual 𝕜 X))
    (y' : StrongDual 𝕜 Y) :
    biadjoint T Λ y' = Λ (dualMap T y') := by
  rw [biadjoint]
  rfl

@[simp]
theorem dualMap_comp (S : Y →L[𝕜] W) (T : X →L[𝕜] Y) :
    dualMap (S.comp T) = (dualMap T).comp (dualMap S) := by
  ext y' x
  rfl

@[simp]
theorem biadjoint_comp (S : Y →L[𝕜] W) (T : X →L[𝕜] Y) :
    biadjoint (S.comp T) = (biadjoint S).comp (biadjoint T) := by
  ext Λ w'
  rfl

@[simp]
theorem dualMap_add (S T : X →L[𝕜] Y) :
    dualMap (S + T) = dualMap S + dualMap T := by
  ext y' x
  simp

@[simp]
theorem biadjoint_add (S T : X →L[𝕜] Y) :
    biadjoint (S + T) = biadjoint S + biadjoint T := by
  ext Λ y'
  simp

@[simp]
theorem dualMap_sub (S T : X →L[𝕜] Y) :
    dualMap (S - T) = dualMap S - dualMap T := by
  ext y' x
  simp

@[simp]
theorem biadjoint_sub (S T : X →L[𝕜] Y) :
    biadjoint (S - T) = biadjoint S - biadjoint T := by
  ext Λ y'
  simp

@[simp]
theorem dualMap_smul (c : 𝕜) (T : X →L[𝕜] Y) :
    dualMap (c • T) = c • dualMap T := by
  ext y' x
  simp

@[simp]
theorem biadjoint_smul (c : 𝕜) (T : X →L[𝕜] Y) :
    biadjoint (c • T) = c • biadjoint T := by
  ext Λ y'
  simp

/-- The Banach-space adjoint preserves the operator norm: `‖T*‖ = ‖T‖`. -/
@[simp]
theorem opNorm_dualMap (T : X →L[𝕜] Y) : ‖dualMap T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y' ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg y'))
      fun x ↦ ?_
    calc
      ‖y' (T x)‖ ≤ ‖y'‖ * ‖T x‖ := y'.le_opNorm (T x)
      _ ≤ ‖y'‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg y')
      _ = ‖T‖ * ‖y'‖ * ‖x‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (dualMap T)) fun x ↦ ?_
    obtain ⟨y', hy'_norm, hy'_val⟩ := exists_dual_vector'' 𝕜 (T x)
    have hy'_apply_norm : ‖y' (T x)‖ = ‖T x‖ := by
      rw [hy'_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    calc
      ‖T x‖ = ‖y' (T x)‖ := hy'_apply_norm.symm
      _ = ‖dualMap T y' x‖ := rfl
      _ ≤ ‖dualMap T y'‖ * ‖x‖ := (dualMap T y').le_opNorm x
      _ ≤ (‖dualMap T‖ * ‖y'‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((dualMap T).le_opNorm y') (norm_nonneg x)
      _ ≤ (‖dualMap T‖ * 1) * ‖x‖ := by gcongr
      _ = ‖dualMap T‖ * ‖x‖ := by ring

/-- The biadjoint preserves the operator norm: `‖T**‖ = ‖T‖`. -/
@[simp]
theorem opNorm_biadjoint (T : X →L[𝕜] Y) : ‖biadjoint T‖ = ‖T‖ := by
  rw [biadjoint, opNorm_dualMap, opNorm_dualMap]

/-- `T**` extends `T` along the canonical isometric embeddings into the biduals:
`T**(J_X x) = J_Y (T x)`. -/
@[simp]
theorem biadjoint_inclusionInDoubleDual (T : X →L[𝕜] Y) (x : X) :
    biadjoint T (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
      NormedSpace.inclusionInDoubleDual 𝕜 Y (T x) := by
  ext y'
  rfl

end DualAndBiadjoint

/-! ### Section 3: Continuous-Dual Annihilators, Quotient Duality, and Operator Subspaces -/

section AnnihilatorsAndOperatorSubspaces

variable (𝕜 : Type*) {X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The continuous-dual annihilator `Z⊥ ⊆ StrongDual 𝕜 Y` of a submodule `Z ⊆ Y`. -/
noncomputable def strongDualAnnihilator (Z : Submodule 𝕜 Y) : Submodule 𝕜 (StrongDual 𝕜 Y) where
  carrier := { y' : StrongDual 𝕜 Y | ∀ z ∈ Z, y' z = 0 }
  add_mem' {_ _} ha hb z hz := by simp [ha z hz, hb z hz]
  zero_mem' z _ := by simp
  smul_mem' c {_} ha z hz := by simp [ha z hz]

/-- The bidual annihilator `Z⊥⊥ ⊆ StrongDual 𝕜 (StrongDual 𝕜 Y)` of a submodule `Z ⊆ Y`. -/
noncomputable def bidualAnnihilator (Z : Submodule 𝕜 Y) :
    Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 Y)) :=
  strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)

@[simp]
theorem mem_strongDualAnnihilator_iff {Z : Submodule 𝕜 Y} {y' : StrongDual 𝕜 Y} :
    y' ∈ strongDualAnnihilator 𝕜 Z ↔ ∀ z ∈ Z, y' z = 0 := by
  rw [strongDualAnnihilator]
  rfl

@[simp]
theorem mem_bidualAnnihilator_iff {Z : Submodule 𝕜 Y}
    {η : StrongDual 𝕜 (StrongDual 𝕜 Y)} :
    η ∈ bidualAnnihilator 𝕜 Z ↔ ∀ y' ∈ strongDualAnnihilator 𝕜 Z, η y' = 0 := by
  rw [bidualAnnihilator]
  simp

theorem inclusionInDoubleDual_mem_bidualAnnihilator_of_mem {Z : Submodule 𝕜 Y} {y : Y}
    (hy : y ∈ Z) :
    NormedSpace.inclusionInDoubleDual 𝕜 Y y ∈ bidualAnnihilator 𝕜 Z :=
  fun _ hy' ↦ hy' y hy

theorem isClosed_strongDualAnnihilator (Z : Submodule 𝕜 Y) :
    IsClosed (strongDualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 Y)) := by
  have heq : (strongDualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 Y)) =
      ⋂ z ∈ (Z : Set Y), { y' : StrongDual 𝕜 Y | y' z = 0 } := by
    ext y'
    simp
  rw [heq]
  exact isClosed_biInter fun z _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.apply 𝕜 𝕜 z).continuous

theorem isClosed_bidualAnnihilator (Z : Submodule 𝕜 Y) :
    IsClosed (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) :=
  isClosed_strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)

/-- The submodule `ℒ(X, Z) ⊆ ℒ(X, Y)` of bounded linear operators taking values in `Z`. -/
noncomputable def rangeSubmodule (Z : Submodule 𝕜 Y) : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := { T : X →L[𝕜] Y | ∀ x : X, T x ∈ Z }
  add_mem' {_ _} hS hT x := Z.add_mem (hS x) (hT x)
  zero_mem' _ := Z.zero_mem
  smul_mem' c {_} hT x := Z.smul_mem c (hT x)

/-- The submodule `𝒦(X, Z) ⊆ ℒ(X, Y)` of compact linear operators taking values in `Z`. -/
noncomputable def compactRangeSubmodule (Z : Submodule 𝕜 Y) : Submodule 𝕜 (X →L[𝕜] Y) :=
  rangeSubmodule 𝕜 Z ⊓ compactOperator (σ₁₄ := RingHom.id 𝕜) (M₁ := X) (M₄ := Y)

@[simp]
theorem mem_rangeSubmodule_iff {Z : Submodule 𝕜 Y} {T : X →L[𝕜] Y} :
    T ∈ rangeSubmodule 𝕜 Z ↔ ∀ x : X, T x ∈ Z := by
  rw [rangeSubmodule]
  rfl

@[simp]
theorem mem_compactRangeSubmodule_iff {Z : Submodule 𝕜 Y} {T : X →L[𝕜] Y} :
    T ∈ compactRangeSubmodule 𝕜 Z ↔ (∀ x : X, T x ∈ Z) ∧ IsCompactOperator T := by
  rw [compactRangeSubmodule]
  rfl

/-- If `T ∈ ℒ(X, Z)`, then `T**` takes values in `Z⊥⊥`. -/
theorem biadjoint_mem_bidualAnnihilator {Z : Submodule 𝕜 Y} {T : X →L[𝕜] Y}
    (hT : T ∈ rangeSubmodule 𝕜 Z) (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    biadjoint T Λ ∈ bidualAnnihilator 𝕜 Z := by
  intro y' hy'
  have hzero : dualMap T y' = 0 := by
    ext x
    exact hy' (T x) (hT x)
  simp [hzero]

end AnnihilatorsAndOperatorSubspaces

section CompactBiadjoint

variable (𝕜 : Type*) {X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `T : X →L[𝕜] Y` is a compact operator into a normed space `Y`, then `T**` takes values
in the canonical image of `Y` inside `Y**` (Gantmacher's theorem). -/
theorem biadjoint_mem_range_inclusionInDoubleDual_of_isCompactOperator
    {T : X →L[𝕜] Y} (hT : IsCompactOperator T) (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    biadjoint T Λ ∈ Set.range (NormedSpace.inclusionInDoubleDual 𝕜 Y) := by
  let K₀ : Set Y := closure (T '' Metric.closedBall (0 : X) 1)
  have hK₀_comp : IsCompact K₀ := hT.isCompact_closure_image_closedBall 1
  let K : Set (WeakDual 𝕜 (StrongDual 𝕜 Y)) :=
    (StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual 𝕜 Y) '' K₀
  have hcont_JY : Continuous (StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual 𝕜 Y) :=
    (NormedSpace.Dual.toWeakDual_continuous (𝕜 := 𝕜) (E := StrongDual 𝕜 Y)).comp
      (NormedSpace.inclusionInDoubleDual 𝕜 Y).continuous
  have hK_comp : IsCompact K := hK₀_comp.image hcont_JY
  have hK_closed : IsClosed K := hK_comp.isClosed
  let Φ : WeakDual 𝕜 (StrongDual 𝕜 X) → WeakDual 𝕜 (StrongDual 𝕜 Y) :=
    fun μ ↦ StrongDual.toWeakDual (biadjoint T (WeakDual.toStrongDual μ))
  have hΦ_cont : Continuous Φ := by
    refine WeakBilin.continuous_of_continuous_eval _ fun y' ↦ ?_
    change Continuous fun μ : WeakDual 𝕜 (StrongDual 𝕜 X) ↦ μ (dualMap T y')
    exact WeakBilin.eval_continuous (topDualPairing 𝕜 (StrongDual 𝕜 X)) (dualMap T y')
  let B_X : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    NormedSpace.inclusionInDoubleDualWeak 𝕜 X ''
      (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1)
  have hB_X_maps : MapsTo Φ B_X K := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨T x, subset_closure (mem_image_of_mem T hx), ?_⟩
    apply DFunLike.ext
    intro y'
    rfl
  have hgold : closure B_X = WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 _) 1 :=
    @NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one 𝕜 X _ _ _
  have hcl_maps : MapsTo Φ (closure B_X) K :=
    (hK_closed.preimage hΦ_cont).closure_subset_iff.mpr hB_X_maps
  by_cases hΛ_norm : ‖Λ‖ = 0
  · refine ⟨0, ?_⟩
    have hbi0 : biadjoint T Λ = 0 := by
      ext y'
      have hle : ‖biadjoint T Λ y'‖ ≤ 0 := by
        calc
          ‖biadjoint T Λ y'‖ ≤ ‖biadjoint T Λ‖ * ‖y'‖ := (biadjoint T Λ).le_opNorm y'
          _ ≤ (‖biadjoint T‖ * ‖Λ‖) * ‖y'‖ :=
            mul_le_mul_of_nonneg_right ((biadjoint T).le_opNorm Λ) (norm_nonneg y')
          _ = 0 := by simp [hΛ_norm]
      simpa using hle
    simp [hbi0]
  · have hΛ_norm_pos : 0 < ‖Λ‖ := lt_of_le_of_ne (norm_nonneg Λ) (Ne.symm hΛ_norm)
    let cInv : 𝕜 := algebraMap ℝ 𝕜 ‖Λ‖⁻¹
    let cNorm : 𝕜 := algebraMap ℝ 𝕜 ‖Λ‖
    have hcInv_norm : ‖cInv‖ = ‖Λ‖⁻¹ := by
      simp [cInv, RCLike.algebraMap_eq_ofReal]
    let Λ₁ : StrongDual 𝕜 (StrongDual 𝕜 X) := cInv • Λ
    have hΛ₁_mem : StrongDual.toWeakDual Λ₁ ∈ closure B_X := by
      rw [hgold]
      simp [Λ₁, norm_smul, hcInv_norm, inv_mul_cancel₀ hΛ_norm]
    obtain ⟨y₁, _, hy₁_eq⟩ := hcl_maps hΛ₁_mem
    refine ⟨cNorm • y₁, ?_⟩
    have hbi_eq : biadjoint T Λ₁ = NormedSpace.inclusionInDoubleDual 𝕜 Y y₁ :=
      StrongDual.toWeakDual.injective hy₁_eq.symm
    have hcc : cNorm * cInv = 1 := by
      dsimp only [cNorm, cInv]
      rw [← map_mul, mul_inv_cancel₀ hΛ_norm, map_one]
    calc
      NormedSpace.inclusionInDoubleDual 𝕜 Y (cNorm • y₁) =
          cNorm • NormedSpace.inclusionInDoubleDual 𝕜 Y y₁ := map_smul _ _ _
      _ = cNorm • biadjoint T Λ₁ := by rw [hbi_eq]
      _ = biadjoint T (cNorm • Λ₁) := (map_smul (biadjoint T) cNorm Λ₁).symm
      _ = biadjoint T Λ := by simp [Λ₁, smul_smul, hcc]

end CompactBiadjoint

section AnnihilatorsAndOperatorSubspaces

variable (𝕜 : Type*) {X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The canonical isometric isomorphism `(Y / Z)* ≃ₗᵢ[𝕜] Z⊥` induced by precomposition with the
quotient map `π : Y →L[𝕜] Y / Z` (cf. `main.tex` line 180). -/
noncomputable def quotientStrongDualEquivAnnihilator (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)] :
    StrongDual 𝕜 (Y ⧸ Z) ≃ₗᵢ[𝕜] strongDualAnnihilator 𝕜 Z where
  toFun ψ :=
    ⟨dualMap (Submodule.mkQL Z) ψ, (mem_strongDualAnnihilator_iff 𝕜).mpr fun z hz ↦ by
      simp [Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero Z).mpr hz]⟩
  invFun y' :=
    (Z.liftQ y'.1.toLinearMap
      fun z hz ↦ (mem_strongDualAnnihilator_iff 𝕜).mp y'.2 z hz).mkContinuous
      ‖y'.1‖ fun q ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < ‖y'.1‖ + 1 := by linarith [norm_nonneg y'.1]
      obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hpos)
      change ‖y'.1 y‖ ≤ ‖y'.1‖ * ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε
      calc
        ‖y'.1 y‖ ≤ ‖y'.1‖ * ‖y‖ := y'.1.le_opNorm y
        _ ≤ ‖y'.1‖ * (‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε / (‖y'.1‖ + 1)) :=
          mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
        _ ≤ ‖y'.1‖ * ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ +
            (‖y'.1‖ + 1) * (ε / (‖y'.1‖ + 1)) := by
          nlinarith [norm_nonneg y'.1, div_pos hε hpos]
        _ = ‖y'.1‖ * ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε := by
          rw [mul_div_cancel₀ _ hpos.ne']
  left_inv ψ := by
    ext ⟨y⟩
    rfl
  right_inv y' := by
    ext y
    rfl
  map_add' ψ₁ ψ₂ := by
    ext y
    rfl
  map_smul' c ψ := by
    ext y
    rfl
  norm_map' ψ := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun y ↦ ?_
      calc
        ‖ψ (Submodule.mkQL Z y)‖ ≤ ‖ψ‖ * ‖Submodule.mkQL Z y‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le Z y) (norm_nonneg ψ)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < ‖dualMap (Submodule.mkQL Z) ψ‖ + 1 := by
        linarith [norm_nonneg (dualMap (Submodule.mkQL Z) ψ)]
      obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hpos)
      calc
        ‖ψ (Submodule.Quotient.mk y)‖ = ‖dualMap (Submodule.mkQL Z) ψ y‖ := rfl
        _ ≤ ‖dualMap (Submodule.mkQL Z) ψ‖ * ‖y‖ := (dualMap (Submodule.mkQL Z) ψ).le_opNorm y
        _ ≤ ‖dualMap (Submodule.mkQL Z) ψ‖ *
              (‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε / (‖dualMap (Submodule.mkQL Z) ψ‖ + 1)) :=
          mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
        _ ≤ ‖dualMap (Submodule.mkQL Z) ψ‖ * ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ +
              (‖dualMap (Submodule.mkQL Z) ψ‖ + 1) *
                (ε / (‖dualMap (Submodule.mkQL Z) ψ‖ + 1)) := by
          nlinarith [norm_nonneg (dualMap (Submodule.mkQL Z) ψ), div_pos hε hpos]
        _ = ‖dualMap (Submodule.mkQL Z) ψ‖ * ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε := by
          rw [mul_div_cancel₀ _ hpos.ne']

@[simp]
theorem quotientStrongDualEquivAnnihilator_apply_coe (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (ψ : StrongDual 𝕜 (Y ⧸ Z)) (y : Y) :
    (quotientStrongDualEquivAnnihilator 𝕜 Z ψ : StrongDual 𝕜 Y) y =
      ψ (Submodule.Quotient.mk y) := by
  simp [quotientStrongDualEquivAnnihilator, dualMap]

@[simp]
theorem quotientStrongDualEquivAnnihilator_symm_apply_mk (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)] (y' : strongDualAnnihilator 𝕜 Z) (y : Y) :
    (quotientStrongDualEquivAnnihilator 𝕜 Z).symm y' (Submodule.Quotient.mk y) = y'.1 y := by
  rw [quotientStrongDualEquivAnnihilator]
  rfl

/-- The adjoint `π* : (Y / Z)* →L[𝕜] Y*` of the quotient map `π : Y →L[𝕜] Y / Z` is an
isometry (`main.tex` line 180). -/
theorem isometry_dualMap_mkQL (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)] :
    Isometry (dualMap (Submodule.mkQL Z)) :=
  AddMonoidHomClass.isometry_of_norm _ fun ψ ↦
    (quotientStrongDualEquivAnnihilator 𝕜 Z).norm_map ψ

/-- The range of the adjoint `π* : (Y / Z)* →L[𝕜] Y*` is `Z⊥` (`main.tex` line 180). -/
theorem range_dualMap_mkQL (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)] :
    Set.range (dualMap (Submodule.mkQL Z)) =
      (strongDualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 Y)) := by
  ext y'
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact (quotientStrongDualEquivAnnihilator 𝕜 Z ψ).2
  · intro hy'
    refine ⟨(quotientStrongDualEquivAnnihilator 𝕜 Z).symm ⟨y', hy'⟩, ?_⟩
    exact congrArg Subtype.val
      ((quotientStrongDualEquivAnnihilator 𝕜 Z).apply_symm_apply ⟨y', hy'⟩)

/-- For any `η ∈ Y**` and closed subspace `Z ⊆ Y`, the distance `d(η, Z⊥⊥)` equals the norm
`‖π**(η)‖` in `(Y / Z)**` (cf. `main.tex` line 168). -/
theorem infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)] (η : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    Metric.infDist η (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      ‖biadjoint (Submodule.mkQL Z) η‖ := by
  have hne : (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))).Nonempty :=
    ⟨0, (bidualAnnihilator 𝕜 Z).zero_mem⟩
  apply le_antisymm
  · let e := quotientStrongDualEquivAnnihilator 𝕜 Z
    let φ₀ : strongDualAnnihilator 𝕜 Z →ₗ[𝕜] 𝕜 :=
      { toFun := fun y' ↦ η y'.1
        map_add' := fun a b ↦ map_add η a.1 b.1
        map_smul' := fun c a ↦ map_smul η c a.1 }
    have hφ₀_bound : ∀ y' : strongDualAnnihilator 𝕜 Z,
        ‖φ₀ y'‖ ≤ ‖biadjoint (Submodule.mkQL Z) η‖ * ‖y'‖ := by
      intro y'
      have hψ : e (e.symm y') = y' := e.apply_symm_apply y'
      have heq : φ₀ y' = biadjoint (Submodule.mkQL Z) η (e.symm y') := by
        rw [← hψ]
        rfl
      rw [heq, ← e.symm.norm_map]
      exact (biadjoint (Submodule.mkQL Z) η).le_opNorm (e.symm y')
    let φ₀_cont : strongDualAnnihilator 𝕜 Z →L[𝕜] 𝕜 :=
      φ₀.mkContinuous ‖biadjoint (Submodule.mkQL Z) η‖ hφ₀_bound
    obtain ⟨φ, hφ_ext, hφ_norm⟩ :=
      exists_extension_norm_eq (strongDualAnnihilator 𝕜 Z) φ₀_cont
    have hφ₀_norm_le : ‖φ₀_cont‖ ≤ ‖biadjoint (Submodule.mkQL Z) η‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    have hmem : η - φ ∈ bidualAnnihilator 𝕜 Z := by
      intro y' hy'
      simp only [sub_apply, sub_eq_zero]
      exact (hφ_ext ⟨y', hy'⟩).symm
    calc
      Metric.infDist η (bidualAnnihilator 𝕜 Z : Set _) ≤ dist η (η - φ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = ‖φ‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ = ‖φ₀_cont‖ := hφ_norm
      _ ≤ ‖biadjoint (Submodule.mkQL Z) η‖ := hφ₀_norm_le
  · refine ContinuousLinearMap.opNorm_le_bound _ Metric.infDist_nonneg fun ψ ↦ ?_
    by_cases hψ_norm : ‖ψ‖ = 0
    · have hψ0 : ψ = 0 := by
        ext q
        have hle : ‖ψ q‖ ≤ 0 := by
          calc
            ‖ψ q‖ ≤ ‖ψ‖ * ‖q‖ := ψ.le_opNorm q
            _ = 0 := by simp [hψ_norm]
        simpa using hle
      simp [hψ0]
    have hψ_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ_norm)
    rw [← div_le_iff₀ hψ_pos]
    refine (Metric.le_infDist hne).mpr fun ζ hζ ↦ ?_
    rw [div_le_iff₀ hψ_pos]
    have hy'_mem : dualMap (Submodule.mkQL Z) ψ ∈ strongDualAnnihilator 𝕜 Z := by
      intro z hz
      simp [Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero Z).mpr hz]
    have hζ_zero : ζ (dualMap (Submodule.mkQL Z) ψ) = 0 := hζ _ hy'_mem
    calc
      ‖biadjoint (Submodule.mkQL Z) η ψ‖ =
          ‖(η - ζ) (dualMap (Submodule.mkQL Z) ψ)‖ := by
        simp [hζ_zero]
      _ ≤ ‖η - ζ‖ * ‖dualMap (Submodule.mkQL Z) ψ‖ := (η - ζ).le_opNorm _
      _ ≤ ‖η - ζ‖ * (‖ψ‖ * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ψ) zero_le_one)
          fun y ↦ ?_
        calc
          ‖ψ (Submodule.mkQL Z y)‖ ≤ ‖ψ‖ * ‖Submodule.mkQL Z y‖ := ψ.le_opNorm _
          _ ≤ ‖ψ‖ * (‖y‖ * 1) := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left
              (Submodule.Quotient.norm_mk_le Z y) (norm_nonneg ψ)
          _ = ‖ψ‖ * 1 * ‖y‖ := by ring
      _ = dist η ζ * ‖ψ‖ := by rw [mul_one, dist_eq_norm]

/-- For every `y ∈ Y` and closed subspace `Z ⊆ Y`, `d(y, Z) = d(J_Y y, Z⊥⊥)` (`main.tex`
line 81). -/
theorem infDist_inclusionInDoubleDual_bidualAnnihilator (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)] (y : Y) :
    Metric.infDist (NormedSpace.inclusionInDoubleDual 𝕜 Y y)
        (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) =
      Metric.infDist y (Z : Set Y) := by
  have hnorm :
      ‖NormedSpace.inclusionInDoubleDual 𝕜 (Y ⧸ Z) (Submodule.mkQL Z y)‖ =
        ‖Submodule.mkQL Z y‖ :=
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := Y ⧸ Z)).norm_map (Submodule.mkQL Z y)
  rw [infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL, biadjoint_inclusionInDoubleDual, hnorm]
  simp only [Submodule.mkQL_apply, Submodule.mkQ_apply]
  have hne : (Z : Set Y).Nonempty := ⟨0, Z.zero_mem⟩
  apply le_antisymm
  · refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
    have hq : (Submodule.Quotient.mk y : Y ⧸ Z) = Submodule.Quotient.mk (y - z) := by
      rw [Submodule.Quotient.eq Z]
      simpa using neg_mem hz
    rw [hq, dist_eq_norm]
    exact Submodule.Quotient.norm_mk_le Z (y - z)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨w, hw_eq, hw_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk y : Y ⧸ Z) hε
    have hyw : y - w ∈ (Z : Set Y) := by
      rw [SetLike.mem_coe, ← Submodule.Quotient.eq Z]
      exact hw_eq.symm
    calc
      Metric.infDist y (Z : Set Y) ≤ dist y (y - w) := Metric.infDist_le_dist_of_mem hyw
      _ = ‖w‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ ≤ ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε := hw_lt.le

/-- If `Z ⊆ Y` is a closed subspace and `T ∈ 𝒦(X, Z)` is a compact operator with range in `Z`,
then `T**(Λ)` lies in the canonical image of `Z` inside `Y**` (`main.tex` line 81). -/
theorem biadjoint_mem_inclusionInDoubleDual_image_of_compactRangeSubmodule
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)] {T : X →L[𝕜] Y}
    (hT : T ∈ compactRangeSubmodule 𝕜 (X := X) Z)
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ∃ z ∈ Z, NormedSpace.inclusionInDoubleDual 𝕜 Y z = biadjoint T Λ := by
  let q : Y →L[𝕜] SeparationQuotient Y := SeparationQuotient.mkCLM 𝕜 Y
  have hqT : IsCompactOperator (q.comp T) := hT.2.clm_comp q
  obtain ⟨y₀, hy₀⟩ :=
    biadjoint_mem_range_inclusionInDoubleDual_of_isCompactOperator 𝕜 hqT Λ
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y₀
  have hy_eq : NormedSpace.inclusionInDoubleDual 𝕜 Y y = biadjoint T Λ := by
    ext y'
    let y'q : StrongDual 𝕜 (SeparationQuotient Y) :=
      SeparationQuotient.liftCLM y' fun _ _ hab ↦ (hab.map y'.continuous).eq
    have hy'_comp : y'q.comp q = y' := by
      ext z
      rfl
    calc
      NormedSpace.inclusionInDoubleDual 𝕜 Y y y' = y' y := rfl
      _ = y'q (SeparationQuotient.mk y) := rfl
      _ = NormedSpace.inclusionInDoubleDual 𝕜 (SeparationQuotient Y)
            (SeparationQuotient.mk y) y'q := rfl
      _ = biadjoint (q.comp T) Λ y'q := by rw [hy₀]
      _ = Λ (dualMap (q.comp T) y'q) := rfl
      _ = Λ (dualMap T (y'q.comp q)) := rfl
      _ = biadjoint T Λ y' := by rw [hy'_comp]; rfl
  have hy_bidual : NormedSpace.inclusionInDoubleDual 𝕜 Y y ∈ bidualAnnihilator 𝕜 Z := by
    rw [hy_eq]
    exact biadjoint_mem_bidualAnnihilator 𝕜 hT.1 Λ
  have hinf_bidual :
      Metric.infDist (NormedSpace.inclusionInDoubleDual 𝕜 Y y)
        (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) = 0 :=
    Metric.infDist_zero_of_mem hy_bidual
  have hinf_y : Metric.infDist y (Z : Set Y) = 0 := by
    rwa [infDist_inclusionInDoubleDual_bidualAnnihilator] at hinf_bidual
  have hy_mem : y ∈ Z :=
    ((‹IsClosed (Z : Set Y)›).mem_iff_infDist_zero ⟨0, Z.zero_mem⟩).mpr hinf_y
  exact ⟨y, hy_mem, hy_eq⟩

private noncomputable def dualLinearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) : StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 E where
  toFun f := f.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun g := g.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv f := by ext y; simp
  right_inv g := by ext x; simp
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  norm_map' f := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound
        (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (norm_nonneg f) fun x ↦ ?_
      simpa [e.norm_map x] using f.le_opNorm (e x)
    · refine ContinuousLinearMap.opNorm_le_bound f
        (norm_nonneg (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) fun y ↦ ?_
      have hle :=
        (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm y)
      simpa [e.symm.norm_map y] using hle

private noncomputable def bidualAnnihilatorCongr (Z : Submodule 𝕜 Y) :
    strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z) ≃ₗᵢ[𝕜] bidualAnnihilator 𝕜 Z where
  toFun x := ⟨x.1, (mem_bidualAnnihilator_iff 𝕜).mpr ((mem_strongDualAnnihilator_iff 𝕜).mp x.2)⟩
  invFun x := ⟨x.1, (mem_strongDualAnnihilator_iff 𝕜).mpr ((mem_bidualAnnihilator_iff 𝕜).mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private noncomputable def quotIsometryEquivOfEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p p' : Submodule 𝕜 E) (h : p = p') :
    (E ⧸ p) ≃ₗᵢ[𝕜] (E ⧸ p') :=
  { p.quotEquivOfEq p' h with
    norm_map' := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [Submodule.quotEquivOfEq_mk]
      subst h
      rfl }

/-- The canonical isometric isomorphism `Y* / Z⊥ ≃ₗᵢ[𝕜] Z*` induced by restriction to `Z` and
Hahn–Banach norm-preserving extension (`main.tex` line 172; the quotient is normed via
`isClosed_strongDualAnnihilator`). -/
noncomputable def strongDualQuotientAnnihilatorEquiv (Z : Submodule 𝕜 Y) :
    (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) ≃ₗᵢ[𝕜] StrongDual 𝕜 Z where
  toFun :=
    (strongDualAnnihilator 𝕜 Z).liftQ (dualMap Z.subtypeL).toLinearMap fun y' hy' ↦ by
      change dualMap Z.subtypeL y' = 0
      ext z
      exact hy' z.1 z.2
  invFun z' := Submodule.Quotient.mk (Classical.choose (exists_extension_norm_eq Z z'))
  left_inv q := by
    rcases q with ⟨y'⟩
    refine (Submodule.Quotient.eq _).mpr fun z hz ↦ ?_
    have hext := (Classical.choose_spec (exists_extension_norm_eq Z (dualMap Z.subtypeL y'))).1
    exact sub_eq_zero.mpr (hext ⟨z, hz⟩)
  right_inv z' := by
    ext z
    exact (Classical.choose_spec (exists_extension_norm_eq Z z')).1 z
  map_add' q₁ q₂ := by
    rcases q₁ with ⟨y₁'⟩
    rcases q₂ with ⟨y₂'⟩
    ext z
    rfl
  map_smul' c q := by
    rcases q with ⟨y'⟩
    ext z
    rfl
  norm_map' q := by
    rcases q with ⟨y'⟩
    change ‖dualMap Z.subtypeL y'‖ =
      ‖(Submodule.Quotient.mk y' : StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)‖
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨w', hw'_eq, hw'_lt⟩ :=
        Submodule.Quotient.norm_mk_lt
          (Submodule.Quotient.mk y' : StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) hε
      have hdiff : w' - y' ∈ strongDualAnnihilator 𝕜 Z := (Submodule.Quotient.eq _).mp hw'_eq
      have hrestr : dualMap Z.subtypeL y' = dualMap Z.subtypeL w' := by
        ext z
        have h0 : w' z.1 - y' z.1 = 0 := hdiff z.1 z.2
        exact (sub_eq_zero.mp h0).symm
      rw [hrestr]
      have hle : ‖dualMap Z.subtypeL w'‖ ≤ ‖w'‖ := by
        refine ContinuousLinearMap.opNorm_le_bound (dualMap Z.subtypeL w') (norm_nonneg w')
          fun z ↦ ?_
        simpa using w'.le_opNorm (z : Y)
      exact hle.trans hw'_lt.le
    · obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq Z (dualMap Z.subtypeL y')
      have hmem : y' - g ∈ strongDualAnnihilator 𝕜 Z := by
        intro z hz
        simp [hg_ext ⟨z, hz⟩]
      have hmk : (Submodule.Quotient.mk y' : StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) =
          Submodule.Quotient.mk g := (Submodule.Quotient.eq _).mpr hmem
      rw [hmk, ← hg_norm]
      exact Submodule.Quotient.norm_mk_le (strongDualAnnihilator 𝕜 Z) g

@[simp]
theorem strongDualQuotientAnnihilatorEquiv_apply_mk (Z : Submodule 𝕜 Y)
    (y' : StrongDual 𝕜 Y) (z : Z) :
    strongDualQuotientAnnihilatorEquiv 𝕜 Z (Submodule.Quotient.mk y') z = y' z := by
  rw [strongDualQuotientAnnihilatorEquiv]
  rfl

@[simp]
theorem strongDualQuotientAnnihilatorEquiv_symm_apply (Z : Submodule 𝕜 Y)
    (y' : StrongDual 𝕜 Y) :
    (strongDualQuotientAnnihilatorEquiv 𝕜 Z).symm (dualMap Z.subtypeL y') =
      Submodule.Quotient.mk y' := by
  apply (strongDualQuotientAnnihilatorEquiv 𝕜 Z).injective
  ext z
  simp

/-- The canonical isometric identification `Z** ≃ₗᵢ[𝕜] Z⊥⊥` for a subspace `Z ⊆ Y`
(`main.tex` line 81). -/
noncomputable def bidualSubmoduleEquivBidualAnnihilator (Z : Submodule 𝕜 Y) :
    StrongDual 𝕜 (StrongDual 𝕜 Z) ≃ₗᵢ[𝕜] bidualAnnihilator 𝕜 Z :=
  let _ : IsClosed (strongDualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 Y)) :=
    isClosed_strongDualAnnihilator 𝕜 Z
  ((dualLinearIsometryEquiv 𝕜 (strongDualQuotientAnnihilatorEquiv 𝕜 Z)).trans
    (quotientStrongDualEquivAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z))).trans
    (bidualAnnihilatorCongr 𝕜 Z)

@[simp]
theorem bidualSubmoduleEquivBidualAnnihilator_apply_coe (Z : Submodule 𝕜 Y)
    (ζ : StrongDual 𝕜 (StrongDual 𝕜 Z)) (y' : StrongDual 𝕜 Y) :
    (bidualSubmoduleEquivBidualAnnihilator 𝕜 Z ζ : StrongDual 𝕜 (StrongDual 𝕜 Y)) y' =
      biadjoint Z.subtypeL ζ y' := by
  change ζ (strongDualQuotientAnnihilatorEquiv 𝕜 Z (Submodule.Quotient.mk y')) =
    ζ (dualMap Z.subtypeL y')
  congr 1

/-- The canonical isometric identification `(Y / Z)** ≃ₗᵢ[𝕜] Y** / Z⊥⊥` for a closed subspace
`Z ⊆ Y` (`main.tex` line 81). -/
noncomputable def bidualQuotientEquivQuotientBidualAnnihilator (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)] :
    StrongDual 𝕜 (StrongDual 𝕜 (Y ⧸ Z)) ≃ₗᵢ[𝕜]
      (StrongDual 𝕜 (StrongDual 𝕜 Y) ⧸ bidualAnnihilator 𝕜 Z) :=
  ((dualLinearIsometryEquiv 𝕜 (quotientStrongDualEquivAnnihilator 𝕜 Z).symm).trans
    (strongDualQuotientAnnihilatorEquiv 𝕜 (strongDualAnnihilator 𝕜 Z)).symm).trans
    (quotIsometryEquivOfEq 𝕜
      (strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)) (bidualAnnihilator 𝕜 Z) rfl)

@[simp]
theorem bidualQuotientEquivQuotientBidualAnnihilator_symm_apply_mk (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)] (η : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    (bidualQuotientEquivQuotientBidualAnnihilator 𝕜 Z).symm (Submodule.Quotient.mk η) =
      biadjoint (Submodule.mkQL Z) η := by
  ext ψ
  simp only [bidualQuotientEquivQuotientBidualAnnihilator, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm]
  have hq : (quotIsometryEquivOfEq 𝕜
      (strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)) (bidualAnnihilator 𝕜 Z) rfl).symm
      (Submodule.Quotient.mk η) = Submodule.Quotient.mk η := by
    apply (quotIsometryEquivOfEq 𝕜
      (strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)) (bidualAnnihilator 𝕜 Z) rfl).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change Submodule.Quotient.mk η =
      (strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)).quotEquivOfEq
        (bidualAnnihilator 𝕜 Z) rfl (Submodule.Quotient.mk η)
    exact (Submodule.quotEquivOfEq_mk _ _ _ η).symm
  rw [hq]
  change (strongDualQuotientAnnihilatorEquiv 𝕜 (strongDualAnnihilator 𝕜 Z)
      (Submodule.Quotient.mk η)) (quotientStrongDualEquivAnnihilator 𝕜 Z ψ) =
    η (dualMap (Submodule.mkQL Z) ψ)
  rw [strongDualQuotientAnnihilatorEquiv_apply_mk]
  congr 1

end AnnihilatorsAndOperatorSubspaces

end Papers.arxiv_2212_05109
