module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "An approximation problem in
   the space of bounded operators", arXiv:2203.10266, https://arxiv.org/abs/2203.10266. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.Normed.MStructureExtreme
public import PaperLib.Analysis.NormedSpace.MultiSmooth
public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Analysis.Normed.Module.DualitySet

/-!
# Operator-Space Approximation, Bidual Operators, and Smooth Best Approximations

This module establishes the core operator-space definitions and foundational results for the
formalization of Arpita Mal, *An approximation problem in the space of bounded operators*:

- `rangeSubspace`: the canonical subspace of bounded linear operators `X →L[ℝ] Y` mapping into
  a subspace `Z : Submodule ℝ Y`, together with its linear isometry equivalence
  `rangeSubspaceEquiv` with `X →L[ℝ] Z`, closedness preservation, and rank-one membership.
- `bidualOp`: the bidual transpose operator `X^{**} →L[ℝ] Y^{**}` with norm preservation,
  compatibility with canonical double-dual embedding, and double-annihilator range containment.
- `IsBirkhoffOrthogonalSubspace`: Birkhoff--James orthogonality of a vector to a linear subspace,
  its equivalence with metric projection membership and distance attainment (`infDist_sub_of_mem`,
  `infDist_add_of_mem`), James's duality-set and norming-state characterizations, and descent from
  bidual operators.
- `localApproxSup`: the local approximation supremum over the unit sphere, the fundamental
  minimax inequality `localApproxSup_le_infDist_rangeSubspace`, and the introductory
  Birkhoff--James orthogonality observations for norm-attaining operators.
- `extremeEvalSet` and `prop_smooth_bestApprox`: the smooth best-approximation distance formula
  equating global operator distance, local supremum, attained local distance, and extreme-point
  bidual-annihilator evaluation.

## Source correspondence

Read against `main.tex` (`arXiv:2203.10266v1`):
* Introductory notation and `\eqref{eq-inequal}` (`main.tex:85-105`): `rangeSubspace`,
  `rangeSubspaceEquiv`, `isClosed_rangeSubspace`, `bidualOp`, `IsBirkhoffOrthogonalSubspace`,
  `localApproxSup`, `localApproxSup_le_infDist_rangeSubspace`,
  `isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet`,
  `isBirkhoffOrthogonalSubspace_apply_of_infDist_eq`.
* Unlabelled Proposition 2.1 (`main.tex:109-133`): `extremeEvalSet`, `prop_smooth_bestApprox`.

## Formalization Notes

None.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_10266

/-! ### Subspace of `Z`-valued bounded operators -/

section RangeSubspace

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (X) in
/-- The subspace of bounded linear operators `X →L[ℝ] Y` whose range is contained in `Z`. -/
def rangeSubspace (Z : Submodule ℝ Y) : Submodule ℝ (X →L[ℝ] Y) where
  carrier := {A : X →L[ℝ] Y | ∀ x : X, A x ∈ Z}
  add_mem' hA hB x := Z.add_mem (hA x) (hB x)
  zero_mem' _ := Z.zero_mem
  smul_mem' c _ hA x := Z.smul_mem c (hA x)

variable (X) in
/-- Definitional carrier identity for `rangeSubspace`. -/
theorem rangeSubspace_def (Z : Submodule ℝ Y) :
    (rangeSubspace X Z : Set (X →L[ℝ] Y)) = {A : X →L[ℝ] Y | ∀ x : X, A x ∈ Z} := by
  rfl

/-- Membership characterization for `rangeSubspace`. -/
@[simp, grind =]
theorem mem_rangeSubspace_iff {Z : Submodule ℝ Y} {A : X →L[ℝ] Y} :
    A ∈ rangeSubspace X Z ↔ ∀ x : X, A x ∈ Z := by
  rfl

/-- `rangeSubspace` is monotone in the target subspace. -/
theorem rangeSubspace_mono {Z₁ Z₂ : Submodule ℝ Y} (h : Z₁ ≤ Z₂) :
    rangeSubspace X Z₁ ≤ rangeSubspace X Z₂ :=
  fun _ hA x ↦ h (hA x)

/-- Composing a `Z`-valued bounded operator with `Z.subtypeL` lies in `rangeSubspace X Z`. -/
theorem comp_subtypeL_mem_rangeSubspace {Z : Submodule ℝ Y} (B : X →L[ℝ] Z) :
    Z.subtypeL.comp B ∈ rangeSubspace X Z :=
  fun x ↦ (B x).2

private lemma norm_subtypeL_comp {Z : Submodule ℝ Y} (B : X →L[ℝ] Z) :
    ‖Z.subtypeL.comp B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ by
      simpa using B.le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa using (Z.subtypeL.comp B).le_opNorm x

/-- `rangeSubspace X Z` coincides with the range of post-composition by `Z.subtypeL`. -/
theorem rangeSubspace_eq_range_postcomp (Z : Submodule ℝ Y) :
    rangeSubspace X Z =
      LinearMap.range
        ((ContinuousLinearMap.postcomp X Z.subtypeL :
          (X →L[ℝ] Z) →L[ℝ] (X →L[ℝ] Y)).toLinearMap) := by
  ext A
  simp only [mem_rangeSubspace_iff, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.postcomp_apply]
  constructor
  · intro hA
    refine ⟨A.codRestrict Z hA, ?_⟩
    ext x
    rfl
  · rintro ⟨B, rfl⟩ x
    exact (B x).2

variable (X) in
/-- The canonical linear isometry equivalence `(X →L[ℝ] Z) ≃ₗᵢ[ℝ] ↥(rangeSubspace X Z)`
given by post-composition with `Z.subtypeL` and codomain restriction. -/
def rangeSubspaceEquiv (Z : Submodule ℝ Y) : (X →L[ℝ] Z) ≃ₗᵢ[ℝ] ↥(rangeSubspace X Z) where
  toFun B := ⟨Z.subtypeL.comp B, comp_subtypeL_mem_rangeSubspace B⟩
  invFun A := A.1.codRestrict Z A.2
  map_add' B₁ B₂ := by
    ext x
    rfl
  map_smul' c B := by
    ext x
    rfl
  left_inv B := by
    ext x
    rfl
  right_inv A := by
    ext x
    rfl
  norm_map' B := norm_subtypeL_comp B

variable (X) in
/-- Definitional formula for `rangeSubspaceEquiv`. -/
theorem rangeSubspaceEquiv_def (Z : Submodule ℝ Y) (B : X →L[ℝ] Z) :
    rangeSubspaceEquiv X Z B = ⟨Z.subtypeL.comp B, comp_subtypeL_mem_rangeSubspace B⟩ := by
  rfl

/-- Coercion of `rangeSubspaceEquiv X Z B` to `X →L[ℝ] Y`. -/
@[simp, grind =]
theorem coe_rangeSubspaceEquiv_apply {Z : Submodule ℝ Y} (B : X →L[ℝ] Z) :
    (rangeSubspaceEquiv X Z B : X →L[ℝ] Y) = Z.subtypeL.comp B := by
  rfl

/-- Pointwise evaluation of `rangeSubspaceEquiv X Z B`. -/
@[grind =]
theorem rangeSubspaceEquiv_apply_val {Z : Submodule ℝ Y} (B : X →L[ℝ] Z) (x : X) :
    (rangeSubspaceEquiv X Z B : X →L[ℝ] Y) x = (B x : Y) := by
  rfl

/-- Pointwise evaluation of the inverse `(rangeSubspaceEquiv X Z).symm`. -/
@[simp, grind =]
theorem rangeSubspaceEquiv_symm_apply {Z : Submodule ℝ Y}
    (A : ↥(rangeSubspace X Z)) (x : X) :
    ((rangeSubspaceEquiv X Z).symm A x : Y) = A.1 x := by
  rfl

/-- If `Z` is a closed subspace of `Y`, then `rangeSubspace X Z` is closed in `X →L[ℝ] Y`. -/
theorem isClosed_rangeSubspace {Z : Submodule ℝ Y} (hZ : IsClosed (Z : Set Y)) :
    IsClosed (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  have heq :
      (rangeSubspace X Z : Set (X →L[ℝ] Y)) =
        ⋂ x : X, (fun A : X →L[ℝ] Y ↦ A x) ⁻¹' (Z : Set Y) := by
    ext A
    simp
  rw [heq]
  exact isClosed_iInter fun x ↦ hZ.preimage (ContinuousLinearMap.apply ℝ Y x).continuous

/-- Any rank-one operator `xStar.smulRight z` with `z ∈ Z` lies in `rangeSubspace X Z`. -/
theorem smulRight_mem_rangeSubspace {Z : Submodule ℝ Y} (xStar : StrongDual ℝ X)
    {z : Y} (hz : z ∈ Z) :
    xStar.smulRight z ∈ rangeSubspace X Z :=
  fun x ↦ Z.smul_mem (xStar x) hz

end RangeSubspace

/-! ### Canonical bidual operator -/

section BidualOp

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The bidual (double adjoint) operator `X^{**} →L[ℝ] Y^{**}` associated to `T : X →L[ℝ] Y`. -/
noncomputable def bidualOp (T : X →L[ℝ] Y) :
    StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
  ContinuousLinearMap.precomp ℝ
    (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)

/-- Definitional formula for `bidualOp`. -/
theorem bidualOp_def (T : X →L[ℝ] Y) :
    bidualOp T =
      ContinuousLinearMap.precomp ℝ
        (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) := by
  rfl

/-- Evaluation formula for `bidualOp T` on a bidual functional and a dual functional. -/
@[simp, grind =]
theorem bidualOp_apply (T : X →L[ℝ] Y)
    (xStar2 : StrongDual ℝ (StrongDual ℝ X)) (yStar : StrongDual ℝ Y) :
    bidualOp T xStar2 yStar = xStar2 (yStar.comp T) := by
  rfl

/-- Taking the bidual operator preserves the operator norm. -/
@[simp]
theorem norm_bidualOp (T : X →L[ℝ] Y) : ‖bidualOp T‖ = ‖T‖ :=
  ContinuousLinearMap.norm_bidualMap T

/-- `bidualOp` sends the zero operator to zero. -/
@[simp]
theorem bidualOp_zero : bidualOp (0 : X →L[ℝ] Y) = 0 := by
  ext xStar2 yStar
  simp

/-- `bidualOp` commutes with negation. -/
@[simp]
theorem bidualOp_neg (T : X →L[ℝ] Y) : bidualOp (-T) = -bidualOp T := by
  ext xStar2 yStar
  simp

/-- `bidualOp` commutes with addition. -/
@[simp]
theorem bidualOp_add (T S : X →L[ℝ] Y) : bidualOp (T + S) = bidualOp T + bidualOp S := by
  ext xStar2 yStar
  simp [ContinuousLinearMap.comp_add]

/-- `bidualOp` commutes with subtraction. -/
@[simp]
theorem bidualOp_sub (T S : X →L[ℝ] Y) : bidualOp (T - S) = bidualOp T - bidualOp S := by
  ext xStar2 yStar
  simp [ContinuousLinearMap.comp_sub]

/-- `bidualOp` commutes with scalar multiplication. -/
@[simp]
theorem bidualOp_smul (c : ℝ) (T : X →L[ℝ] Y) : bidualOp (c • T) = c • bidualOp T := by
  ext xStar2 yStar
  simp

/-- `bidualOp T` extends `T` along the canonical embeddings into the biduals. -/
@[simp]
theorem bidualOp_inclusionInDoubleDual (T : X →L[ℝ] Y) (x : X) :
    bidualOp T (NormedSpace.inclusionInDoubleDual ℝ X x) =
      NormedSpace.inclusionInDoubleDual ℝ Y (T x) := by
  ext yStar
  rfl

/-- If `A` maps into `Z`, then `bidualOp A` maps into `Z.doubleOrthogonal`. -/
theorem bidualOp_mem_rangeSubspace_doubleOrthogonal {Z : Submodule ℝ Y} {A : X →L[ℝ] Y}
    (hA : A ∈ rangeSubspace X Z) :
    bidualOp A ∈ rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal := by
  have hfac : A = Z.subtypeL.comp (A.codRestrict Z hA) := by
    ext x
    rfl
  intro xStar2
  rw [hfac, bidualOp_def]
  exact ContinuousLinearMap.bidual_range_le_doubleOrthogonal Z (A.codRestrict Z hA) ⟨xStar2, rfl⟩

/-- The distance of `bidualOp T` to `rangeSubspace X^{**} Z^{\perp\perp}` is bounded above by the
distance of `T` to `rangeSubspace X Z`. -/
theorem infDist_bidualOp_rangeSubspace_le (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    Metric.infDist (bidualOp T)
        (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
          Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))) ≤
      Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  refine (Metric.le_infDist ⟨0, (rangeSubspace X Z).zero_mem⟩).mpr fun A hA ↦ ?_
  calc
    Metric.infDist (bidualOp T)
        (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal :
          Set (StrongDual ℝ (StrongDual ℝ X) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)))
        ≤ dist (bidualOp T) (bidualOp A) :=
          Metric.infDist_le_dist_of_mem (bidualOp_mem_rangeSubspace_doubleOrthogonal hA)
    _ = ‖bidualOp (T - A)‖ := by rw [dist_eq_norm, bidualOp_sub]
    _ = dist T A := by rw [norm_bidualOp, dist_eq_norm]

end BidualOp

/-! ### Subspace Birkhoff--James orthogonality and James's theorem -/

section SubspaceOrthogonality

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector `x` in a real seminormed space `E` is **Birkhoff--James orthogonal** to a linear
subspace `W : Submodule ℝ E` if `x` is Birkhoff--James orthogonal to every `w ∈ W`. -/
def IsBirkhoffOrthogonalSubspace (x : E) (W : Submodule ℝ E) : Prop :=
  ∀ w ∈ W, NormedSpace.IsBirkhoffOrthogonal ℝ x w

/-- Definitional identity for `IsBirkhoffOrthogonalSubspace`. -/
theorem isBirkhoffOrthogonalSubspace_def (x : E) (W : Submodule ℝ E) :
    IsBirkhoffOrthogonalSubspace x W =
      ∀ w ∈ W, NormedSpace.IsBirkhoffOrthogonal ℝ x w := by
  rfl

/-- Unfolding characterization of `IsBirkhoffOrthogonalSubspace`. -/
@[simp, grind =]
theorem isBirkhoffOrthogonalSubspace_iff {x : E} {W : Submodule ℝ E} :
    IsBirkhoffOrthogonalSubspace x W ↔
      ∀ w ∈ W, NormedSpace.IsBirkhoffOrthogonal ℝ x w := by
  rfl

/-- The zero vector is Birkhoff--James orthogonal to every subspace. -/
theorem isBirkhoffOrthogonalSubspace_zero_left (W : Submodule ℝ E) :
    IsBirkhoffOrthogonalSubspace (0 : E) W :=
  fun w _ ↦ NormedSpace.isBirkhoffOrthogonal_zero_left w

/-- Subspace Birkhoff--James orthogonality is antitone in the subspace argument. -/
theorem IsBirkhoffOrthogonalSubspace.mono {x : E} {W₁ W₂ : Submodule ℝ E}
    (h : IsBirkhoffOrthogonalSubspace x W₂) (hle : W₁ ≤ W₂) :
    IsBirkhoffOrthogonalSubspace x W₁ :=
  fun w hw ↦ h w (hle hw)

/-- Subspace Birkhoff--James orthogonality is equivalent to `‖x‖ ≤ ‖x - w‖` for all `w ∈ W`. -/
theorem isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le {x : E} {W : Submodule ℝ E} :
    IsBirkhoffOrthogonalSubspace x W ↔ ∀ w ∈ W, ‖x‖ ≤ ‖x - w‖ := by
  constructor
  · intro h w hw
    have h1 := (NormedSpace.isBirkhoffOrthogonal_def.mp (h w hw)) (-1 : ℝ)
    simpa [sub_eq_add_neg] using h1
  · intro h w hw
    refine NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ ?_
    have hmem : -(c • w) ∈ W := W.neg_mem (W.smul_mem c hw)
    simpa [sub_neg_eq_add] using h (-(c • w)) hmem

/-- Subspace Birkhoff--James orthogonality is equivalent to `‖x‖ ≤ ‖x + w‖` for all `w ∈ W`. -/
theorem isBirkhoffOrthogonalSubspace_iff_forall_norm_add_le {x : E} {W : Submodule ℝ E} :
    IsBirkhoffOrthogonalSubspace x W ↔ ∀ w ∈ W, ‖x‖ ≤ ‖x + w‖ := by
  rw [isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le]
  exact ⟨fun h w hw ↦ by simpa [sub_neg_eq_add] using h (-w) (W.neg_mem hw),
    fun h w hw ↦ by simpa [sub_eq_add_neg] using h (-w) (W.neg_mem hw)⟩

/-- Translating a point by an element of a subspace preserves its distance to the subspace. -/
theorem infDist_sub_of_mem {W : Submodule ℝ E} (x : E) {w : E} (hw : w ∈ W) :
    Metric.infDist (x - w) (W : Set E) = Metric.infDist x (W : Set E) := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun u hu ↦ ?_
    calc
      Metric.infDist (x - w) (W : Set E) ≤ dist (x - w) (u - w) :=
        Metric.infDist_le_dist_of_mem (W.sub_mem hu hw)
      _ = dist x u := by rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  · refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun u hu ↦ ?_
    calc
      Metric.infDist x (W : Set E) ≤ dist x (u + w) :=
        Metric.infDist_le_dist_of_mem (W.add_mem hu hw)
      _ = dist (x - w) u := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel

/-- Adding an element of a subspace preserves the distance to the subspace. -/
theorem infDist_add_of_mem {W : Submodule ℝ E} (x : E) {w : E} (hw : w ∈ W) :
    Metric.infDist (x + w) (W : Set E) = Metric.infDist x (W : Set E) := by
  simpa [sub_neg_eq_add] using infDist_sub_of_mem x (W.neg_mem hw)

/-- Best approximation characterization via subspace Birkhoff--James orthogonality:
for `w₀ ∈ W`, `w₀` is a best approximation to `x` from `W` iff `x - w₀ ⊥_B W`. -/
theorem mem_metricProjSet_iff_sub_isBirkhoffOrthogonalSubspace {W : Submodule ℝ E}
    {x w₀ : E} (hw₀ : w₀ ∈ W) :
    w₀ ∈ NormedSpace.metricProjSet (W : Set E) x ↔
      IsBirkhoffOrthogonalSubspace (x - w₀) W := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, W.zero_mem⟩,
    isBirkhoffOrthogonalSubspace_iff_forall_norm_sub_le]
  refine ⟨fun ⟨_, hmin⟩ w hw ↦ ?_, fun h ↦ ⟨hw₀, fun w hw ↦ ?_⟩⟩
  · have hstep := hmin (w₀ + w) (W.add_mem hw₀ hw)
    rwa [sub_add_eq_sub_sub] at hstep
  · have hstep := h (w - w₀) (W.sub_mem hw hw₀)
    have hsub : x - w₀ - (w - w₀) = x - w := by abel
    rwa [hsub] at hstep

/-- Zero is a best approximation to `x` from `W` iff `x ⊥_B W`. -/
theorem zero_mem_metricProjSet_iff_isBirkhoffOrthogonalSubspace {W : Submodule ℝ E} {x : E} :
    (0 : E) ∈ NormedSpace.metricProjSet (W : Set E) x ↔
      IsBirkhoffOrthogonalSubspace x W := by
  simpa using mem_metricProjSet_iff_sub_isBirkhoffOrthogonalSubspace (W := W) (x := x) W.zero_mem

/-- The distance from `x` to `W` equals `‖x‖` iff `x ⊥_B W`. -/
theorem infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace {W : Submodule ℝ E} {x : E} :
    Metric.infDist x (W : Set E) = ‖x‖ ↔ IsBirkhoffOrthogonalSubspace x W := by
  rw [← zero_mem_metricProjSet_iff_isBirkhoffOrthogonalSubspace,
    NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist]
  simp [eq_comm]

/-- James's subspace orthogonality theorem in duality-set form: `x ⊥_B W` iff there exists a
functional in `TauCeti.dualitySet ℝ x` vanishing on `W`. -/
theorem isBirkhoffOrthogonalSubspace_iff_exists_dualitySet {W : Submodule ℝ E} {x : E} :
    IsBirkhoffOrthogonalSubspace x W ↔
      ∃ f ∈ TauCeti.dualitySet ℝ x, ∀ w ∈ W, f w = 0 := by
  rw [← zero_mem_metricProjSet_iff_isBirkhoffOrthogonalSubspace,
    Submodule.mem_metricProjSet_iff_exists_dualitySet W x W.zero_mem, sub_zero]

/-- If `bidualOp T` is Birkhoff--James orthogonal to `rangeSubspace X^{**} Z^{\perp\perp}`, then
`T` is Birkhoff--James orthogonal to `rangeSubspace X Z`. -/
theorem isBirkhoffOrthogonalSubspace_of_bidualOp
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} {Z : Submodule ℝ Y}
    (h : IsBirkhoffOrthogonalSubspace (bidualOp T)
      (rangeSubspace (StrongDual ℝ (StrongDual ℝ X)) Z.doubleOrthogonal)) :
    IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z) := by
  intro A hA
  refine NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ ?_
  have hstep :=
    (NormedSpace.isBirkhoffOrthogonal_def.mp
      (h (bidualOp A) (bidualOp_mem_rangeSubspace_doubleOrthogonal hA))) c
  rw [← bidualOp_smul, ← bidualOp_add, norm_bidualOp, norm_bidualOp] at hstep
  exact hstep

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- James's subspace orthogonality theorem in norming-state form: for nonzero `x`, `x ⊥_B W` iff
there exists a unit-norm supporting functional `f ∈ normingStates ℝ E x` vanishing on `W`. -/
theorem isBirkhoffOrthogonalSubspace_iff_exists_normingState {W : Submodule ℝ E} {x : E}
    (hx : x ≠ 0) :
    IsBirkhoffOrthogonalSubspace x W ↔
      ∃ f ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ E x, ∀ w ∈ W, f w = 0 := by
  rw [isBirkhoffOrthogonalSubspace_iff_exists_dualitySet]
  constructor
  · rintro ⟨f, hf, hW⟩
    refine ⟨‖x‖⁻¹ • f,
      (NormedSpace.inv_norm_smul_mem_normingStates_iff_mem_dualitySet hx).mpr hf,
      fun w hw ↦ ?_⟩
    simp [hW w hw]
  · rintro ⟨g, hg, hW⟩
    refine ⟨‖x‖ • g,
      (NormedSpace.smul_mem_dualitySet_iff_mem_normingStates hx).mpr hg,
      fun w hw ↦ ?_⟩
    simp [hW w hw]

/-- James's subspace orthogonality theorem formulated with the annihilator
`W.orthogonalBilin (topDualPairing ℝ E).flip`. -/
theorem isBirkhoffOrthogonalSubspace_iff_exists_normingState_mem_orthogonalBilin
    {W : Submodule ℝ E} {x : E} (hx : x ≠ 0) :
    IsBirkhoffOrthogonalSubspace x W ↔
      ∃ f ∈ PaperLib.BishopPhelpsBollobas.normingStates ℝ E x,
        f ∈ W.orthogonalBilin (topDualPairing ℝ E).flip := by
  rw [isBirkhoffOrthogonalSubspace_iff_exists_normingState hx]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_orthogonalBilin]
  rfl

end Normed

end SubspaceOrthogonality

/-! ### Local approximation supremum and the fundamental inequality -/

section LocalApprox

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The local approximation supremum of `T : X →L[ℝ] Y` relative to `Z : Submodule ℝ Y`,
defined as the supremum of `Metric.infDist (T x) Z` over unit vectors `x ∈ Metric.sphere 0 1`. -/
noncomputable def localApproxSup (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) : ℝ :=
  ⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.1) (Z : Set Y)

/-- Definitional formula for `localApproxSup`. -/
theorem localApproxSup_def (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    localApproxSup T Z =
      ⨆ x : Metric.sphere (0 : X) 1, Metric.infDist (T x.1) (Z : Set Y) := by
  rfl

/-- For any unit vector `x` and any `A ∈ rangeSubspace X Z`, `d(Tx, Z) ≤ ‖T - A‖`. -/
theorem infDist_apply_le_norm_sub {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {x : X}
    (hx : ‖x‖ = 1) {A : X →L[ℝ] Y} (hA : A ∈ rangeSubspace X Z) :
    Metric.infDist (T x) (Z : Set Y) ≤ ‖T - A‖ := by
  calc
    Metric.infDist (T x) (Z : Set Y) ≤ dist (T x) (A x) :=
      Metric.infDist_le_dist_of_mem (hA x)
    _ = ‖(T - A) x‖ := by rw [dist_eq_norm, sub_apply]
    _ ≤ ‖T - A‖ * ‖x‖ := (T - A).le_opNorm x
    _ = ‖T - A‖ := by rw [hx, mul_one]

/-- The family of local distances over the unit sphere is bounded above by `‖T‖`. -/
theorem bddAbove_range_infDist_sphere (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    BddAbove (Set.range fun x : Metric.sphere (0 : X) 1 ↦
      Metric.infDist (T x.1) (Z : Set Y)) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa using infDist_apply_le_norm_sub (T := T) (mem_sphere_zero_iff_norm.mp x.2)
    (rangeSubspace X Z).zero_mem

/-- The image of the unit sphere under `x ↦ d(Tx, Z)` is bounded above. -/
theorem bddAbove_image_infDist_sphere (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    BddAbove ((fun x : X ↦ Metric.infDist (T x) (Z : Set Y)) '' Metric.sphere (0 : X) 1) := by
  rw [Set.image_eq_range]
  exact bddAbove_range_infDist_sphere T Z

/-- Equivalence between `localApproxSup T Z` and the `sSup` of the image of the unit sphere. -/
theorem localApproxSup_eq_sSup (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    localApproxSup T Z =
      sSup ((fun x : X ↦ Metric.infDist (T x) (Z : Set Y)) '' Metric.sphere (0 : X) 1) := by
  rw [localApproxSup_def, iSup, Set.image_eq_range]

/-- The local approximation supremum is always nonnegative. -/
theorem localApproxSup_nonneg (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    0 ≤ localApproxSup T Z := by
  by_cases hne : (Metric.sphere (0 : X) 1).Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact Metric.infDist_nonneg.trans
      (le_ciSup (bddAbove_range_infDist_sphere T Z) ⟨x, hx⟩)
  · have hEmpty : IsEmpty (Metric.sphere (0 : X) 1) :=
      ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩
    rw [localApproxSup_def, Real.iSup_of_isEmpty]

/-- Every local distance on the unit sphere is bounded above by `localApproxSup T Z`. -/
theorem infDist_apply_le_localApproxSup {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {x : X}
    (hx : ‖x‖ = 1) :
    Metric.infDist (T x) (Z : Set Y) ≤ localApproxSup T Z :=
  le_ciSup (bddAbove_range_infDist_sphere T Z) ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩

/-- For every `A ∈ rangeSubspace X Z`, `localApproxSup T Z ≤ ‖T - A‖`. -/
theorem localApproxSup_le_norm_sub {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {A : X →L[ℝ] Y}
    (hA : A ∈ rangeSubspace X Z) :
    localApproxSup T Z ≤ ‖T - A‖ :=
  Real.iSup_le (fun x ↦ infDist_apply_le_norm_sub (mem_sphere_zero_iff_norm.mp x.2) hA)
    (norm_nonneg (T - A))

/-- Fundamental minimax inequality: the local approximation supremum never exceeds the global
operator distance to `rangeSubspace X Z`. -/
theorem localApproxSup_le_infDist_rangeSubspace (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    localApproxSup T Z ≤ Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  refine (Metric.le_infDist ⟨0, (rangeSubspace X Z).zero_mem⟩).mpr fun A hA ↦ ?_
  rw [dist_eq_norm]
  exact localApproxSup_le_norm_sub hA

/-- If `T` attains its norm at `x₀` and `T x₀ ⊥_B Z`, then `T ⊥_B rangeSubspace X Z`. -/
theorem isBirkhoffOrthogonalSubspace_rangeSubspace_of_mem_normAttainmentSet
    {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {x₀ : X}
    (hx₀ : x₀ ∈ T.normAttainmentSet)
    (hperp : IsBirkhoffOrthogonalSubspace (T x₀) Z) :
    IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z) := by
  obtain ⟨hx₀_norm, hTx₀_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hx₀
  intro A hA
  refine NormedSpace.isBirkhoffOrthogonal_def.mpr fun c ↦ ?_
  calc
    ‖T‖ = ‖T x₀‖ := hTx₀_norm.symm
    _ ≤ ‖T x₀ + c • A x₀‖ :=
      (NormedSpace.isBirkhoffOrthogonal_def.mp (hperp (A x₀) (hA x₀))) c
    _ = ‖(T + c • A) x₀‖ := by simp
    _ ≤ ‖T + c • A‖ * ‖x₀‖ := (T + c • A).le_opNorm x₀
    _ = ‖T + c • A‖ := by rw [hx₀_norm, mul_one]

/-- Conversely, if `T ⊥_B rangeSubspace X Z` and the global distance equals `d(T x₀, Z)` for a
unit vector `x₀`, then `T x₀ ⊥_B Z` and `x₀ ∈ T.normAttainmentSet`. -/
theorem isBirkhoffOrthogonalSubspace_apply_of_infDist_eq
    {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    (heq : Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) =
      Metric.infDist (T x₀) (Z : Set Y))
    (hperp : IsBirkhoffOrthogonalSubspace T (rangeSubspace X Z)) :
    IsBirkhoffOrthogonalSubspace (T x₀) Z ∧ x₀ ∈ T.normAttainmentSet := by
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hT_dist : Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = ‖T‖ :=
    infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hperp
  have hle₁ : Metric.infDist (T x₀) (Z : Set Y) ≤ ‖T x₀‖ := by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := T x₀) Z.zero_mem
  have hle₂ : ‖T x₀‖ ≤ ‖T‖ := by
    simpa [hx₀_norm, mul_one] using T.le_opNorm x₀
  have hnorm_eq : ‖T x₀‖ = ‖T‖ := le_antisymm hle₂ (by linarith)
  have hinf_eq : Metric.infDist (T x₀) (Z : Set Y) = ‖T x₀‖ := by linarith
  exact ⟨infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mp hinf_eq,
    (ContinuousLinearMap.mem_normAttainmentSet_iff T).mpr ⟨hx₀_norm, hnorm_eq⟩⟩

end LocalApprox

/-! ### Extreme evaluations and the smooth best-approximation proposition -/

section SmoothBestApprox

section ExtremeSet

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The set of real evaluations `yStar (T x)` as `x` ranges over extreme points of the closed
unit ball of `X` and `yStar` ranges over extreme points of the closed unit ball of `Y^*` lying
in the annihilator of `Z`. -/
def extremeEvalSet (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) : Set ℝ :=
  {r : ℝ | ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
    ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ∩
      (Z.orthogonalBilin (topDualPairing ℝ Y).flip : Set (StrongDual ℝ Y)),
    r = yStar (T x)}

/-- Definitional formula for `extremeEvalSet`. -/
theorem extremeEvalSet_def (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    extremeEvalSet T Z =
      {r : ℝ | ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ∩
          (Z.orthogonalBilin (topDualPairing ℝ Y).flip : Set (StrongDual ℝ Y)),
        r = yStar (T x)} := by
  rfl

/-- Membership characterization for `extremeEvalSet`. -/
@[simp, grind =]
theorem mem_extremeEvalSet_iff {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {r : ℝ} :
    r ∈ extremeEvalSet T Z ↔
      ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
        ∃ yStar ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ∩
          (Z.orthogonalBilin (topDualPairing ℝ Y).flip : Set (StrongDual ℝ Y)),
        r = yStar (T x) := by
  rfl

/-- Every value in `extremeEvalSet T Z` is bounded above by `‖T - A‖` for every
`A ∈ rangeSubspace X Z`. -/
theorem extremeEvalSet_le_norm_sub {T : X →L[ℝ] Y} {Z : Submodule ℝ Y} {r : ℝ}
    (hr : r ∈ extremeEvalSet T Z) {A : X →L[ℝ] Y} (hA : A ∈ rangeSubspace X Z) :
    r ≤ ‖T - A‖ := by
  obtain ⟨x, hx, yStar, ⟨hyStar_ext, hyStar_ann⟩, rfl⟩ := hr
  have hx_le : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hyStar_le : ‖yStar‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hyStar_ext.1
  have hAx : yStar (A x) = 0 :=
    (Submodule.mem_orthogonalBilin.mp hyStar_ann) (A x) (hA x)
  calc
    yStar (T x) = yStar (T x - A x) := by rw [map_sub, hAx, sub_zero]
    _ = yStar ((T - A) x) := by rw [sub_apply]
    _ ≤ |yStar ((T - A) x)| := le_abs_self _
    _ = ‖yStar ((T - A) x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖yStar‖ * ‖(T - A) x‖ := yStar.le_opNorm _
    _ ≤ 1 * ‖(T - A) x‖ := mul_le_mul_of_nonneg_right hyStar_le (norm_nonneg _)
    _ = ‖(T - A) x‖ := one_mul _
    _ ≤ ‖T - A‖ * ‖x‖ := (T - A).le_opNorm x
    _ ≤ ‖T - A‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
    _ = ‖T - A‖ := mul_one _

/-- The set `extremeEvalSet T Z` is bounded above by `‖T‖`. -/
theorem bddAbove_extremeEvalSet (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    BddAbove (extremeEvalSet T Z) :=
  ⟨‖T‖, fun _ hr ↦ by simpa using extremeEvalSet_le_norm_sub hr (rangeSubspace X Z).zero_mem⟩

/-- The supremum of `extremeEvalSet T Z` never exceeds the operator distance to
`rangeSubspace X Z`. -/
theorem sSup_extremeEvalSet_le_infDist_rangeSubspace (T : X →L[ℝ] Y) (Z : Submodule ℝ Y) :
    sSup (extremeEvalSet T Z) ≤ Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
  refine Real.sSup_le (fun r hr ↦ ?_) Metric.infDist_nonneg
  refine (Metric.le_infDist ⟨0, (rangeSubspace X Z).zero_mem⟩).mpr fun A hA ↦ ?_
  rw [dist_eq_norm]
  exact extremeEvalSet_le_norm_sub hr hA

end ExtremeSet

section PropSmooth

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth best-approximation distance formula: if `S` is a best approximation to `T` from
`rangeSubspace X Z` such that `T - S` is a smooth point attaining its norm, then there exist
extreme points `x₀` of the closed unit ball of `X` and `y₀Star` of the closed unit ball of `Y^*`
in the annihilator of `Z` witnessing the common value of the global operator distance, the local
approximation supremum, `d(T x₀, Z)`, the extreme evaluation supremum, and `y₀Star (T x₀)`. -/
theorem prop_smooth_bestApprox {Z : Submodule ℝ Y} {T S : X →L[ℝ] Y}
    (hS : S ∈ NormedSpace.metricProjSet (rangeSubspace X Z : Set (X →L[ℝ] Y)) T)
    (hsmooth : NormedSpace.IsSmoothPoint (T - S))
    (hne : (T - S).normAttainmentSet.Nonempty) :
    ∃ x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      ∃ y₀Star ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ∩
        (Z.orthogonalBilin (topDualPairing ℝ Y).flip : Set (StrongDual ℝ Y)),
      Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z ∧
      localApproxSup T Z = Metric.infDist (T x₀) (Z : Set Y) ∧
      Metric.infDist (T x₀) (Z : Set Y) = sSup (extremeEvalSet T Z) ∧
      sSup (extremeEvalSet T Z) = y₀Star (T x₀) := by
  have hS_mem : S ∈ rangeSubspace X Z := (NormedSpace.mem_metricProjSet_iff.mp hS).1
  have hT₀_norm_dist : ‖T - S‖ = Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) :=
    (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hS).2
  have hT₀_perp : IsBirkhoffOrthogonalSubspace (T - S) (rangeSubspace X Z) :=
    (mem_metricProjSet_iff_sub_isBirkhoffOrthogonalSubspace hS_mem).mp hS
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_norm : ‖x₀‖ = 1 := ((ContinuousLinearMap.mem_normAttainmentSet_iff (T - S)).mp hx₀).1
  have hT₀x₀_norm : ‖(T - S) x₀‖ = ‖T - S‖ :=
    ((ContinuousLinearMap.mem_normAttainmentSet_iff (T - S)).mp hx₀).2
  have hx₀_ext : x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
    hsmooth.mem_extremePoints_of_mem_normAttainmentSet hx₀
  obtain ⟨xStar, hxStar⟩ :=
    PaperLib.BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℝ) (x := x₀)
      (by rw [hx₀_norm]; exact one_ne_zero)
  have hxStar_one : xStar x₀ = 1 := by
    have h := (PaperLib.BishopPhelpsBollobas.mem_normingStates_iff.mp hxStar).2
    simpa [hx₀_norm] using h
  have hT₀x₀_perp : IsBirkhoffOrthogonalSubspace ((T - S) x₀) Z := by
    intro z hz
    have hA : xStar.smulRight z ∈ rangeSubspace X Z := smulRight_mem_rangeSubspace xStar hz
    have hperpA : NormedSpace.IsBirkhoffOrthogonal ℝ ((T - S) x₀) ((xStar.smulRight z) x₀) :=
      NormedSpace.IsBirkhoffOrthogonal.apply_of_normAttainmentSet_of_isSmoothPoint
        hsmooth hx₀ (hT₀_perp (xStar.smulRight z) hA)
    simpa [ContinuousLinearMap.smulRight_apply, hxStar_one] using hperpA
  have hdist_apply :
      Metric.infDist (T x₀) (Z : Set Y) =
        Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
    calc
      Metric.infDist (T x₀) (Z : Set Y) = Metric.infDist (T x₀ - S x₀) (Z : Set Y) :=
        (infDist_sub_of_mem (T x₀) (hS_mem x₀)).symm
      _ = Metric.infDist ((T - S) x₀) (Z : Set Y) := by rw [sub_apply]
      _ = ‖(T - S) x₀‖ := infDist_eq_norm_iff_isBirkhoffOrthogonalSubspace.mpr hT₀x₀_perp
      _ = ‖T - S‖ := hT₀x₀_norm
      _ = Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := hT₀_norm_dist
  have hsup_eq_apply : localApproxSup T Z = Metric.infDist (T x₀) (Z : Set Y) :=
    le_antisymm
      ((localApproxSup_le_infDist_rangeSubspace T Z).trans hdist_apply.symm.le)
      (infDist_apply_le_localApproxSup hx₀_norm)
  have hdist_eq_sup :
      Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) = localApproxSup T Z :=
    hdist_apply.symm.trans hsup_eq_apply.symm
  have hT₀x₀_smooth : NormedSpace.IsSmoothPoint ((T - S) x₀) :=
    hsmooth.apply_of_normAttainmentSet hx₀
  let y₀Star : StrongDual ℝ Y := hT₀x₀_smooth.normingState
  have hy₀_ext : y₀Star ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ :=
    hT₀x₀_smooth.normingState_mem_extremePoints
  obtain ⟨g, hg_norming, hg_ann⟩ :=
    (isBirkhoffOrthogonalSubspace_iff_exists_normingState_mem_orthogonalBilin
      hT₀x₀_smooth.ne_zero).mp hT₀x₀_perp
  have hgy₀ : g = y₀Star := hT₀x₀_smooth.eq_normingState hg_norming
  have hy₀_ann : y₀Star ∈ Z.orthogonalBilin (topDualPairing ℝ Y).flip := hgy₀ ▸ hg_ann
  have hy₀_eval :
      y₀Star (T x₀) = Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := by
    have hy₀_Sx₀ : y₀Star (S x₀) = 0 :=
      (Submodule.mem_orthogonalBilin.mp hy₀_ann) (S x₀) (hS_mem x₀)
    calc
      y₀Star (T x₀) = y₀Star (T x₀ - S x₀) := by rw [map_sub, hy₀_Sx₀, sub_zero]
      _ = y₀Star ((T - S) x₀) := by rw [sub_apply]
      _ = ‖(T - S) x₀‖ := hT₀x₀_smooth.normingState_apply_self
      _ = ‖T - S‖ := hT₀x₀_norm
      _ = Metric.infDist T (rangeSubspace X Z : Set (X →L[ℝ] Y)) := hT₀_norm_dist
  have hy₀_mem_set : y₀Star (T x₀) ∈ extremeEvalSet T Z :=
    ⟨x₀, hx₀_ext, y₀Star, ⟨hy₀_ext, hy₀_ann⟩, rfl⟩
  have hsSup_eq_eval : sSup (extremeEvalSet T Z) = y₀Star (T x₀) :=
    le_antisymm
      ((sSup_extremeEvalSet_le_infDist_rangeSubspace T Z).trans hy₀_eval.symm.le)
      (le_csSup (bddAbove_extremeEvalSet T Z) hy₀_mem_set)
  refine ⟨x₀, hx₀_ext, y₀Star, ⟨hy₀_ext, hy₀_ann⟩, hdist_eq_sup, hsup_eq_apply, ?_,
    hsSup_eq_eval⟩
  rw [hdist_apply, ← hy₀_eval, hsSup_eq_eval]

end PropSmooth

end SmoothBestApprox

end Papers.arxiv_2203_10266
