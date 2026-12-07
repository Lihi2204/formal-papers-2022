module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "On
   property-$\bm{(R_1)}$ and relative Chebyshev centers in Banach spaces-II", arXiv:2207.09623,
   https://arxiv.org/abs/2207.09623, DOI: https://doi.org/10.2989/16073606.2023.2229557.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09623.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Property-$(R_1)$ for Locally Constrained Subspaces

This module formalizes Section 5 of Syamantak Das and Tanmoy Paul, *On property-$(R_1)$ and
relative Chebyshev centers in Banach spaces-II* (`arXiv:2207.09623v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2207_09623.IsLocallyConstrainedVia.of_contractive_proj`: Remark 5.2, showing
  that a norm-one projection `P : X →L[ℝ] Y` leaving `Z₁` invariant makes `Z₁ ⊓ Y` locally
  constrained with respect to `Z₁` via `Y`.
* `Papers.arxiv_2207_09623.IsLocallyConstrainedVia.hasRestrictedCenterProperty`,
  `Papers.arxiv_2207_09623.IsLocallyConstrainedVia.hasRestrictedCenterProperty_closedBall`:
  Theorem 5.3, inheritance of the restricted center property (`rcp`) for `Z₂` and `B_{Z₂}` in `Y`.
* `Papers.arxiv_2207_09623.IsLocallyConstrainedVia.hasPropertyR1`,
  `Papers.arxiv_2207_09623.IsLocallyConstrainedVia.hasStrongPropertyR1`: Theorem 5.4,
  inheritance of property-$(R_1)$ and strong property-$(R_1)$ from `(X, Z₁, ℬ(X))` to
  `(Y, Z₂, ℬ(Y))`.
* `Papers.arxiv_2207_09623.hasPropertyR1_doubleDual_of_pointwiseConstrained`: Theorem 5.5,
  heredity of property-$(R_1)$ for `(Y**, Y, ℬ(Y**))` when `(X**, X, ℬ(X**))` has
  property-$(R_1)$ and `Y` is constrained in `span {x, Y}` for every `x ∉ Y`.
* `Papers.arxiv_2207_09623.exists_nontrivial_locallyConstrained_and_strongPropertyR1`:
  non-vacuity witness exhibiting a nontrivial Banach space with locally constrained subspaces and
  strong property-$(R_1)$.

## Source correspondence

* Remark 5.2 (`main.tex:675-678`) — `IsLocallyConstrainedVia.of_contractive_proj`.
* Theorem 5.3 (`main.tex:680-682`) — `IsLocallyConstrainedVia.hasRestrictedCenterProperty`,
  `IsLocallyConstrainedVia.hasRestrictedCenterProperty_closedBall`.
* Theorem 5.4 (`\label{L1}`, `main.tex:698-700`) — `IsLocallyConstrainedVia.hasPropertyR1`,
  `IsLocallyConstrainedVia.hasStrongPropertyR1`.
* Theorem 5.5 (`\label{T6}`, `main.tex:704-706`) —
  `hasPropertyR1_doubleDual_of_pointwiseConstrained`.

## Formalization notes

None.
-/

public section

open Metric Set Bornology Filter Topology

namespace Papers.arxiv_2207_09623

section SubspaceImageHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma image_subtype_mem_closedBoundedSets {Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) {F : Set Y} (hF : F ∈ closedBoundedSets Y) :
    ((↑) : Y → X) '' F ∈ closedBoundedSets X := by
  obtain ⟨hFne, hFclosed, hFb⟩ := hF
  exact ⟨hFne.image _, hY.isClosedEmbedding_subtypeVal.isClosedMap F hFclosed,
    Y.subtypeL.lipschitzWith.isBounded_image hFb⟩

private lemma chebyshevRadius_coe_image_subtype (Y : Submodule ℝ X) (y : Y) (F : Set Y) :
    chebyshevRadius (y : X) (((↑) : Y → X) '' F) = chebyshevRadius y F := by
  simp only [chebyshevRadius_def, image_image]; congr 1

private lemma relChebyshevRadius_image_subtype (Y : Submodule ℝ X) (S F : Set Y) :
    relChebyshevRadius (((↑) : Y → X) '' S) (((↑) : Y → X) '' F) = relChebyshevRadius S F := by
  simp only [relChebyshevRadius_def, image_image, chebyshevRadius_coe_image_subtype]

end SubspaceImageHelpers

section Remark52

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Remark 5.2 (`main.tex:675-678`): if `P : X →L[ℝ] Y` is a contractive linear projection onto
`Y` leaving `Z₁` invariant (`P(Z₁) ⊆ Z₁`), then `Z₁ ⊓ Y` is locally constrained with respect to
`Z₁` via `Y`. -/
theorem IsLocallyConstrainedVia.of_contractive_proj {Z₁ Y : Submodule ℝ X}
    (P : X →L[ℝ] Y) (hP_proj : ∀ y : Y, P y = y) (hP_norm : ‖P‖ ≤ 1)
    (hP_inv : ∀ z ∈ Z₁, (P z : X) ∈ Z₁) :
    IsLocallyConstrainedVia X Z₁ Y := by
  intro z
  let Z₂ : Submodule ℝ X := Z₁ ⊓ Y
  let E₂ : Submodule ℝ X := Submodule.span ℝ ({(z : X)} : Set X) ⊔ Z₂
  let EY : Submodule ℝ X := Submodule.span ℝ ({(z : X)} : Set X) ⊔ Y
  have hE₂_le : E₂ ≤ Z₁ := by
    refine sup_le ?_ inf_le_left
    rw [Submodule.span_singleton_le_iff_mem]
    exact z.2
  let P₂_lin : E₂ →ₗ[ℝ] Z₂ :=
    { toFun := fun w ↦ ⟨(P w : X), hP_inv w (hE₂_le w.2), (P w).2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c w ↦ Subtype.ext (by simp [map_smul]) }
  let P₂ : E₂ →L[ℝ] Z₂ :=
    P₂_lin.mkContinuous 1 fun w ↦
      (P.le_opNorm (w : X)).trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg (w : X)))
  refine ⟨P₂, P.comp EY.subtypeL, ?_, LinearMap.mkContinuous_norm_le _ zero_le_one _,
    ?_, ?_, rfl⟩
  · intro w hwZ₂
    have hy : P (w : X) = ⟨(w : X), hwZ₂.2⟩ := hP_proj ⟨(w : X), hwZ₂.2⟩
    change (P (w : X) : X) = (w : X); rw [hy]
  · intro w hwY
    have hy : (P.comp EY.subtypeL) w = ⟨(w : X), hwY⟩ := hP_proj ⟨(w : X), hwY⟩
    change ((P.comp EY.subtypeL) w : X) = (w : X); rw [hy]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    exact (P.le_opNorm (w : X)).trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg (w : X)))

end Remark52

section Theorem53And54

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_projected_point_le {Z₁ Y : Submodule ℝ X}
    (hLC : IsLocallyConstrainedVia X Z₁ Y) {z : X} (hzZ₁ : z ∈ Z₁) :
    ∃ w : Y, (w : X) ∈ Z₁ ⊓ Y ∧ ‖w‖ ≤ ‖z‖ ∧
      ∀ y : Y, ‖w - y‖ ≤ ‖z - (y : X)‖ := by
  let Z₂ : Submodule ℝ X := Z₁ ⊓ Y
  let E₂ : Submodule ℝ X := Submodule.span ℝ ({z} : Set X) ⊔ Z₂
  let EY : Submodule ℝ X := Submodule.span ℝ ({z} : Set X) ⊔ Y
  obtain ⟨P, Q, _, hPnorm, hQfix, hQnorm, hPQ⟩ := hLC ⟨z, hzZ₁⟩
  let zE₂ : E₂ := ⟨z, Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)⟩
  let zEY : EY := ⟨z, Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)⟩
  let w : Y := ⟨(P zE₂ : X), (P zE₂).2.2⟩
  refine ⟨w, (P zE₂).2, ?_, ?_⟩
  · exact (P.le_opNorm zE₂).trans (by simpa using mul_le_mul_of_nonneg_right hPnorm (norm_nonneg z))
  · intro y
    let yEY : EY := ⟨(y : X), Submodule.mem_sup_right y.2⟩
    have hQy : (Q yEY : X) = (y : X) := hQfix yEY y.2
    have hdiff : (w : X) - (y : X) = (Q (zEY - yEY) : X) := by
      rw [map_sub, Submodule.coe_sub, hQy]
      change (P zE₂ : X) - (y : X) = (Q zEY : X) - (y : X); rw [hPQ]
    change ‖(w : X) - (y : X)‖ ≤ ‖z - (y : X)‖
    rw [hdiff]
    exact (Q.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hQnorm (norm_nonneg _))

/-- Theorem 5.3 (part 1, `main.tex:680-682`): if `Z₂ = Z₁ ⊓ Y` is locally constrained with
respect to `Z₁` via `Y` and `(X, Z₁, ℬ(X))` has the restricted center property (`rcp`), then
`(Y, Z₂, ℬ(Y))` has `rcp`. -/
theorem IsLocallyConstrainedVia.hasRestrictedCenterProperty {Z₁ Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) (hLC : IsLocallyConstrainedVia X Z₁ Y)
    (hrcp : HasRestrictedCenterProperty X (Z₁ : Set X) (closedBoundedSets X)) :
    HasRestrictedCenterProperty Y (((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y) : Set Y)
      (closedBoundedSets Y) := by
  intro F hF
  rcases hF with ⟨hFne, hFclosed, hFb⟩
  let Z₂_in_Y : Submodule ℝ Y := (Z₁ ⊓ Y).comap Y.subtype
  let FX : Set X := ((↑) : Y → X) '' F
  have hFX : FX ∈ closedBoundedSets X :=
    image_subtype_mem_closedBoundedSets hY ⟨hFne, hFclosed, hFb⟩
  rcases hFX with ⟨hFXne, hFXclosed, hFXb⟩
  obtain ⟨z, hzZ₁, hz_rad⟩ := hrcp FX ⟨hFXne, hFXclosed, hFXb⟩
  obtain ⟨w, hwZ₂, _, hw_le⟩ := exists_projected_point_le hLC hzZ₁
  have hw_rad_le : chebyshevRadius w F ≤ relChebyshevRadius (Z₁ : Set X) FX := by
    rw [← hz_rad]
    exact (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦
      (hw_le b).trans (norm_sub_le_chebyshevRadius hFXb ⟨b, hb, rfl⟩)
  have hsub : ((↑) : Y → X) '' (Z₂_in_Y : Set Y) ⊆ (Z₁ : Set X) := by
    rintro _ ⟨y, hy, rfl⟩; exact hy.1
  have hrel_le : relChebyshevRadius (Z₁ : Set X) FX ≤ relChebyshevRadius (Z₂_in_Y : Set Y) F := by
    rw [← relChebyshevRadius_image_subtype Y (Z₂_in_Y : Set Y) F]
    exact relChebyshevRadius_anti_left ⟨0, 0, Z₂_in_Y.zero_mem, rfl⟩ hsub hFXne hFXb
  exact ⟨w, hwZ₂, le_antisymm (hw_rad_le.trans hrel_le)
    (relChebyshevRadius_le_chebyshevRadius hFne hFb hwZ₂)⟩

/-- Theorem 5.3 (part 2, `main.tex:680-682`): if `Z₂ = Z₁ ⊓ Y` is locally constrained with
respect to `Z₁` via `Y` and `(X, B_{Z₁}, ℬ(X))` has the restricted center property (`rcp`), then
`(Y, B_{Z₂}, ℬ(Y))` has `rcp`. -/
theorem IsLocallyConstrainedVia.hasRestrictedCenterProperty_closedBall {Z₁ Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) (hLC : IsLocallyConstrainedVia X Z₁ Y)
    (hrcp : HasRestrictedCenterProperty X
      ((Z₁ : Set X) ∩ closedBall (0 : X) 1) (closedBoundedSets X)) :
    HasRestrictedCenterProperty Y
      ((((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y) : Set Y) ∩ closedBall (0 : Y) 1)
      (closedBoundedSets Y) := by
  intro F hF
  rcases hF with ⟨hFne, hFclosed, hFb⟩
  let Z₂_in_Y : Submodule ℝ Y := (Z₁ ⊓ Y).comap Y.subtype
  let BZ₂ : Set Y := (Z₂_in_Y : Set Y) ∩ closedBall (0 : Y) 1
  let FX : Set X := ((↑) : Y → X) '' F
  have hFX : FX ∈ closedBoundedSets X :=
    image_subtype_mem_closedBoundedSets hY ⟨hFne, hFclosed, hFb⟩
  rcases hFX with ⟨hFXne, hFXclosed, hFXb⟩
  obtain ⟨z, ⟨hzZ₁, hz_ball⟩, hz_rad⟩ := hrcp FX ⟨hFXne, hFXclosed, hFXb⟩
  rw [mem_closedBall_zero_iff] at hz_ball
  obtain ⟨w, hwZ₂, hw_norm, hw_le⟩ := exists_projected_point_le hLC hzZ₁
  have hw_mem : w ∈ BZ₂ := ⟨hwZ₂, mem_closedBall_zero_iff.mpr (hw_norm.trans hz_ball)⟩
  have hw_rad_le : chebyshevRadius w F ≤
      relChebyshevRadius ((Z₁ : Set X) ∩ closedBall (0 : X) 1) FX := by
    rw [← hz_rad]
    exact (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦
      (hw_le b).trans (norm_sub_le_chebyshevRadius hFXb ⟨b, hb, rfl⟩)
  have hsub : ((↑) : Y → X) '' BZ₂ ⊆ (Z₁ : Set X) ∩ closedBall (0 : X) 1 := by
    rintro _ ⟨y, ⟨hyZ₂, hy_ball⟩, rfl⟩
    rw [mem_inter_iff, mem_closedBall_zero_iff]; rw [mem_closedBall_zero_iff] at hy_ball
    exact ⟨hyZ₂.1, hy_ball⟩
  have hrel_le : relChebyshevRadius ((Z₁ : Set X) ∩ closedBall (0 : X) 1) FX ≤
      relChebyshevRadius BZ₂ F := by
    rw [← relChebyshevRadius_image_subtype Y BZ₂ F]
    exact relChebyshevRadius_anti_left
      ⟨0, 0, ⟨Z₂_in_Y.zero_mem, mem_closedBall_self zero_le_one⟩, rfl⟩ hsub hFXne hFXb
  exact ⟨w, hw_mem, le_antisymm (hw_rad_le.trans hrel_le)
    (relChebyshevRadius_le_chebyshevRadius hFne hFb hw_mem)⟩

private lemma lift_subspace_r1_hypotheses {Z₁ Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) {v : Y} (hv : v ∈ ((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y))
    {F : Set Y} (hF : F ∈ closedBoundedSets Y) {r₁ r₂ : ℝ}
    (hvF : chebyshevRadius v F ≤ r₁ + r₂)
    (hinter : (ballIntersectionSet F r₂ ∩
      (((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y) : Set Y)).Nonempty) :
    ((↑) : Y → X) '' F ∈ closedBoundedSets X ∧
      (v : X) ∈ (Z₁ : Set X) ∧
      chebyshevRadius (v : X) (((↑) : Y → X) '' F) ≤ r₁ + r₂ ∧
      (ballIntersectionSet (((↑) : Y → X) '' F) r₂ ∩ (Z₁ : Set X)).Nonempty := by
  refine ⟨image_subtype_mem_closedBoundedSets hY hF, hv.1,
    (chebyshevRadius_coe_image_subtype Y v F).trans_le hvF, ?_⟩
  obtain ⟨y₀, hy₀S, hy₀Z₂⟩ := hinter
  refine ⟨(y₀ : X), ?_, hy₀Z₂.1⟩
  change chebyshevRadius (y₀ : X) (((↑) : Y → X) '' F) ≤ r₂
  exact (chebyshevRadius_coe_image_subtype Y y₀ F).trans_le hy₀S

/-- Theorem 5.4 (strong property-$(R_1)$, `\label{L1}`, `main.tex:698-700`): if `Z₂ = Z₁ ⊓ Y` is
locally constrained with respect to `Z₁` via `Y` and `(X, Z₁, ℬ(X))` has strong property-$(R_1)$,
then `(Y, Z₂, ℬ(Y))` has strong property-$(R_1)$. -/
theorem IsLocallyConstrainedVia.hasStrongPropertyR1 {Z₁ Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) (hLC : IsLocallyConstrainedVia X Z₁ Y)
    (hSR1 : HasStrongPropertyR1 X (Z₁ : Set X) (closedBoundedSets X)) :
    HasStrongPropertyR1 Y (((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y) : Set Y)
      (closedBoundedSets Y) := by
  intro v hv F hF r₁ r₂ hr₁ hr₂ hvF hinter
  rcases hF with ⟨hFne, hFclosed, hFb⟩
  obtain ⟨hFX, hvZ₁, hvFX, hinterX⟩ :=
    lift_subspace_r1_hypotheses hY hv ⟨hFne, hFclosed, hFb⟩ hvF hinter
  obtain ⟨z, ⟨hzZ₁, hz_ball⟩, hzS⟩ := hSR1 (v : X) hvZ₁ _ hFX r₁ r₂ hr₁ hr₂ hvFX hinterX
  rw [mem_closedBall, dist_eq_norm] at hz_ball
  obtain ⟨w, hwZ₂, _, hw_le⟩ := exists_projected_point_le hLC hzZ₁
  refine ⟨w, ⟨hwZ₂, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]; exact (hw_le v).trans hz_ball
  · change chebyshevRadius w F ≤ r₂
    exact (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦
      (hw_le b).trans ((norm_sub_le_chebyshevRadius hFX.2.2 ⟨b, hb, rfl⟩).trans hzS)

/-- Theorem 5.4 (property-$(R_1)$, `\label{L1}`, `main.tex:698-700`): if `Z₂ = Z₁ ⊓ Y` is locally
constrained with respect to `Z₁` via `Y` and `(X, Z₁, ℬ(X))` has property-$(R_1)$, then
`(Y, Z₂, ℬ(Y))` has property-$(R_1)$. -/
theorem IsLocallyConstrainedVia.hasPropertyR1 {Z₁ Y : Submodule ℝ X}
    (hY : IsClosed (Y : Set X)) (hLC : IsLocallyConstrainedVia X Z₁ Y)
    (hR1 : HasPropertyR1 X (Z₁ : Set X) (closedBoundedSets X)) :
    HasPropertyR1 Y (((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y) : Set Y)
      (closedBoundedSets Y) := by
  intro v hv F hF r₁ r₂ hr₁ hr₂ hvF hinter ε hε
  rcases hF with ⟨hFne, hFclosed, hFb⟩
  obtain ⟨hFX, hvZ₁, hvFX, hinterX⟩ :=
    lift_subspace_r1_hypotheses hY hv ⟨hFne, hFclosed, hFb⟩ hvF hinter
  obtain ⟨z, ⟨hzZ₁, hz_ball⟩, hzS⟩ := hR1 (v : X) hvZ₁ _ hFX r₁ r₂ hr₁ hr₂ hvFX hinterX ε hε
  rw [mem_closedBall, dist_eq_norm] at hz_ball
  obtain ⟨w, hwZ₂, _, hw_le⟩ := exists_projected_point_le hLC hzZ₁
  refine ⟨w, ⟨hwZ₂, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]; exact (hw_le v).trans hz_ball
  · change chebyshevRadius w F ≤ r₂ + ε
    exact (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦
      (hw_le b).trans ((norm_sub_le_chebyshevRadius hFX.2.2 ⟨b, hb, rfl⟩).trans hzS)

end Theorem53And54

section Theorem55

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def bidualSubspaceInclAux (Y : Submodule ℝ X)
    (Φ : StrongDual ℝ (StrongDual ℝ Y)) : StrongDual ℝ (StrongDual ℝ X) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Φ (f.comp Y.subtypeL)
      map_add' := fun f₁ f₂ ↦ by rw [← map_add]; congr 1
      map_smul' := fun c f ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1 }
    ‖Φ‖
    fun f ↦ (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((f.opNorm_comp_le _).trans
      (by simpa using mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le Y) (norm_nonneg f)))
      (norm_nonneg Φ))

private noncomputable def bidualSubspaceIncl (Y : Submodule ℝ X) :
    StrongDual ℝ (StrongDual ℝ Y) →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) where
  toLinearMap :=
    { toFun := bidualSubspaceInclAux Y
      map_add' := fun _ _ ↦ by ext f; rfl
      map_smul' := fun _ _ ↦ by ext f; rfl }
  norm_map' := fun Φ ↦ by
    have hle : ‖bidualSubspaceInclAux Y Φ‖ ≤ ‖Φ‖ := by
      dsimp only [bidualSubspaceInclAux]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    refine le_antisymm hle ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    obtain ⟨f, hfg, hfnorm⟩ := exists_extension_norm_eq Y g
    have hcomp : f.comp Y.subtypeL = g := by ext y; exact hfg y
    have heval : Φ g = bidualSubspaceInclAux Y Φ f := by
      change Φ g = Φ (f.comp Y.subtypeL); rw [hcomp]
    rw [heval, ← hfnorm]
    exact (bidualSubspaceInclAux Y Φ).le_opNorm f

private lemma bidualSubspaceIncl_inclusionInDoubleDualLi (Y : Submodule ℝ X) (y : Y) :
    bidualSubspaceIncl Y (NormedSpace.inclusionInDoubleDualLi ℝ y) =
      NormedSpace.inclusionInDoubleDualLi ℝ (y : X) := by
  ext f; rfl

private lemma closedConvex_range_inclusionInDoubleDual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (LinearMap.range (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).toLinearMap :
      Set (StrongDual ℝ (StrongDual ℝ E))) ∈
      closedConvexSets (StrongDual ℝ (StrongDual ℝ E)) := by
  let J := NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)
  exact ⟨⟨J 0, 0, rfl⟩, J.isometry.isClosedEmbedding.isClosed_range,
    (LinearMap.range J.toLinearMap).convex⟩

/-- Theorem 5.5 (`\label{T6}`, `main.tex:704-706`): if `X` is a Banach space such that
`(X**, X, ℬ(X**))` has property-$(R_1)$ and `Y ≤ X` is a closed subspace that is constrained in
`span {x, Y}` for every `x ∉ Y`, then `(Y**, Y, ℬ(Y**))` also has property-$(R_1)$. -/
theorem hasPropertyR1_doubleDual_of_pointwiseConstrained [CompleteSpace X]
    {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X))
    (hR1X : HasPropertyR1 (StrongDual ℝ (StrongDual ℝ X))
      (LinearMap.range (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := X)).toLinearMap :
        Set (StrongDual ℝ (StrongDual ℝ X)))
      (closedBoundedSets _))
    (hCon : ∀ x : X, x ∉ Y →
      ∃ R : ↥(Submodule.span ℝ ({x} : Set X) ⊔ Y) →L[ℝ] Y,
        (∀ y : Y, R ⟨y, Submodule.mem_sup_right y.2⟩ = y) ∧ ‖R‖ ≤ 1) :
    HasPropertyR1 (StrongDual ℝ (StrongDual ℝ Y))
      (LinearMap.range (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := Y)).toLinearMap :
        Set (StrongDual ℝ (StrongDual ℝ Y)))
      (closedBoundedSets _) := by
  have : CompleteSpace Y := hY.completeSpace_coe
  let JX := NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := X)
  let JY := NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := Y)
  let i2 : StrongDual ℝ (StrongDual ℝ Y) →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    bidualSubspaceIncl Y
  have hJY_cc :
      (LinearMap.range JY.toLinearMap : Set _) ∈ closedConvexSets (StrongDual ℝ (StrongDual ℝ Y)) :=
    closedConvex_range_inclusionInDoubleDual
  have hJX_cc :
      (LinearMap.range JX.toLinearMap : Set _) ∈ closedConvexSets (StrongDual ℝ (StrongDual ℝ X)) :=
    closedConvex_range_inclusionInDoubleDual
  rw [hasPropertyR1_iff_strict hJY_cc (Subset.refl _)]
  intro v hv F hF r₁ r₂ hr₁ hr₂ hvF hinter
  obtain ⟨hFne, hFclosed, hFb⟩ := hF
  obtain ⟨y₁, rfl⟩ := hv
  let FX : Set (StrongDual ℝ (StrongDual ℝ X)) := i2 '' F
  have hFX : FX ∈ closedBoundedSets (StrongDual ℝ (StrongDual ℝ X)) :=
    ⟨hFne.image _, i2.isometry.isClosedEmbedding.isClosedMap F hFclosed,
      i2.toContinuousLinearMap.lipschitzWith.isBounded_image hFb⟩
  have hrad_i2 : ∀ Φ : StrongDual ℝ (StrongDual ℝ Y),
      chebyshevRadius (i2 Φ) FX = chebyshevRadius Φ F := by
    intro Φ
    simp only [chebyshevRadius_def, FX, image_image]
    congr 1; ext r; simp only [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [← map_sub, i2.norm_map]⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [← map_sub, i2.norm_map]⟩
  have hvFX : chebyshevRadius (JX (y₁ : X)) FX < r₁ + r₂ := by
    rw [← bidualSubspaceIncl_inclusionInDoubleDualLi Y y₁, hrad_i2]; exact hvF
  have hinterX :
      (ballIntersectionSet FX r₂ ∩ (LinearMap.range JX.toLinearMap : Set _)).Nonempty := by
    obtain ⟨w₀, hw₀S, y₂, rfl⟩ := hinter
    refine ⟨JX (y₂ : X), ?_, y₂, rfl⟩
    change chebyshevRadius (JX (y₂ : X)) FX ≤ r₂
    rw [← bidualSubspaceIncl_inclusionInDoubleDualLi Y y₂, hrad_i2]; exact hw₀S
  obtain ⟨w, ⟨hwJX, hw_ball⟩, hwS⟩ :=
    (hasPropertyR1_iff_strict hJX_cc (Subset.refl _)).mp hR1X
      (JX (y₁ : X)) ⟨(y₁ : X), rfl⟩ FX hFX r₁ r₂ hr₁ hr₂ hvFX hinterX
  obtain ⟨x₀, rfl⟩ := hwJX
  rw [mem_closedBall, dist_eq_norm] at hw_ball
  have hex_y₀ : ∃ y₀ : Y, ∀ u : StrongDual ℝ (StrongDual ℝ Y),
      ‖JY y₀ - u‖ ≤ ‖JX x₀ - i2 u‖ := by
    by_cases hx₀Y : x₀ ∈ Y
    · refine ⟨⟨x₀, hx₀Y⟩, fun u ↦ ?_⟩
      rw [← i2.norm_map, map_sub, bidualSubspaceIncl_inclusionInDoubleDualLi]
    · obtain ⟨R, hR_fix, hR_norm⟩ := hCon x₀ hx₀Y
      let E : Submodule ℝ X := Submodule.span ℝ ({x₀} : Set X) ⊔ Y
      let x₀E : E := ⟨x₀, Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₀)⟩
      refine ⟨R x₀E, fun u ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
      obtain ⟨f, hfg, hfnorm⟩ := exists_extension_norm_eq E (g.comp R)
      have hfY : f.comp Y.subtypeL = g := by
        ext y
        have hyE : f (⟨(y : X), Submodule.mem_sup_right y.2⟩ : E) = (g.comp R)
            ⟨(y : X), Submodule.mem_sup_right y.2⟩ :=
          hfg ⟨(y : X), Submodule.mem_sup_right y.2⟩
        change f (⟨(y : X), Submodule.mem_sup_right y.2⟩ : E) = g y
        rw [hyE, ContinuousLinearMap.comp_apply, hR_fix y]
      have hfx₀ : f x₀ = g (R x₀E) := hfg x₀E
      have heval : (JY (R x₀E) - u) g = (JX x₀ - i2 u) f := by
        simp only [sub_apply]
        change g (R x₀E) - u g = f x₀ - u (f.comp Y.subtypeL)
        rw [hfx₀, hfY]
      rw [heval]
      have hfnorm_le : ‖f‖ ≤ ‖g‖ := by
        rw [hfnorm]
        exact (g.opNorm_comp_le R).trans
          (by simpa using mul_le_mul_of_nonneg_left hR_norm (norm_nonneg _))
      exact ((JX x₀ - i2 u).le_opNorm f).trans
        (mul_le_mul_of_nonneg_left hfnorm_le (norm_nonneg _))
  obtain ⟨y₀, hy₀_le⟩ := hex_y₀
  refine ⟨JY y₀, ⟨⟨y₀, rfl⟩, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    calc ‖JY y₀ - JY y₁‖
      _ ≤ ‖JX x₀ - i2 (JY y₁)‖ := hy₀_le (JY y₁)
      _ = ‖JX x₀ - JX (y₁ : X)‖ := by rw [bidualSubspaceIncl_inclusionInDoubleDualLi]
      _ ≤ r₁ := hw_ball
  · change chebyshevRadius (JY y₀) F ≤ r₂
    refine (chebyshevRadius_le_iff hFne hFb).mpr fun u hu ↦ ?_
    exact (hy₀_le u).trans ((norm_sub_le_chebyshevRadius hFX.2.2 ⟨u, hu, rfl⟩).trans hwS)

end Theorem55

section NonVacuity

/-- Non-vacuity witness: on the two-dimensional Banach space $X = \ell_\infty^2$, with $Z_1 = \top$
and $Y = \{x \in X : x_1 = 0\}$ a proper nontrivial closed subspace ($\bot < Y < Z_1$),
$Z_1 \sqcap Y$ is locally constrained with respect to $Z_1$ via $Y$, and both
$(X, Z_1, \mathcal{B}(X))$ and $(Y, (Z_1 \sqcap Y)_Y, \mathcal{B}(Y))$ exhibit strong
property-$(R_1)$. -/
theorem exists_nontrivial_locallyConstrained_and_strongPropertyR1 :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Z₁ Y : Submodule ℝ X),
      Nontrivial X ∧ ⊥ < Y ∧ Y < Z₁ ∧ IsClosed (Y : Set X) ∧
      IsLocallyConstrainedVia X Z₁ Y ∧
      HasStrongPropertyR1 X (Z₁ : Set X) (closedBoundedSets X) ∧
      HasStrongPropertyR1 Y (((Z₁ ⊓ Y).comap Y.subtype : Submodule ℝ Y) : Set Y)
        (closedBoundedSets Y) := by
  let X := PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)
  let Z₁ : Submodule ℝ X := ⊤
  let p₀ := PiLp.proj (𝕜 := ℝ) ⊤ (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := PiLp.proj (𝕜 := ℝ) ⊤ (fun _ : Fin 2 ↦ ℝ) 1
  let Y : Submodule ℝ X := LinearMap.ker p₁.toLinearMap
  have hY_closed : IsClosed (Y : Set X) := isClosed_eq p₁.continuous continuous_const
  let e₀ : Y := ⟨WithLp.toLp ⊤ ![1, 0], by change (![1, 0] : Fin 2 → ℝ) 1 = 0; simp⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖WithLp.toLp ⊤ (![1, 0] : Fin 2 → ℝ)‖ = 1
    rw [PiLp.norm_eq_ciSup]
    exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (le_trans (by simp) (le_ciSup (f := fun i : Fin 2 ↦ ‖(![1, 0] : Fin 2 → ℝ) i‖)
        (Finite.bddAbove_range _) 0))
  let P : X →L[ℝ] Y :=
    (p₀.toLinearMap.smulRight e₀).mkContinuous 1 fun x ↦ by
      rw [one_mul, LinearMap.smulRight_apply, norm_smul, he₀_norm, mul_one]
      exact PiLp.norm_apply_le x 0
  have hP_proj : ∀ y : Y, P y = y := by
    intro y; ext i; fin_cases i
    · change (y.1.ofLp 0) * (1 : ℝ) = y.1.ofLp 0; ring
    · have hy1 : y.1.ofLp 1 = 0 := y.2
      change (y.1.ofLp 0) * (0 : ℝ) = y.1.ofLp 1; simp [hy1]
  have hLC : IsLocallyConstrainedVia X Z₁ Y :=
    IsLocallyConstrainedVia.of_contractive_proj P hP_proj
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) fun _ _ ↦ trivial
  have hSR1_X : HasStrongPropertyR1 X (Z₁ : Set X) (closedBoundedSets X) := by
    intro v _ F hF r₁ r₂ hr₁ hr₂ hvF hinter
    obtain ⟨hFne, _, hFb⟩ := hF
    obtain ⟨y₀, hy₀S, _⟩ := hinter
    have hcoord_le : ∀ (u b : X) (r : ℝ) (i : Fin 2),
        ‖u - b‖ ≤ r → |u.ofLp i - b.ofLp i| ≤ r := fun u b r i hdist ↦
      (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (u - b) i).trans hdist)
    have hbdd_coord : ∀ i : Fin 2,
        BddAbove ((fun b : X ↦ b.ofLp i) '' F) ∧ BddBelow ((fun b : X ↦ b.ofLp i) '' F) := by
      intro i
      obtain ⟨C, hC⟩ := hFb.subset_closedBall 0
      refine ⟨⟨C, ?_⟩, ⟨-C, ?_⟩⟩
      · rintro _ ⟨b, hb, rfl⟩; dsimp only
        have hbC : ‖b‖ ≤ C := by simpa only [mem_closedBall_zero_iff] using hC hb
        exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          ((PiLp.norm_apply_le b i).trans hbC))
      · rintro _ ⟨b, hb, rfl⟩; dsimp only
        have hbC : ‖b‖ ≤ C := by simpa only [mem_closedBall_zero_iff] using hC hb
        have habs : |b.ofLp i| ≤ C :=
          (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le b i).trans hbC)
        linarith [(abs_le.mp habs).1]
    have hsup_le : ∀ (u : X) (r : ℝ) (i : Fin 2),
        chebyshevRadius u F ≤ r → sSup ((fun b : X ↦ b.ofLp i) '' F) - r ≤ u.ofLp i := by
      intro u r i hu
      have h : sSup ((fun b : X ↦ b.ofLp i) '' F) ≤ u.ofLp i + r := by
        refine csSup_le (hFne.image _) ?_
        rintro _ ⟨b, hb, rfl⟩; dsimp only
        have hc := abs_le.mp (hcoord_le u b r i ((norm_sub_le_chebyshevRadius hFb hb).trans hu))
        linarith
      linarith
    have hinf_ge : ∀ (u : X) (r : ℝ) (i : Fin 2),
        chebyshevRadius u F ≤ r → u.ofLp i ≤ sInf ((fun b : X ↦ b.ofLp i) '' F) + r := by
      intro u r i hu
      have h : u.ofLp i - r ≤ sInf ((fun b : X ↦ b.ofLp i) '' F) := by
        refine le_csInf (hFne.image _) ?_
        rintro _ ⟨b, hb, rfl⟩; dsimp only
        have hc := abs_le.mp (hcoord_le u b r i ((norm_sub_le_chebyshevRadius hFb hb).trans hu))
        linarith
      linarith
    let a : Fin 2 → ℝ := fun i ↦ sSup ((fun b : X ↦ b.ofLp i) '' F) - r₂
    let bhi : Fin 2 → ℝ := fun i ↦ sInf ((fun b : X ↦ b.ofLp i) '' F) + r₂
    have hab_le : ∀ i : Fin 2, a i ≤ bhi i := fun i ↦
      (hsup_le y₀ r₂ i hy₀S).trans (hinf_ge y₀ r₂ i hy₀S)
    have hv_lo : ∀ i : Fin 2, v.ofLp i - r₁ ≤ bhi i := fun i ↦ by
      have := hinf_ge v (r₁ + r₂) i hvF; dsimp only [bhi]; linarith
    have hv_hi : ∀ i : Fin 2, a i ≤ v.ofLp i + r₁ := fun i ↦ by
      have := hsup_le v (r₁ + r₂) i hvF; dsimp only [a]; linarith
    let w : X := WithLp.toLp ⊤ fun i : Fin 2 ↦ max (a i) (v.ofLp i - r₁)
    refine ⟨w, ⟨trivial, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      change -r₁ ≤ w.ofLp i - v.ofLp i ∧ w.ofLp i - v.ofLp i ≤ r₁
      have hwi1 : v.ofLp i - r₁ ≤ w.ofLp i := le_max_right _ _
      have hwi2 : w.ofLp i ≤ v.ofLp i + r₁ := max_le (hv_hi i) (by linarith)
      constructor <;> linarith
    · change chebyshevRadius w F ≤ r₂
      refine (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦ ?_
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      change -r₂ ≤ w.ofLp i - b.ofLp i ∧ w.ofLp i - b.ofLp i ≤ r₂
      have hle_sup := le_csSup (hbdd_coord i).1 ⟨b, hb, rfl⟩
      have hge_inf := csInf_le (hbdd_coord i).2 ⟨b, hb, rfl⟩
      have ha_le : a i ≤ w.ofLp i := le_max_left _ _
      have hw_le_bhi : w.ofLp i ≤ bhi i := max_le (hab_le i) (hv_lo i)
      dsimp only [a] at ha_le; dsimp only [bhi] at hw_le_bhi
      constructor <;> linarith
  have hY_bot : (⊥ : Submodule ℝ X) < Y := ⟨bot_le, fun hle ↦ by
    have he := hle e₀.2; rw [Submodule.mem_bot] at he
    exact one_ne_zero (congrArg (fun x : X ↦ x.ofLp 0) he)⟩
  have hY_Z₁ : Y < Z₁ := ⟨le_top, fun hle ↦ by
    have he : WithLp.toLp ⊤ (![0, 1] : Fin 2 → ℝ) ∈ Y := hle trivial
    exact one_ne_zero he⟩
  exact ⟨X, inferInstance, inferInstance, inferInstance, Z₁, Y,
    inferInstance, hY_bot, hY_Z₁, hY_closed, hLC, hSR1_X, hLC.hasStrongPropertyR1 hY_closed hSR1_X⟩

end NonVacuity

end Papers.arxiv_2207_09623
