module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2208_00389.FinestTopology

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Finest Locally Convex Topology on Subspaces, Quotient Spaces, and Products

This module formalizes Section 4 of Kumar and Jindal, proving that the finest locally convex
topology $\tau_F$ of an extended locally convex space commutes with taking subspaces
(Theorem 4.1), continuous linear extensions / Hahn--Banach on elcs (Corollary 4.2), quotients
by submodules (Theorem 4.3), and arbitrary products (Theorem 4.4).

## Main declarations

- `ExtendedLocallyConvex.isExtendedLocallyConvex_submodule`: every subspace of an elcs is an elcs.
- `ExtendedLocallyConvex.flcTopology_submodule_eq`,
  `ExtendedLocallyConvex.continuous_linearMap_submodule_iff_flc`: Theorem 4.1.
- `ExtendedLocallyConvex.exists_continuous_linearMap_extension`: Corollary 4.2
  (Continuous Extension theorem).
- `ExtendedLocallyConvex.isExtendedLocallyConvex_quotient`: every quotient of an elcs by a
  subspace is an elcs.
- `ExtendedLocallyConvex.flcTopology_quotient_eq`,
  `ExtendedLocallyConvex.continuous_linearMap_quotient_iff_flc`: Theorem 4.3.
- `ExtendedLocallyConvex.isExtendedLocallyConvex_pi`: arbitrary products of elcs are elcs.
- `ExtendedLocallyConvex.flcTopology_pi_eq`,
  `ExtendedLocallyConvex.continuous_linearMap_pi_iff_flc`: Theorem 4.4.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 4, Theorem 4.1:
  `flcTopology_submodule_eq`, `continuous_linearMap_submodule_iff_flc`.
- Section 4, Corollary 4.2 (Continuous Extension theorem):
  `exists_continuous_linearMap_extension`.
- Section 4, Theorem 4.3:
  `flcTopology_quotient_eq`, `continuous_linearMap_quotient_iff_flc`.
- Section 4, Theorem 4.4:
  `flcTopology_pi_eq`, `continuous_linearMap_pi_iff_flc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder ENNReal Pointwise

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section Subspace

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- Every submodule `Y` of an elcs `(X, τ)` equipped with the subspace topology is an elcs. -/
theorem isExtendedLocallyConvex_submodule [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) (Y : Submodule 𝕜 X) :
    IsExtendedLocallyConvex 𝕜 Y := by
  have _ : IsTopologicalAddGroup X := he.1
  rw [isExtendedLocallyConvex_iff_exists_absConvex_nhds_basis]
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _, _⟩, hUV⟩ ↦ Filter.mem_of_superset hU hUV⟩⟩
  rw [nhds_induced, Filter.mem_comap] at hV
  rcases hV with ⟨W, hW, hWV⟩
  obtain ⟨U, ⟨hU_nhds, hU_bal, hU_conv⟩, hUW⟩ := he.hasBasis_absConvex.mem_iff.mp hW
  refine ⟨Subtype.val ⁻¹' U, ⟨?_, ?_, ?_⟩, (preimage_mono hUW).trans hWV⟩
  · rw [nhds_induced]
    exact Filter.mem_comap.mpr ⟨U, hU_nhds, Subset.rfl⟩
  · intro a ha y hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hU_bal a ha (smul_mem_smul_set hz)
  · intro x hx y hy a b ha hb hab
    exact hU_conv hx hy ha hb hab

/-- For an elcs `(X, τ)` with finest locally convex topology `τ_F` and a submodule `Y` of `X`,
the subspace topology `τ_F|_Y` on `Y` is the finest locally convex topology for `(Y, τ|_Y)`. -/
theorem flcTopology_submodule_eq [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    (Y : Submodule 𝕜 X) :
    @instTopologicalSpaceSubtype X (· ∈ Y) (@flcTopology 𝕜 X _ _ _ t) =
      @flcTopology 𝕜 Y _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t) := by
  have hadd : IsTopologicalAddGroup X := he.1
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have hY_elcs : IsExtendedLocallyConvex 𝕜 Y := isExtendedLocallyConvex_submodule he Y
  have hY_add : IsTopologicalAddGroup Y := hY_elcs.1
  have hlc_sub : IsLocallyConvexTopology 𝕜 Y
      (@instTopologicalSpaceSubtype X (· ∈ Y) (@flcTopology 𝕜 X _ _ _ t)) := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    have _ : IsTopologicalAddGroup X := hlcF.1
    have _ : ContinuousSMul 𝕜 X := hlcF.2.1
    have _ : LocallyConvexSpace ℝ X := hlcF.2.2
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [locallyConvexSpace_iff_exists_convex_subset]
    intro y V hV
    rw [nhds_induced, Filter.mem_comap] at hV
    rcases hV with ⟨W, hW, hWV⟩
    obtain ⟨S, hS, hSc, hSW⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ X).mp inferInstance y.1 W hW
    refine ⟨Subtype.val ⁻¹' S, ?_, fun a ha b hb u v hu hv huv ↦ hSc ha hb hu hv huv,
      (preimage_mono hSW).trans hWV⟩
    rw [nhds_induced]
    exact Filter.mem_comap.mpr ⟨S, hS, Subset.rfl⟩
  have hle_sub : (@instTopologicalSpaceSubtype X (· ∈ Y) t) ≤
      (@instTopologicalSpaceSubtype X (· ∈ Y) (@flcTopology 𝕜 X _ _ _ t)) :=
    induced_mono (@le_flcTopology 𝕜 X _ _ _ _ _ t hadd)
  refine le_antisymm ?_
    (@flcTopology_le_of_le 𝕜 Y _ _ _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t) _
      hlc_sub hle_sub)
  have haddFY : @IsTopologicalAddGroup Y
      (@flcTopology 𝕜 Y _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t)) _ :=
    (@flcTopology_isLocallyConvex 𝕜 Y _ _ _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t)).1
  refine topologicalSpace_le_of_nhds_zero hlc_sub.1 haddFY fun A hA ↦ ?_
  have hlcFY :=
    @flcTopology_isLocallyConvex 𝕜 Y _ _ _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t)
  -- Pick an absolutely convex absorbing neighborhood `U` of `0` in `(Y, τ_F^Y)` inside `A`.
  have hU_exists : ∃ U : Set Y, U ∈ @nhds Y
      (@flcTopology 𝕜 Y _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t)) 0 ∧
      Balanced 𝕜 U ∧ Convex ℝ U ∧ Absorbent ℝ U ∧ U ⊆ A := by
    let _ : TopologicalSpace Y := @flcTopology 𝕜 Y _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t)
    have _ : IsTopologicalAddGroup Y := hlcFY.1
    have _ : ContinuousSMul 𝕜 Y := hlcFY.2.1
    have _ : LocallyConvexSpace ℝ Y := hlcFY.2.2
    have _ : ContinuousSMul ℝ Y := IsScalarTower.continuousSMul 𝕜
    have _ : LocallyConvexSpace 𝕜 Y := by
      rw [locallyConvexSpace_iff_exists_convex_subset]
      intro y V hV
      obtain ⟨S, hS, hSc, hSV⟩ :=
        (locallyConvexSpace_iff_exists_convex_subset ℝ Y).mp inferInstance y V hV
      exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSV⟩
    obtain ⟨U, ⟨hU_nhds, hU_bal, hU_conv⟩, hUA⟩ := (nhds_hasBasis_absConvex 𝕜 Y).mem_iff.mp hA
    exact ⟨U, hU_nhds, hU_bal, convex_RCLike_iff_convex_real.mp hU_conv,
      absorbent_nhds_zero hU_nhds, hUA⟩
  rcases hU_exists with ⟨U, hU_nhds, hU_bal, hU_conv, hU_abs, hUA⟩
  -- Since `τ|_Y ≤ τ_F^Y`, `U` is a neighborhood of `0` in `(Y, τ|_Y)`, so find an absolutely
  -- convex `τ`-neighborhood `W` of `0` in `X` with `Subtype.val ⁻¹' W ⊆ U`.
  have hU_nhds_tY : U ∈ @nhds Y (@instTopologicalSpaceSubtype X (· ∈ Y) t) 0 :=
    nhds_mono (@le_flcTopology 𝕜 Y _ _ _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t) hY_add)
      hU_nhds
  rw [@nhds_induced X Y t Subtype.val 0, Filter.mem_comap] at hU_nhds_tY
  rcases hU_nhds_tY with ⟨W₀, hW₀, hW₀U⟩
  obtain ⟨W, ⟨hW_nhds, hW_bal, hW_conv⟩, hWW₀⟩ := he.hasBasis_absConvex.mem_iff.mp hW₀
  have hW_pre_U : (Subtype.val : Y → X) ⁻¹' W ⊆ U := (preimage_mono hWW₀).trans hW₀U
  have h0W : (0 : X) ∈ W := mem_of_mem_nhds hW_nhds
  let ρW : ExtendedSeminorm 𝕜 X := minkowskiExtendedSeminorm h0W hW_bal hW_conv
  have hρW_cont : Continuous ρW :=
    (continuous_minkowskiExtendedSeminorm_iff h0W hW_bal hW_conv).mpr hW_nhds
  -- Direct sum decomposition `Y = (X_{fin}^W ∩ Y) ⊕ M_W` and `X = X_{fin}^W ⊕ (M_W ⊕ N)`.
  let Yfin : Submodule 𝕜 Y := ρW.finiteSubmodule.comap Y.subtype
  obtain ⟨MW, hMW_compl⟩ := Submodule.exists_isCompl Yfin
  let MWX : Submodule 𝕜 X := MW.map Y.subtype
  have hdisj_X : Disjoint ρW.finiteSubmodule MWX := by
    rw [Submodule.disjoint_def]
    intro x hxF hxM
    rcases Submodule.mem_map.mp hxM with ⟨y, hyM, rfl⟩
    have hyF : y ∈ Yfin := hxF
    have hy0 : y = 0 := Submodule.disjoint_def.mp hMW_compl.disjoint y hyF hyM
    simp [hy0]
  obtain ⟨K, hK_compl⟩ := Submodule.exists_isCompl (ρW.finiteSubmodule ⊔ MWX)
  have hcompl_X : IsCompl ρW.finiteSubmodule (MWX ⊔ K) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxF hxMK
      rcases Submodule.mem_sup.mp hxMK with ⟨m, hm, k, hk, rfl⟩
      have hkm : k ∈ (ρW.finiteSubmodule ⊔ MWX) ⊓ K := by
        refine ⟨?_, hk⟩
        have h1 : m + k - m ∈ ρW.finiteSubmodule ⊔ MWX :=
          Submodule.sub_mem _ (Submodule.mem_sup_left hxF) (Submodule.mem_sup_right hm)
        simpa [add_sub_cancel_left] using h1
      rw [hK_compl.inf_eq_bot] at hkm
      have hk0 : k = 0 := hkm
      subst hk0
      rw [add_zero] at hxF ⊢
      exact Submodule.disjoint_def.mp hdisj_X m hxF hm
    · rw [codisjoint_iff, ← sup_assoc]
      exact hK_compl.sup_eq_top
  -- Define seminorm `μ` on `MWX ⊔ K` via `ρ_U` on `MWX ≃ MW` and `0` on `K`.
  have hdisj_MK : Disjoint MWX K :=
    Disjoint.mono_left le_sup_right hK_compl.disjoint
  let eMK := Submodule.prodEquivOfIsCompl
    (MWX.comap (MWX ⊔ K).subtype) (K.comap (MWX ⊔ K).subtype) (by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro ⟨z, hz⟩ h1 h2
        exact Subtype.ext (Submodule.disjoint_def.mp hdisj_MK z h1 h2)
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨z, hz⟩ _
        rcases Submodule.mem_sup.mp hz with ⟨m, hm, k, hk, rfl⟩
        exact Submodule.mem_sup.mpr ⟨⟨m, Submodule.mem_sup_left hm⟩, hm,
          ⟨k, Submodule.mem_sup_right hk⟩, hk, rfl⟩)
  -- Map `MWX.comap (MWX ⊔ K).subtype` back into `Y` via `Subtype.val` injectivity.
  let toY_MWX : (MWX.comap (MWX ⊔ K).subtype) →ₗ[𝕜] Y :=
    { toFun := fun m ↦ ⟨m.1.1, by
        rcases Submodule.mem_map.mp m.2 with ⟨y, _, hy⟩
        have hy' : y.1 = m.1.1 := hy
        exact hy' ▸ y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ρU : Seminorm 𝕜 Y := gaugeSeminorm hU_bal hU_conv hU_abs
  let μ : Seminorm 𝕜 (MWX ⊔ K : Submodule 𝕜 X) :=
    (ρU.comp toY_MWX).comp
      (LinearMap.fst 𝕜 (MWX.comap (MWX ⊔ K).subtype) (K.comap (MWX ⊔ K).subtype) ∘ₗ
        eMK.symm.toLinearMap)
  let eX := Submodule.prodEquivOfIsCompl ρW.finiteSubmodule (MWX ⊔ K) hcompl_X
  let P : Seminorm 𝕜 X :=
    ρW.toSeminormOnFinite.comp
      (LinearMap.fst 𝕜 ρW.finiteSubmodule (MWX ⊔ K : Submodule 𝕜 X) ∘ₗ eX.symm.toLinearMap) +
    μ.comp (LinearMap.snd 𝕜 ρW.finiteSubmodule (MWX ⊔ K : Submodule 𝕜 X) ∘ₗ eX.symm.toLinearMap)
  have hP_cont_t : Continuous P := (continuous_directSum_seminorm hρW_cont hcompl_X μ).1
  have hP_cont_F : @Continuous X ℝ (@flcTopology 𝕜 X _ _ _ t) _ P :=
    (continuous_seminorm_iff_flc he P).mp hP_cont_t
  -- `{y ∈ Y : P y < 1/2}` is a `τ_F|_Y`-neighborhood of `0` contained in `U ⊆ A`.
  have hball_nhds : (Subtype.val : Y → X) ⁻¹' P.ball 0 (1 / 2) ∈
      @nhds Y (@instTopologicalSpaceSubtype X (· ∈ Y) (@flcTopology 𝕜 X _ _ _ t)) 0 := by
    rw [@nhds_induced X Y (@flcTopology 𝕜 X _ _ _ t) Subtype.val 0, Filter.mem_comap]
    refine ⟨P.ball 0 (1 / 2), ?_, Subset.rfl⟩
    have hopenF : @IsOpen X (@flcTopology 𝕜 X _ _ _ t) (P.ball 0 (1 / 2)) := by
      have heq : P.ball 0 (1 / 2) = P ⁻¹' Iio (1 / 2) := by ext x; simp
      rw [heq]
      exact @Continuous.isOpen_preimage X ℝ (@flcTopology 𝕜 X _ _ _ t) _ P hP_cont_F
        (Iio (1 / 2)) isOpen_Iio
    have h0_mem : (0 : X) ∈ P.ball 0 (1 / 2) := by simp
    exact @IsOpen.mem_nhds X (@flcTopology 𝕜 X _ _ _ t) 0 _ hopenF h0_mem
  refine Filter.mem_of_superset hball_nhds fun y hy ↦ hUA ?_
  rw [Set.mem_preimage, Seminorm.mem_ball_zero] at hy
  -- Decompose `y = y_f + y_M` in `Y = Yfin ⊕ MW`, and verify `eX.symm y.1 = (y_f, (y_M, 0))`.
  let eY := Submodule.prodEquivOfIsCompl Yfin MW hMW_compl
  let yf : Yfin := (eY.symm y).1
  let yM : MW := (eY.symm y).2
  have hy_sum : y = yf.1 + yM.1 := by simpa [eY, yf, yM] using (eY.apply_symm_apply y).symm
  have hyM_mem : (yM.1 : X) ∈ MWX := Submodule.mem_map.mpr ⟨yM.1, yM.2, rfl⟩
  have heX_eq : eX.symm y.1 =
      (⟨yf.1.1, yf.2⟩, ⟨yM.1.1, Submodule.mem_sup_left hyM_mem⟩) := by
    apply eX.injective
    rw [eX.apply_symm_apply]
    change y.1 = yf.1.1 + yM.1.1
    exact congrArg Subtype.val hy_sum
  have heMK_eq : eMK.symm ⟨yM.1.1, Submodule.mem_sup_left hyM_mem⟩ =
      (⟨⟨yM.1.1, Submodule.mem_sup_left hyM_mem⟩, hyM_mem⟩, 0) := by
    apply eMK.injective
    rw [eMK.apply_symm_apply]
    apply Subtype.ext
    change yM.1.1 = yM.1.1 + 0
    rw [add_zero]
  have hPy : P y.1 = (ρW yf.1.1).toReal + ρU yM.1 := by
    change (ρW (eX.symm y.1).1.1).toReal +
      ρU (toY_MWX (eMK.symm (eX.symm y.1).2).1) = (ρW yf.1.1).toReal + ρU yM.1
    rw [heX_eq, heMK_eq]
    rfl
  rw [hPy] at hy
  have h1 : (ρW yf.1.1).toReal < 1 / 2 := by linarith [apply_nonneg ρU yM.1]
  have h2 : ρU yM.1 < 1 / 2 := by linarith [ENNReal.toReal_nonneg (a := ρW yf.1.1)]
  have h2y_W : (2 : ℝ) • yf.1.1 ∈ W := by
    refine mem_of_extendedGauge_lt_one hW_bal ?_
    change ρW ((2 : ℝ) • yf.1.1) < 1
    have hyf_fin : ρW yf.1.1 ≠ ⊤ := ne_of_lt yf.2
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρW.map_smul_eq_mul, ← ofReal_norm,
      RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_toReal hyf_fin, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have h2yf_U : (2 : ℝ) • yf.1 ∈ U := hW_pre_U (by simpa using h2y_W)
  have h0U : (0 : Y) ∈ U :=
    @mem_of_mem_nhds _
      (@flcTopology 𝕜 Y _ _ _ (@instTopologicalSpaceSubtype X (· ∈ Y) t)) _ _ hU_nhds
  have h2yM_U : (2 : ℝ) • yM.1 ∈ U := by
    have hlt : gauge U ((2 : ℝ) • yM.1) < 1 := by
      have heq_g : gauge U ((2 : ℝ) • yM.1) = 2 * ρU yM.1 := by
        change ρU ((2 : ℝ) • yM.1) = 2 * ρU yM.1
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact setOfPred_gauge_lt_one_subset_self hU_conv h0U hU_abs hlt
  have hcomb : y = (1 / 2 : ℝ) • ((2 : ℝ) • yf.1) + (1 / 2 : ℝ) • ((2 : ℝ) • yM.1) := by
    rw [smul_smul, smul_smul]
    norm_num
    exact hy_sum
  rw [hcomb]
  exact hU_conv h2yf_U h2yM_U (by norm_num) (by norm_num) (by norm_num)

/-- On a submodule `Y` of an elcs `(X, τ)`, `(Y, τ|_Y)` and `(Y, τ_F|_Y)` have the same
continuous linear functionals. -/
theorem continuous_linearMap_submodule_iff_flc [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) (Y : Submodule 𝕜 X) (f : Y →ₗ[𝕜] 𝕜) :
    @Continuous Y 𝕜 (@instTopologicalSpaceSubtype X (· ∈ Y) t) _ f ↔
      @Continuous Y 𝕜 (@instTopologicalSpaceSubtype X (· ∈ Y) (@flcTopology 𝕜 X _ _ _ t)) _ f := by
  rw [flcTopology_submodule_eq he Y]
  exact continuous_linearMap_iff_flc (isExtendedLocallyConvex_submodule he Y) f

/-- Continuous extension property for an elcs `(X, τ)`: every continuous linear functional `f` on
a submodule `(Y, τ|_Y)` extends to a continuous linear functional on `(X, τ)`. -/
theorem exists_continuous_linearMap_extension [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) (Y : Submodule 𝕜 X) (f : Y →ₗ[𝕜] 𝕜)
    (hf : @Continuous Y 𝕜 (@instTopologicalSpaceSubtype X (· ∈ Y) t) _ f) :
    ∃ g : X →ₗ[𝕜] 𝕜, Continuous g ∧ ∀ y : Y, g y.1 = f y := by
  have hfF : @Continuous Y 𝕜
      (@instTopologicalSpaceSubtype X (· ∈ Y) (@flcTopology 𝕜 X _ _ _ t)) _ f :=
    (continuous_linearMap_submodule_iff_flc he Y f).mp hf
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have hwsF : @WithSeminorms 𝕜 X _ _ _ _ (@continuousSeminormFamily 𝕜 X _ _ _ t)
      (@flcTopology 𝕜 X _ _ _ t) := @withSeminorms_flcTopology 𝕜 X _ _ _ t
  have hex : ∃ g : X →ₗ[𝕜] 𝕜, @Continuous X 𝕜 (@flcTopology 𝕜 X _ _ _ t) _ g ∧
      ∀ y : Y, g y.1 = f y := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    have _ : IsTopologicalAddGroup X := hlcF.1
    have _ : ContinuousSMul 𝕜 X := hlcF.2.1
    have _ : PolynormableSpace 𝕜 X := hwsF.toPolynormableSpace
    let fC : StrongDual 𝕜 Y := { toLinearMap := f, cont := hfF }
    obtain ⟨gC, hgC⟩ := StrongDual.exists_extension Y fC
    exact ⟨gC.toLinearMap, gC.continuous, hgC⟩
  rcases hex with ⟨g, hgF, hge⟩
  exact ⟨g, (continuous_linearMap_iff_flc he g).mpr hgF, hge⟩

end Subspace

section Quotient

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- Every quotient `X ⧸ Y` of an elcs `(X, τ)` equipped with the quotient topology is an elcs. -/
theorem isExtendedLocallyConvex_quotient [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) (Y : Submodule 𝕜 X) :
    IsExtendedLocallyConvex 𝕜 (X ⧸ Y) := by
  have _ : IsTopologicalAddGroup X := he.1
  rw [isExtendedLocallyConvex_iff_exists_absConvex_nhds_basis]
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _, _⟩, hUV⟩ ↦ Filter.mem_of_superset hU hUV⟩⟩
  have hpre : Y.mkQ ⁻¹' V ∈ 𝓝 (0 : X) :=
    Y.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨W, ⟨hW_nhds, hW_bal, hW_conv⟩, hWV⟩ := he.hasBasis_absConvex.mem_iff.mp hpre
  refine ⟨Y.mkQ '' W, ⟨?_, ?_, ?_⟩, image_subset_iff.mpr hWV⟩
  · have hmem : Y.mkQ '' W ∈ 𝓝 (Y.mkQ 0) := Y.isOpenMap_mkQ.image_mem_nhds hW_nhds
    simpa using hmem
  · intro a ha z hz
    rcases hz with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨a • w, hW_bal a ha (smul_mem_smul_set hw), map_smul Y.mkQ a w⟩
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    refine ⟨a • u + b • v, hW_conv hu hv ha hb hab, ?_⟩
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul, map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Helper: the quotient of a locally convex TVS by any submodule is a locally convex TVS. -/
private theorem isLocallyConvexTopology_quotient {σ : TopologicalSpace X}
    (hσ : IsLocallyConvexTopology 𝕜 X σ) (Y : Submodule 𝕜 X) :
    IsLocallyConvexTopology 𝕜 (X ⧸ Y)
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ σ Y) := by
  let _ : TopologicalSpace X := σ
  have _ : IsTopologicalAddGroup X := hσ.1
  have _ : ContinuousSMul 𝕜 X := hσ.2.1
  have _ : LocallyConvexSpace ℝ X := hσ.2.2
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have haddQ : IsTopologicalAddGroup (X ⧸ Y) := inferInstance
  have hsmulQ : ContinuousSMul 𝕜 (X ⧸ Y) := inferInstance
  have hlcQ : LocallyConvexSpace ℝ (X ⧸ Y) := by
    rw [locallyConvexSpace_iff_exists_convex_subset]
    intro z V hV
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Y z
    have hpre : Y.mkQ ⁻¹' V ∈ 𝓝 x :=
      Y.continuous_mkQ.continuousAt.preimage_mem_nhds hV
    obtain ⟨S, hS, hSc, hSV⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ X).mp inferInstance x _ hpre
    refine ⟨Y.mkQ '' S, Y.isOpenMap_mkQ.image_mem_nhds hS, ?_, image_subset_iff.mpr hSV⟩
    intro u hu v hv a b ha hb hab
    rcases hu with ⟨x₁, hx₁, rfl⟩
    rcases hv with ⟨x₂, hx₂, rfl⟩
    refine ⟨a • x₁ + b • x₂, hSc hx₁ hx₂ ha hb hab, ?_⟩
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul, map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact ⟨haddQ, hsmulQ, hlcQ⟩

/-- For an elcs `(X, τ)` with finest locally convex topology `τ_F` and any submodule `Y` of `X`,
the quotient topology `π(τ_F)` on `X / Y` equals the finest locally convex topology for
`(X / Y, π(τ))`. -/
theorem flcTopology_quotient_eq [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    (Y : Submodule 𝕜 X) :
    @QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ (@flcTopology 𝕜 X _ _ _ t) Y =
      @flcTopology 𝕜 (X ⧸ Y) _ _ _
        (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y) := by
  have hadd : IsTopologicalAddGroup X := he.1
  have hlcF := @flcTopology_isLocallyConvex 𝕜 X _ _ _ _ _ t
  have hQ_elcs : IsExtendedLocallyConvex 𝕜 (X ⧸ Y) := isExtendedLocallyConvex_quotient he Y
  have hQ_add : IsTopologicalAddGroup (X ⧸ Y) := hQ_elcs.1
  have hlc_Q : IsLocallyConvexTopology 𝕜 (X ⧸ Y)
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ (@flcTopology 𝕜 X _ _ _ t) Y) :=
    isLocallyConvexTopology_quotient hlcF Y
  have hle_Q :
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y) ≤
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ (@flcTopology 𝕜 X _ _ _ t) Y) :=
    coinduced_mono (@le_flcTopology 𝕜 X _ _ _ _ _ t hadd)
  refine le_antisymm ?_
    (@flcTopology_le_of_le 𝕜 (X ⧸ Y) _ _ _ _ _
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y) _
      hlc_Q hle_Q)
  have hlcFQ := @flcTopology_isLocallyConvex 𝕜 (X ⧸ Y) _ _ _ _ _
    (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y)
  refine topologicalSpace_le_of_nhds_zero hlc_Q.1 hlcFQ.1 fun A hA ↦ ?_
  -- Pick an absolutely convex absorbing neighborhood `U` of `0` in `(X/Y, τ_F^Q)` inside `A`.
  have hU_exists : ∃ U : Set (X ⧸ Y),
      U ∈ @nhds (X ⧸ Y) (@flcTopology 𝕜 (X ⧸ Y) _ _ _
        (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y)) 0 ∧
      Balanced 𝕜 U ∧ Convex ℝ U ∧ Absorbent ℝ U ∧ U ⊆ A := by
    let _ : TopologicalSpace (X ⧸ Y) := @flcTopology 𝕜 (X ⧸ Y) _ _ _
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y)
    have _ : IsTopologicalAddGroup (X ⧸ Y) := hlcFQ.1
    have _ : ContinuousSMul 𝕜 (X ⧸ Y) := hlcFQ.2.1
    have _ : LocallyConvexSpace ℝ (X ⧸ Y) := hlcFQ.2.2
    have _ : ContinuousSMul ℝ (X ⧸ Y) := IsScalarTower.continuousSMul 𝕜
    have _ : LocallyConvexSpace 𝕜 (X ⧸ Y) := by
      rw [locallyConvexSpace_iff_exists_convex_subset]
      intro z V hV
      obtain ⟨S, hS, hSc, hSV⟩ :=
        (locallyConvexSpace_iff_exists_convex_subset ℝ (X ⧸ Y)).mp inferInstance z V hV
      exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSV⟩
    obtain ⟨U, ⟨hU_nhds, hU_bal, hU_conv⟩, hUA⟩ :=
      (nhds_hasBasis_absConvex 𝕜 (X ⧸ Y)).mem_iff.mp hA
    exact ⟨U, hU_nhds, hU_bal, convex_RCLike_iff_convex_real.mp hU_conv,
      absorbent_nhds_zero hU_nhds, hUA⟩
  rcases hU_exists with ⟨U, hU_nhds, hU_bal, hU_conv, hU_abs, hUA⟩
  have hU_nhds_tQ : U ∈ @nhds (X ⧸ Y)
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y) 0 :=
    nhds_mono (@le_flcTopology 𝕜 (X ⧸ Y) _ _ _ _ _
      (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y) hQ_add)
      hU_nhds
  obtain ⟨V, ⟨hV_nhds, hV_bal, hV_conv⟩, hVU⟩ := hQ_elcs.hasBasis_absConvex.mem_iff.mp hU_nhds_tQ
  let W : Set X := Y.mkQ ⁻¹' V
  have hW_nhds : W ∈ @nhds X t 0 :=
    Y.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV_nhds)
  have hW_bal : Balanced 𝕜 W := by
    rintro a ha _ ⟨x, hx, rfl⟩
    change Y.mkQ (a • x) ∈ V
    rw [map_smul]
    exact hV_bal a ha (smul_mem_smul_set hx)
  have hW_conv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    change Y.mkQ (a • x + b • y) ∈ V
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul, map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hV_conv hx hy ha hb hab
  have h0W : (0 : X) ∈ W := mem_of_mem_nhds hW_nhds
  let ρW : ExtendedSeminorm 𝕜 X := minkowskiExtendedSeminorm h0W hW_bal hW_conv
  have hρW_cont : Continuous ρW :=
    (continuous_minkowskiExtendedSeminorm_iff h0W hW_bal hW_conv).mpr hW_nhds
  obtain ⟨MW, hMW_compl⟩ := Submodule.exists_isCompl ρW.finiteSubmodule
  let ρU : Seminorm 𝕜 (X ⧸ Y) := gaugeSeminorm hU_bal hU_conv hU_abs
  let μ : Seminorm 𝕜 MW := ρU.comp (Y.mkQ.comp MW.subtype)
  let e := Submodule.prodEquivOfIsCompl ρW.finiteSubmodule MW hMW_compl
  let P : Seminorm 𝕜 X :=
    ρW.toSeminormOnFinite.comp (LinearMap.fst 𝕜 ρW.finiteSubmodule MW ∘ₗ e.symm.toLinearMap) +
    μ.comp (LinearMap.snd 𝕜 ρW.finiteSubmodule MW ∘ₗ e.symm.toLinearMap)
  have hP_cont_t : Continuous P := (continuous_directSum_seminorm hρW_cont hMW_compl μ).1
  have hP_cont_F : @Continuous X ℝ (@flcTopology 𝕜 X _ _ _ t) _ P :=
    (continuous_seminorm_iff_flc he P).mp hP_cont_t
  have hball_nhdsF : P.ball 0 (1 / 2) ∈ @nhds X (@flcTopology 𝕜 X _ _ _ t) 0 := by
    have hopenF : @IsOpen X (@flcTopology 𝕜 X _ _ _ t) (P.ball 0 (1 / 2)) := by
      have heq : P.ball 0 (1 / 2) = P ⁻¹' Iio (1 / 2) := by ext x; simp
      rw [heq]
      exact @Continuous.isOpen_preimage X ℝ (@flcTopology 𝕜 X _ _ _ t) _ P hP_cont_F
        (Iio (1 / 2)) isOpen_Iio
    have h0_mem : (0 : X) ∈ P.ball 0 (1 / 2) := by simp
    exact @IsOpen.mem_nhds X (@flcTopology 𝕜 X _ _ _ t) 0 _ hopenF h0_mem
  have himg_nhds : Y.mkQ '' P.ball 0 (1 / 2) ∈
      @nhds (X ⧸ Y) (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _
        (@flcTopology 𝕜 X _ _ _ t) Y) 0 := by
    let _ : TopologicalSpace X := @flcTopology 𝕜 X _ _ _ t
    have _ : IsTopologicalAddGroup X := hlcF.1
    have hmem : Y.mkQ '' P.ball 0 (1 / 2) ∈ 𝓝 (Y.mkQ 0) :=
      Y.isOpenMap_mkQ.image_mem_nhds hball_nhdsF
    simpa using hmem
  have h0U : (0 : X ⧸ Y) ∈ U :=
    @mem_of_mem_nhds _
      (@flcTopology 𝕜 (X ⧸ Y) _ _ _ (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y))
      _ _ hU_nhds
  refine Filter.mem_of_superset himg_nhds ?_
  rintro _ ⟨x, hx, rfl⟩
  refine hUA ?_
  rw [Seminorm.mem_ball_zero] at hx
  change (ρW (e.symm x).1.1).toReal + ρU (Y.mkQ (e.symm x).2.1) < 1 / 2 at hx
  have h1 : (ρW (e.symm x).1.1).toReal < 1 / 2 := by
    linarith [apply_nonneg ρU (Y.mkQ (e.symm x).2.1)]
  have h2 : ρU (Y.mkQ (e.symm x).2.1) < 1 / 2 := by
    linarith [ENNReal.toReal_nonneg (a := ρW (e.symm x).1.1)]
  have h2xf_W : (2 : ℝ) • (e.symm x).1.1 ∈ W := by
    refine mem_of_extendedGauge_lt_one hW_bal ?_
    change ρW ((2 : ℝ) • (e.symm x).1.1) < 1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρW.map_smul_eq_mul, ← ofReal_norm,
      RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_toReal (e.symm x).1.2.ne,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have h2xf_U : (2 : ℝ) • Y.mkQ (e.symm x).1.1 ∈ U := by
    apply hVU
    have hmem : Y.mkQ ((2 : ℝ) • (e.symm x).1.1) ∈ V := h2xf_W
    rwa [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hmem
  have h2xM_U : (2 : ℝ) • Y.mkQ (e.symm x).2.1 ∈ U := by
    have hlt : gauge U ((2 : ℝ) • Y.mkQ (e.symm x).2.1) < 1 := by
      have heq_g : gauge U ((2 : ℝ) • Y.mkQ (e.symm x).2.1) = 2 * ρU (Y.mkQ (e.symm x).2.1) := by
        change ρU ((2 : ℝ) • Y.mkQ (e.symm x).2.1) = _
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact setOfPred_gauge_lt_one_subset_self hU_conv h0U hU_abs hlt
  have hx_sum : x = (e.symm x).1.1 + (e.symm x).2.1 := by
    simpa [e] using (e.apply_symm_apply x).symm
  have hcomb : Y.mkQ x =
      (1 / 2 : ℝ) • ((2 : ℝ) • Y.mkQ (e.symm x).1.1) +
      (1 / 2 : ℝ) • ((2 : ℝ) • Y.mkQ (e.symm x).2.1) := by
    rw [smul_smul, smul_smul]
    norm_num
    exact (map_add Y.mkQ (e.symm x).1.1 (e.symm x).2.1).symm ▸ congrArg Y.mkQ hx_sum
  rw [hcomb]
  exact hU_conv h2xf_U h2xM_U (by norm_num) (by norm_num) (by norm_num)

/-- On the quotient `X / Y` of an elcs `(X, τ)` by any submodule `Y`, `(X / Y, π(τ))` and
`(X / Y, π(τ_F))` have the same continuous linear functionals. -/
theorem continuous_linearMap_quotient_iff_flc [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) (Y : Submodule 𝕜 X) (f : (X ⧸ Y) →ₗ[𝕜] 𝕜) :
    @Continuous (X ⧸ Y) 𝕜
        (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ t Y) _ f ↔
      @Continuous (X ⧸ Y) 𝕜
        (@QuotientModule.Quotient.topologicalSpace 𝕜 X _ _ _ (@flcTopology 𝕜 X _ _ _ t) Y) _ f := by
  rw [flcTopology_quotient_eq he Y]
  exact continuous_linearMap_iff_flc (isExtendedLocallyConvex_quotient he Y) f

end Quotient

section Product

variable {𝕜 ι : Type*} [RCLike 𝕜] {X : ι → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)] [∀ i, Module ℝ (X i)]
  [∀ i, IsScalarTower ℝ 𝕜 (X i)]

/-- An arbitrary product of extended locally convex spaces is an extended locally convex space. -/
theorem isExtendedLocallyConvex_pi [t : ∀ i, TopologicalSpace (X i)]
    (he : ∀ i, IsExtendedLocallyConvex 𝕜 (X i)) :
    IsExtendedLocallyConvex 𝕜 (∀ i, X i) := by
  have _ : ∀ i, IsTopologicalAddGroup (X i) := fun i ↦ (he i).1
  rw [isExtendedLocallyConvex_iff_exists_absConvex_nhds_basis]
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _, _⟩, hUV⟩ ↦ Filter.mem_of_superset hU hUV⟩⟩
  rw [nhds_pi, Filter.mem_pi] at hV
  rcases hV with ⟨I, hIfin, W, hW, hWV⟩
  have hchoice : ∀ i : I, ∃ U : Set (X i.1),
      U ∈ 𝓝 (0 : X i.1) ∧ Balanced 𝕜 U ∧ Convex ℝ U ∧ U ⊆ W i.1 := fun i ↦ by
    obtain ⟨U, ⟨hU1, hU2, hU3⟩, hUW⟩ := (he i.1).hasBasis_absConvex.mem_iff.mp (hW i.1)
    exact ⟨U, hU1, hU2, hU3, hUW⟩
  choose U hU_nhds hU_bal hU_conv hUW using hchoice
  classical
  let U' : ∀ i : ι, Set (X i) := fun i ↦ if hi : i ∈ I then U ⟨i, hi⟩ else Set.univ
  refine ⟨Set.pi I U', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [nhds_pi, Filter.mem_pi]
    refine ⟨I, hIfin, U', fun i ↦ ?_, Subset.rfl⟩
    by_cases hi : i ∈ I
    · simpa [U', hi] using hU_nhds ⟨i, hi⟩
    · simp [U', hi]
  · intro a ha y hy
    rcases hy with ⟨x, hx, rfl⟩
    intro i hi
    have hxi : x i ∈ U ⟨i, hi⟩ := by simpa [U', hi] using hx i hi
    simpa [U', hi] using hU_bal ⟨i, hi⟩ a ha (smul_mem_smul_set hxi)
  · intro x hx y hy a b ha hb hab i hi
    have hxi : x i ∈ U ⟨i, hi⟩ := by simpa [U', hi] using hx i hi
    have hyi : y i ∈ U ⟨i, hi⟩ := by simpa [U', hi] using hy i hi
    simpa [U', hi] using hU_conv ⟨i, hi⟩ hxi hyi ha hb hab
  · refine (Set.pi_mono fun i hi ↦ ?_).trans hWV
    simpa [U', hi] using hUW ⟨i, hi⟩

/-- For any family `{(X_i, τ_i) : i ∈ I}` of elcs with finest locally convex topologies `τ_{F_i}`,
the product topology `∏_i τ_{F_i}` equals the finest locally convex topology for the product elcs
`(∏_i X_i, ∏_i τ_i)`. -/
theorem flcTopology_pi_eq [t : ∀ i, TopologicalSpace (X i)]
    (he : ∀ i, IsExtendedLocallyConvex 𝕜 (X i)) :
    (@Pi.topologicalSpace ι X fun i ↦ @flcTopology 𝕜 (X i) _ _ _ (t i)) =
      @flcTopology 𝕜 (∀ i, X i) _ _ _ (@Pi.topologicalSpace ι X t) := by
  classical
  have hadd : ∀ i, IsTopologicalAddGroup (X i) := fun i ↦ (he i).1
  have hlcF : ∀ i, IsLocallyConvexTopology 𝕜 (X i) (@flcTopology 𝕜 (X i) _ _ _ (t i)) :=
    fun i ↦ @flcTopology_isLocallyConvex 𝕜 (X i) _ _ _ _ _ (t i)
  have hpi_elcs : IsExtendedLocallyConvex 𝕜 (∀ i, X i) := isExtendedLocallyConvex_pi he
  have hpi_add : IsTopologicalAddGroup (∀ i, X i) := hpi_elcs.1
  let τprodF : TopologicalSpace (∀ i, X i) :=
    @Pi.topologicalSpace ι X fun i ↦ @flcTopology 𝕜 (X i) _ _ _ (t i)
  have hlc_prodF : IsLocallyConvexTopology 𝕜 (∀ i, X i) τprodF := by
    let _ : ∀ i, TopologicalSpace (X i) := fun i ↦ @flcTopology 𝕜 (X i) _ _ _ (t i)
    have _ : ∀ i, IsTopologicalAddGroup (X i) := fun i ↦ (hlcF i).1
    have _ : ∀ i, ContinuousSMul 𝕜 (X i) := fun i ↦ (hlcF i).2.1
    have _ : ∀ i, LocallyConvexSpace ℝ (X i) := fun i ↦ (hlcF i).2.2
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hle_prod : (@Pi.topologicalSpace ι X t) ≤ τprodF := by
    refine le_iInf fun i ↦ ?_
    exact (iInf_le _ i).trans (induced_mono (@le_flcTopology 𝕜 (X i) _ _ _ _ _ (t i) (hadd i)))
  refine le_antisymm ?_
    (@flcTopology_le_of_le 𝕜 (∀ i, X i) _ _ _ _ _ (@Pi.topologicalSpace ι X t) τprodF
      hlc_prodF hle_prod)
  have hlcFP := @flcTopology_isLocallyConvex 𝕜 (∀ i, X i) _ _ _ _ _ (@Pi.topologicalSpace ι X t)
  refine topologicalSpace_le_of_nhds_zero hlc_prodF.1 hlcFP.1 fun A hA ↦ ?_
  -- Pick an absolutely convex absorbing neighborhood `U` of `0` in `(∏ X_i, τ_F)` inside `A`.
  have hU_exists : ∃ U : Set (∀ i, X i),
      U ∈ @nhds (∀ i, X i) (@flcTopology 𝕜 (∀ i, X i) _ _ _ (@Pi.topologicalSpace ι X t)) 0 ∧
      Balanced 𝕜 U ∧ Convex ℝ U ∧ Absorbent ℝ U ∧ U ⊆ A := by
    let _ : TopologicalSpace (∀ i, X i) :=
      @flcTopology 𝕜 (∀ i, X i) _ _ _ (@Pi.topologicalSpace ι X t)
    have _ : IsTopologicalAddGroup (∀ i, X i) := hlcFP.1
    have _ : ContinuousSMul 𝕜 (∀ i, X i) := hlcFP.2.1
    have _ : LocallyConvexSpace ℝ (∀ i, X i) := hlcFP.2.2
    have _ : ContinuousSMul ℝ (∀ i, X i) := IsScalarTower.continuousSMul 𝕜
    have _ : LocallyConvexSpace 𝕜 (∀ i, X i) := by
      rw [locallyConvexSpace_iff_exists_convex_subset]
      intro x V hV
      obtain ⟨S, hS, hSc, hSV⟩ :=
        (locallyConvexSpace_iff_exists_convex_subset ℝ (∀ i, X i)).mp inferInstance x V hV
      exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSV⟩
    obtain ⟨U, ⟨hU_nhds, hU_bal, hU_conv⟩, hUA⟩ :=
      (nhds_hasBasis_absConvex 𝕜 (∀ i, X i)).mem_iff.mp hA
    exact ⟨U, hU_nhds, hU_bal, convex_RCLike_iff_convex_real.mp hU_conv,
      absorbent_nhds_zero hU_nhds, hUA⟩
  rcases hU_exists with ⟨U, hU_nhds, hU_bal, hU_conv, hU_abs, hUA⟩
  have hU_nhds_t : U ∈ @nhds (∀ i, X i) (@Pi.topologicalSpace ι X t) 0 :=
    nhds_mono (@le_flcTopology 𝕜 (∀ i, X i) _ _ _ _ _ (@Pi.topologicalSpace ι X t) hpi_add)
      hU_nhds
  rw [nhds_pi, Filter.mem_pi] at hU_nhds_t
  rcases hU_nhds_t with ⟨I, hIfin, W, hW, hWU⟩
  have hchoice : ∀ i : I, ∃ V : Set (X i.1),
      V ∈ @nhds (X i.1) (t i.1) 0 ∧ Balanced 𝕜 V ∧ Convex ℝ V ∧ V ⊆ W i.1 := fun i ↦ by
    obtain ⟨V, ⟨hV1, hV2, hV3⟩, hVW⟩ := (he i.1).hasBasis_absConvex.mem_iff.mp (hW i.1)
    exact ⟨V, hV1, hV2, hV3, hVW⟩
  choose V hV_nhds hV_bal hV_conv hVW using hchoice
  let sI : Finset ι := hIfin.toFinset
  by_cases hsI : sI.Nonempty
  · let N : ℕ := sI.card
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hsI.card_pos
    let ρU : Seminorm 𝕜 (∀ i, X i) := gaugeSeminorm hU_bal hU_conv hU_abs
    -- For each `i ∈ I`, build the continuous seminorm `P_i` on `(X_i, τ_{F_i})`.
    let ρV : ∀ i : I, ExtendedSeminorm 𝕜 (X i.1) := fun i ↦
      minkowskiExtendedSeminorm (mem_of_mem_nhds (hV_nhds i)) (hV_bal i) (hV_conv i)
    have hρV_cont : ∀ i : I, @Continuous (X i.1) ℝ≥0∞ (t i.1) _ (ρV i) := fun i ↦
      (continuous_minkowskiExtendedSeminorm_iff
        (mem_of_mem_nhds (hV_nhds i)) (hV_bal i) (hV_conv i)).mpr (hV_nhds i)
    have hM_exists : ∀ i : I, ∃ M : Submodule 𝕜 (X i.1), IsCompl (ρV i).finiteSubmodule M :=
      fun i ↦ Submodule.exists_isCompl (ρV i).finiteSubmodule
    choose M hM_compl using hM_exists
    let single : ∀ i : ι, X i →ₗ[𝕜] (∀ j, X j) := fun i ↦ LinearMap.single 𝕜 X i
    let eI : ∀ i : I, ((ρV i).finiteSubmodule × M i) ≃ₗ[𝕜] X i.1 := fun i ↦
      Submodule.prodEquivOfIsCompl (ρV i).finiteSubmodule (M i) (hM_compl i)
    let P : ∀ i : I, Seminorm 𝕜 (X i.1) := fun i ↦
      (ρV i).toSeminormOnFinite.comp
        (LinearMap.fst 𝕜 (ρV i).finiteSubmodule (M i) ∘ₗ (eI i).symm.toLinearMap) +
      (ρU.comp ((single i.1).comp (M i).subtype)).comp
        (LinearMap.snd 𝕜 (ρV i).finiteSubmodule (M i) ∘ₗ (eI i).symm.toLinearMap)
    have hP_cont_F :
        ∀ i : I, @Continuous (X i.1) ℝ (@flcTopology 𝕜 (X i.1) _ _ _ (t i.1)) _ (P i) :=
      fun i ↦
        (continuous_seminorm_iff_flc (he i.1) (P i)).mp
          (continuous_directSum_seminorm (hρV_cont i) (hM_compl i)
            (ρU.comp ((single i.1).comp (M i).subtype))).1
    -- Neighborhood `{y | ∀ i ∈ I, P i (y i) < 1 / (2 * N)}` in `τprodF`.
    let B_set : ∀ i : ι, Set (X i) := fun i ↦
      if hi : i ∈ I then (P ⟨i, hi⟩).ball 0 (1 / (2 * N)) else Set.univ
    have hB_nhds : Set.pi I B_set ∈ @nhds (∀ i, X i) τprodF 0 := by
      let _ : ∀ i, TopologicalSpace (X i) := fun i ↦ @flcTopology 𝕜 (X i) _ _ _ (t i)
      rw [nhds_pi, Filter.mem_pi]
      refine ⟨I, hIfin, B_set, fun i ↦ ?_, Subset.rfl⟩
      by_cases hi : i ∈ I
      · simp only [B_set, hi, ↓reduceDIte]
        have hopen : IsOpen ((P ⟨i, hi⟩).ball 0 (1 / (2 * N))) := by
          have heq : (P ⟨i, hi⟩).ball 0 (1 / (2 * N)) = (P ⟨i, hi⟩) ⁻¹' Iio (1 / (2 * N)) := by
            ext z; simp
          rw [heq]
          exact (hP_cont_F ⟨i, hi⟩).isOpen_preimage (Iio _) isOpen_Iio
        exact hopen.mem_nhds
          (by simpa [Seminorm.mem_ball_zero] using (by positivity : (0 : ℝ) < 1 / (2 * N)))
      · simp [B_set, hi]
    have h0U : (0 : ∀ i, X i) ∈ U :=
      @mem_of_mem_nhds _
        (@flcTopology 𝕜 (∀ i, X i) _ _ _ (@Pi.topologicalSpace ι X t)) _ _ hU_nhds
    refine Filter.mem_of_superset hB_nhds fun y hy ↦ hUA ?_
    -- Split `y = u + w` on `I` via `eI`, and off `I` set `u i = y i`, `w i = 0`.
    let u : ∀ i, X i := fun i ↦ if hi : i ∈ I then ((eI ⟨i, hi⟩).symm (y i)).1.1 else y i
    let w : ∀ i, X i := fun i ↦ if hi : i ∈ I then ((eI ⟨i, hi⟩).symm (y i)).2.1 else 0
    have hy_eq : y = u + w := by
      ext i
      by_cases hi : i ∈ I
      · simp only [Pi.add_apply, u, w, hi, ↓reduceDIte]
        simpa [eI] using ((eI ⟨i, hi⟩).apply_symm_apply (y i)).symm
      · simp [u, w, hi]
    -- Show `(2 : ℝ) • u ∈ U` (since `u i ∈ (1 / (2 * N)) • V i ⊆ (1 / 2) • V i` for `i ∈ I`).
    have h2u_U : (2 : ℝ) • u ∈ U := by
      apply hWU
      intro i hi
      apply hVW ⟨i, hi⟩
      have hyi : P ⟨i, hi⟩ (y i) < 1 / (2 * N) := by simpa [B_set, hi] using hy i hi
      change (ρV ⟨i, hi⟩ ((eI ⟨i, hi⟩).symm (y i)).1.1).toReal +
        ρU (single i ((eI ⟨i, hi⟩).symm (y i)).2.1) < 1 / (2 * N) at hyi
      have h1 : (ρV ⟨i, hi⟩ ((eI ⟨i, hi⟩).symm (y i)).1.1).toReal < 1 / (2 * N) := by
        linarith [apply_nonneg ρU (single i ((eI ⟨i, hi⟩).symm (y i)).2.1)]
      have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hsI.card_pos
      have h1' : (ρV ⟨i, hi⟩ ((eI ⟨i, hi⟩).symm (y i)).1.1).toReal < 1 / 2 := by
        have hle : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hmemV : (2 : ℝ) • ((eI ⟨i, hi⟩).symm (y i)).1.1 ∈ V ⟨i, hi⟩ := by
        refine mem_of_extendedGauge_lt_one (hV_bal ⟨i, hi⟩) ?_
        change ρV ⟨i, hi⟩ ((2 : ℝ) • ((eI ⟨i, hi⟩).symm (y i)).1.1) < 1
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), (ρV ⟨i, hi⟩).map_smul_eq_mul, ← ofReal_norm,
          RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          ← ENNReal.ofReal_toReal ((eI ⟨i, hi⟩).symm (y i)).1.2.ne,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
      simpa [u, hi] using hmemV
    -- Show `(2 : ℝ) • w ∈ U` by summing `N` single-coordinate vectors with `ρU < 1 / (2 * N)`.
    have h2w_U : (2 : ℝ) • w ∈ U := by
      have hw_sum : w = ∑ i ∈ sI, single i (w i) := by
        ext j
        rw [Finset.sum_apply]
        by_cases hj : j ∈ I
        · have hjs : j ∈ sI := hIfin.mem_toFinset.mpr hj
          rw [Finset.sum_eq_single j]
          · simp [single]
          · intro b _ hbj
            simp [single, LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hbj)]
          · intro hnot; exact absurd hjs hnot
        · have hwj0 : w j = 0 := by simp [w, hj]
          rw [hwj0, Finset.sum_eq_zero]
          intro b hb
          have hbj : j ≠ b := fun h ↦ hj (h ▸ hIfin.mem_toFinset.mp hb)
          simp [single, LinearMap.single_apply, Pi.single_eq_of_ne hbj]
      have hρU_w : ρU ((2 : ℝ) • w) < 1 := by
        have hsum_le : ∀ (t' : Finset ι) (g : ι → (∀ j, X j)),
            ρU (∑ i ∈ t', g i) ≤ ∑ i ∈ t', ρU (g i) := by
          intro t' g
          induction t' using Finset.induction_on with
          | empty => simp
          | insert a t' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (map_add_le_add ρU _ _).trans (add_le_add_right ih _)
        have hlt_term : ∀ i ∈ sI, ρU (single i (w i)) < 1 / (2 * N) := by
          intro i hi
          have hiI : i ∈ I := hIfin.mem_toFinset.mp hi
          have hyi : P ⟨i, hiI⟩ (y i) < 1 / (2 * N) := by simpa [B_set, hiI] using hy i hiI
          change (ρV ⟨i, hiI⟩ ((eI ⟨i, hiI⟩).symm (y i)).1.1).toReal +
            ρU (single i ((eI ⟨i, hiI⟩).symm (y i)).2.1) < 1 / (2 * N) at hyi
          have hwi : w i = ((eI ⟨i, hiI⟩).symm (y i)).2.1 := by simp [w, hiI]
          rw [hwi]
          linarith [ENNReal.toReal_nonneg (a := ρV ⟨i, hiI⟩ ((eI ⟨i, hiI⟩).symm (y i)).1.1)]
        have hsum_lt : ∑ i ∈ sI, ρU (single i (w i)) < ∑ _i ∈ sI, (1 / (2 * (N : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hsI hlt_term
        have hconst_sum : (∑ _i ∈ sI, (1 / (2 * (N : ℝ)))) = 1 / 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          change (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2
          field_simp [hN_pos.ne']
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), hw_sum]
        have h1 := hsum_le sI (fun i ↦ single i (w i))
        linarith
      exact setOfPred_gauge_lt_one_subset_self hU_conv h0U hU_abs hρU_w
    have hcomb : y = (1 / 2 : ℝ) • ((2 : ℝ) • u) + (1 / 2 : ℝ) • ((2 : ℝ) • w) := by
      rw [smul_smul, smul_smul]
      norm_num
      exact hy_eq
    rw [hcomb]
    exact hU_conv h2u_U h2w_U (by norm_num) (by norm_num) (by norm_num)
  · -- When `I = ∅`, `Set.pi I W = univ ⊆ U ⊆ A`, so `A = univ ∈ 𝓝 0`.
    have hI_empty : I = ∅ := by
      ext i
      simp only [mem_empty_iff_false, iff_false]
      intro hi
      exact hsI ⟨i, hIfin.mem_toFinset.mpr hi⟩
    have huniv_sub : (Set.univ : Set (∀ i, X i)) ⊆ A := by
      have h1 : Set.pi I W = Set.univ := by rw [hI_empty, Set.empty_pi]
      exact (h1 ▸ hWU).trans hUA
    exact Filter.mem_of_superset Filter.univ_mem huniv_sub

/-- On a product of elcs `(∏_i X_i, ∏_i τ_i)`, the product of finest locally convex topologies
`∏_i τ_{F_i}` has the same continuous linear functionals as `∏_i τ_i`. -/
theorem continuous_linearMap_pi_iff_flc [t : ∀ i, TopologicalSpace (X i)]
    (he : ∀ i, IsExtendedLocallyConvex 𝕜 (X i)) (f : (∀ i, X i) →ₗ[𝕜] 𝕜) :
    @Continuous (∀ i, X i) 𝕜 (@Pi.topologicalSpace ι X t) _ f ↔
      @Continuous (∀ i, X i) 𝕜
        (@Pi.topologicalSpace ι X fun i ↦ @flcTopology 𝕜 (X i) _ _ _ (t i)) _ f := by
  rw [flcTopology_pi_eq he]
  exact continuous_linearMap_iff_flc (isExtendedLocallyConvex_pi he) f

end Product

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
