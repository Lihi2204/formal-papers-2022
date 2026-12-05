module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04509.ExampleAmbient
public import Papers.arxiv_2210_04509.ExampleModel

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Example 1: A Proper SASI-Lightlike Submanifold of `ℝ¹²₂`

This module instantiates `SASISubmanifold` (`ex1SASI`) on the Example 1 tangent model
`ex1LinearMap : ℝ⁷ → ℝ¹²₂` (`arXiv:2210.04509v1`, `main.tex:485-564`), proves properness
(`ex1SASI_isProper`), and records `erratum_example1_W2_sign` for the sign discrepancy in `W₂`
at `main.tex:541`.

## Main declarations

- `Papers.arxiv_2210_04509.ex1SASI`, `ex1SASI_isProper`: full `SASISubmanifold` instantiation
  and properness witness.
- `Papers.arxiv_2210_04509.erratum_example1_W2_sign`: sign discrepancy in `W₂` (`main.tex:541`).

## Formalization Notes

- `main.tex:541`: For `F₇ = -sin l ∂x₉ + cos l ∂x₁₀`, `\bar{J} F₇ = -cos l ∂x₉ - sin l ∂x₁₀`,
  whereas `W₂` is printed as `-cos l ∂x₉ + sin l ∂x₁₀` (`erratum_example1_W2_sign`).
-/

public section

open Bundle FiberBundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

theorem ex1_ortho_D_Dstar_aux :
    ∀ u ∈ ex1DSub, ∀ v ∈ ex1DstarSub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
  simp

theorem ex1_ortho_D_D0_aux :
    ∀ u ∈ ex1DSub, ∀ v ∈ ex1D0Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
  simp

theorem ex1_ortho_D_D1_aux :
    ∀ u ∈ ex1DSub, ∀ v ∈ ex1D1Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
  simp

theorem ex1_ortho_Dstar_D0_aux :
    ∀ u ∈ ex1DstarSub, ∀ v ∈ ex1D0Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_ortho_Dstar_D1_aux :
    ∀ u ∈ ex1DstarSub, ∀ v ∈ ex1D1Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_ortho_D0_D1_aux :
    ∀ u ∈ ex1D0Sub, ∀ v ∈ ex1D1Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_rad_inv_aux :
    ∀ ξ ∈ ex1RadSub, ∃ η ∈ ex1RadSub, indefR12J₀ (ex1LinearMap ξ) = ex1LinearMap η := by
  intro ξ hξ
  rw [Submodule.mem_span_pair] at hξ; rcases hξ with ⟨a, b, rfl⟩
  refine ⟨-b • e7 0 + a • e7 1,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
  rw [indefR12J₀_apply]
  ext i; fin_cases i <;> simp

theorem ex1_D_inv_aux :
    ∀ u ∈ ex1DSub, ∃ v ∈ ex1DSub, indefR12J₀ (ex1LinearMap u) = ex1LinearMap v := by
  intro u hu
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  refine ⟨-b • e7 4 + a • e7 5,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
  rw [indefR12J₀_apply]
  ext i; fin_cases i <;> simp

theorem ex1_Dstar_antiInv_aux :
    ∀ u ∈ ex1DstarSub, indefR12J₀ (ex1LinearMap u) ∈ ex1ScreenTransvSub := by
  intro u hu
  rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
  have hJ : indefR12J₀ (ex1LinearMap (a • e7 6)) = a • ex1W2 0 := by
    rw [indefR12J₀_apply]
    ext i; fin_cases i <;> simp
  rw [hJ]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_ortho_JDstar_D2_aux :
    ∀ u ∈ Submodule.map indefR12J₀.toLinearMap
        (Submodule.map ex1LinearMap.toLinearMap ex1DstarSub),
      ∀ v ∈ ex1D2Sub, indefR12Bilin u v = 0 := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ v hv
  change w ∈ Submodule.span ℝ {e7 6} at hw
  rw [Submodule.mem_span_singleton] at hw hv
  rcases hw with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  rw [ContinuousLinearMap.coe_coe, indefR12J₀_apply]
  simp

theorem ex1_ortho_JDstar_D3_aux :
    ∀ u ∈ Submodule.map indefR12J₀.toLinearMap
        (Submodule.map ex1LinearMap.toLinearMap ex1DstarSub),
      ∀ v ∈ ex1D3Sub, indefR12Bilin u v = 0 := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ v hv
  change w ∈ Submodule.span ℝ {e7 6} at hw
  rw [Submodule.mem_span_singleton] at hw hv
  rcases hw with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  rw [ContinuousLinearMap.coe_coe, indefR12J₀_apply]
  simp

theorem ex1_ortho_D2_D3_aux :
    ∀ u ∈ ex1D2Sub, ∀ v ∈ ex1D3Sub, indefR12Bilin u v = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_sup_screenTransv_eq_aux :
    Submodule.map indefR12J₀.toLinearMap
        (Submodule.map ex1LinearMap.toLinearMap ex1DstarSub) ⊔ (ex1D2Sub ⊔ ex1D3Sub) =
      ex1ScreenTransvSub := by
  congr 1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change w ∈ Submodule.span ℝ {e7 6} at hw
    rw [Submodule.mem_span_singleton] at hw; rcases hw with ⟨a, rfl⟩
    change indefR12J₀ (ex1LinearMap (a • e7 6)) ∈ ex1JDstarSub
    have hJ : indefR12J₀ (ex1LinearMap (a • e7 6)) = a • ex1W2 0 := by
      rw [indefR12J₀_apply]
      ext i; fin_cases i <;> simp
    rw [hJ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro z hz
    rw [Submodule.mem_span_singleton] at hz; rcases hz with ⟨a, rfl⟩
    refine ⟨ex1LinearMap (a • e7 6),
      ⟨a • e7 6, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩, ?_⟩
    rw [ContinuousLinearMap.coe_coe, indefR12J₀_apply]
    ext i; fin_cases i <;> simp

theorem ex1_J_D0_aux :
    ∀ u ∈ ex1D0Sub,
      indefR12J₀ (ex1LinearMap u) ∈ Submodule.map ex1LinearMap.toLinearMap ex1D1Sub ⊔ ex1D2Sub := by
  intro u hu
  rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
  have hJ : indefR12J₀ (ex1LinearMap (a • e7 2)) =
      ex1LinearMap ((a * (Real.pi / 2)⁻¹) • e7 3) + a • ex1W1 (Real.pi / 2) := by
    rw [indefR12J₀_apply]
    ext i; fin_cases i <;> simp; field_simp [Real.pi_ne_zero]
  rw [hJ]
  exact Submodule.add_mem_sup
    ⟨(a * (Real.pi / 2)⁻¹) • e7 3, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_J_D1_aux :
    ∀ u ∈ ex1D1Sub,
      indefR12J₀ (ex1LinearMap u) ∈ Submodule.map ex1LinearMap.toLinearMap ex1D0Sub ⊔ ex1D3Sub := by
  intro u hu
  rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
  have hJ : indefR12J₀ (ex1LinearMap (a • e7 3)) =
      ex1LinearMap (-(a * (Real.pi / 4)) • e7 2) + (a * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 := by
    rw [indefR12J₀_apply]
    ext i; fin_cases i <;> simp; ring
  rw [hJ]
  exact Submodule.add_mem_sup
    ⟨-(a * (Real.pi / 4)) • e7 2, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_ltr_inv_aux :
    ∀ N₁ ∈ ex1LtrSub, indefR12J₀ N₁ ∈ ex1LtrSub := by
  intro N₁ hN
  rw [Submodule.mem_span_pair] at hN; rcases hN with ⟨a, b, rfl⟩
  have h1 : indefR12J₀ (ex1N1 0) = ex1N2 0 :=
    (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.1
  have h2 : indefR12J₀ (ex1N2 0) = -ex1N1 0 := by
    have := congrArg indefR12J₀ h1
    rw [indefR12J₀_sq] at this
    exact this.symm
  rw [map_add, map_smul, map_smul, h1, h2, smul_neg]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_J_D2_aux :
    ∀ Z ∈ ex1D2Sub,
      indefR12J₀ Z ∈ Submodule.map ex1LinearMap.toLinearMap ex1D0Sub ⊔ ex1D3Sub := by
  intro Z hZ
  rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
  have h1 : indefR12J₀ (ex1W1 (Real.pi / 2)) =
      -(1 / 2 : ℝ) • ex1F3 (Real.pi / 2) 0 - (1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0 :=
    (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.2.2.2.1
  rw [map_smul, h1, smul_sub, sub_eq_add_neg, smul_smul, smul_smul, ← ex1LinearMap_e7_2,
    ← map_smul, ← neg_smul]
  exact Submodule.add_mem_sup
    ⟨(a * -(1 / 2 : ℝ)) • e7 2,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem ex1_J_D3_aux :
    ∀ Z ∈ ex1D3Sub,
      indefR12J₀ Z ∈ Submodule.map ex1LinearMap.toLinearMap ex1D1Sub ⊔ ex1D2Sub := by
  intro Z hZ
  rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
  have h1 : indefR12J₀ (ex1W3 (Real.pi / 2) 0) =
      ex1W1 (Real.pi / 2) - (Real.pi / 2)⁻¹ • ex1F4 (Real.pi / 2) 0 :=
    (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.2.2.2.2
  rw [map_smul, h1, smul_sub, sub_eq_add_neg, add_comm, smul_smul, ← ex1LinearMap_e7_3,
    ← neg_smul, ← mul_neg, ← map_smul]
  exact Submodule.add_mem_sup
    ⟨(a * -(Real.pi / 2)⁻¹) • e7 3,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem ex1_J_Dplus_decomp (a b : ℝ) :
    indefR12J₀ (ex1LinearMap (a • e7 2 + b • e7 3)) =
      ex1LinearMap ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2) +
        (a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) := by
  rw [indefR12J₀_apply]
  ext i; fin_cases i
  all_goals
    rw [ex1LinearMap_apply, ex1LinearMap_apply]
    simp
  all_goals
    field_simp [Real.pi_ne_zero]
  ring

theorem ex1_tanProj_apply (x : V7) (v : V7) (Z : V12) (hZ : Z ∈ ex1ScreenTransvSub) :
    tangentV7ToV7 (ex1Lightlike.tanProj x (v12ToTangentV12 (ex1LinearMap x)
      (ex1LinearMap v + Z))) = v := by
  have h1 : ex1Lightlike.tanProj x
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z) = v7ToTangentV7 x v := by
    rw [map_add, ex1Lightlike.tanProj_mfderiv,
      ex1Lightlike.tanProj_of_mem_screenTransversal x (Z := v12ToTangentV12 (ex1LinearMap x) Z) hZ,
      add_zero]
  have h2 : v12ToTangentV12 (ex1LinearMap x) (ex1LinearMap v + Z) =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z := by
    rw [mfderiv_ex1LinearMap]
    rfl
  rw [h2, h1]
  rfl

theorem ex1_screenTransvProj_apply (x : V7) (v : V7) (Z : V12) (hZ : Z ∈ ex1ScreenTransvSub) :
    tangentV12ToV12 ((ex1Lightlike.screenTransvProj x (v12ToTangentV12 (ex1LinearMap x)
      (ex1LinearMap v + Z)) : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x))) = Z := by
  have h1 : ex1Lightlike.screenTransvProj x
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z) =
      (⟨v12ToTangentV12 (ex1LinearMap x) Z, hZ⟩ : ↥(ex1Lightlike.screenTransversal x)) := by
    apply Subtype.ext
    rw [map_add, Submodule.coe_add, ex1Lightlike.screenTransvProj_mfderiv, zero_add]
    exact ex1Lightlike.screenTransvProj_of_mem_screenTransversal x
      (Z := v12ToTangentV12 (ex1LinearMap x) Z) hZ
  have h2 : v12ToTangentV12 (ex1LinearMap x) (ex1LinearMap v + Z) =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z := by
    rw [mfderiv_ex1LinearMap]
    rfl
  rw [h2, h1]
  rfl

/-- Full `SASISubmanifold` instantiation for Example 1 (`main.tex:485-564`). -/
@[expose] def ex1SASI : SASISubmanifold ex1Lightlike indefR12IsKaehler where
  D _ := ex1DSub
  Dstar _ := ex1DstarSub
  D0 _ := ex1D0Sub
  D1 _ := ex1D1Sub
  D2 _ := ex1D2Sub
  D3 _ := ex1D3Sub
  D_le_screen _ := le_sup_of_le_left le_sup_left
  Dstar_le_screen _ := le_sup_of_le_left le_sup_right
  D0_le_screen _ := le_sup_of_le_right le_sup_left
  D1_le_screen _ := le_sup_of_le_right le_sup_right
  D2_le_screenTransversal _ := le_sup_of_le_right le_sup_left
  D3_le_screenTransversal _ := le_sup_of_le_right le_sup_right
  sup_screen_eq _ := rfl
  ortho_D_Dstar x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D_Dstar_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_D_D0 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D_D0_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_D_D1 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D_D1_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_Dstar_D0 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_Dstar_D0_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_Dstar_D1 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_Dstar_D1_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_D0_D1 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D0_D1_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  sup_screenTransversal_eq _ := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap, ex1Lightlike_screenTransversal]
    exact ex1_sup_screenTransv_eq_aux
  ortho_D2_D3 x {u v} hu hv := by
    rw [ex1_ambientMetric_eq]
    exact ex1_ortho_D2_D3_aux (tangentV12ToV12 u) hu (tangentV12ToV12 v) hv
  D_invariant _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_D_inv_aux (tangentV7ToV7 u) hu
  Dstar_antiInvariant _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap, ex1Lightlike_screenTransversal]
    exact ex1_Dstar_antiInv_aux (tangentV7ToV7 u) hu
  rad_invariant x {ξ} hξ := by
    have hrad := congrFun ex1_rad_eq x
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    obtain ⟨η, hη, heq⟩ := ex1_rad_inv_aux (tangentV7ToV7 ξ) (hrad ▸ hξ)
    exact ⟨v7ToTangentV7 x η, hrad.symm ▸ hη, heq⟩
  ltr_invariant _ {N₁} hN := by
    simp only [indefR12J_toEndomorphism]
    exact ex1_ltr_inv_aux (tangentV12ToV12 N₁) hN
  J_D0_subset _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D0_aux (tangentV7ToV7 u) hu
  J_D1_subset _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D1_aux (tangentV7ToV7 u) hu
  J_D2_subset _ {Z} hZ := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D2_aux (tangentV12ToV12 Z) hZ
  J_D3_subset _ {Z} hZ := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D3_aux (tangentV12ToV12 Z) hZ
  mu_subset_transvJ_Dplus x {Z} hZ := by
    have hZ₀ : tangentV12ToV12 Z ∈ ex1D2Sub ⊔ ex1D3Sub := hZ
    rcases Submodule.mem_sup.mp hZ₀ with ⟨Z2, hZ2, Z3, hZ3, hZeq⟩
    rw [Submodule.mem_span_singleton] at hZ2 hZ3
    rcases hZ2 with ⟨a, rfl⟩; rcases hZ3 with ⟨b, rfl⟩
    let w₀ : V7 := a • e7 2 + (b * (Real.pi / 4)⁻¹) • e7 3
    have hw₀ : w₀ ∈ ex1D0Sub ⊔ ex1D1Sub :=
      Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    refine ⟨v7ToTangentV7 x w₀, hw₀, ?_⟩
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    have hmem : a • ex1W1 (Real.pi / 2) +
        (b * (Real.pi / 4)⁻¹ * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈ ex1ScreenTransvSub :=
      Submodule.mem_sup_right
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hp := ex1_screenTransvProj_apply x
      ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)⁻¹ * (Real.pi / 4)) • e7 2)
      (a • ex1W1 (Real.pi / 2) +
        (b * (Real.pi / 4)⁻¹ * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
    change tangentV12ToV12 ((ex1Lightlike.screenTransvProj x (v12ToTangentV12 (ex1LinearMap x)
      (indefR12J₀ (ex1LinearMap w₀))) : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x))) =
      tangentV12ToV12 Z
    rw [show w₀ = a • e7 2 + (b * (Real.pi / 4)⁻¹) • e7 3 from rfl, ex1_J_Dplus_decomp, hp,
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, hZeq]
  tanJ_ne_zero_of_mem_Dplus x {u} hu hne := by
    have hu₀ : tangentV7ToV7 u ∈ ex1D0Sub ⊔ ex1D1Sub := hu
    rcases Submodule.mem_sup.mp hu₀ with ⟨u0, hu0, u1, hu1, hEq⟩
    rw [Submodule.mem_span_singleton] at hu0 hu1
    rcases hu0 with ⟨a, rfl⟩; rcases hu1 with ⟨b, rfl⟩
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    have hmem : a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈
        ex1ScreenTransvSub :=
      Submodule.mem_sup_right
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hp := ex1_tanProj_apply x
      ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2)
      (a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
    intro h0
    have h0' : tangentV7ToV7 (ex1Lightlike.tanProj x (v12ToTangentV12 (ex1LinearMap x)
        (indefR12J₀ (ex1LinearMap (tangentV7ToV7 u))))) = 0 :=
      congrArg tangentV7ToV7 h0
    rw [← hEq, ex1_J_Dplus_decomp, hp] at h0'
    have h2 : (((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2 : V7) 2) = 0 :=
      congrFun (congrArg WithLp.ofLp h0') 2
    have h3 : (((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2 : V7) 3) = 0 :=
      congrFun (congrArg WithLp.ofLp h0') 3
    have ha : a = 0 := by simpa using h3
    have hb : b = 0 := by simpa using h2
    exact hne (by
      change tangentV7ToV7 u = 0
      rw [← hEq, ha, hb]
      simp)
  transvJ_ne_zero_of_mem_Dplus x {u} hu hne := by
    have hu₀ : tangentV7ToV7 u ∈ ex1D0Sub ⊔ ex1D1Sub := hu
    rcases Submodule.mem_sup.mp hu₀ with ⟨u0, hu0, u1, hu1, hEq⟩
    rw [Submodule.mem_span_singleton] at hu0 hu1
    rcases hu0 with ⟨a, rfl⟩; rcases hu1 with ⟨b, rfl⟩
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    have hmem : a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈
        ex1ScreenTransvSub :=
      Submodule.mem_sup_right
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hp := ex1_screenTransvProj_apply x
      ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2)
      (a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
    intro h0
    have h0' : tangentV12ToV12 ((ex1Lightlike.screenTransvProj x
        (v12ToTangentV12 (ex1LinearMap x)
          (indefR12J₀ (ex1LinearMap (tangentV7ToV7 u)))) :
        TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x))) = 0 :=
      congrArg (fun s : ↥(ex1Lightlike.screenTransversal x) ↦ tangentV12ToV12 s.1) h0
    rw [← hEq, ex1_J_Dplus_decomp, hp] at h0'
    have h3 : ((a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 : V12) 3) =
        0 := congrFun (congrArg WithLp.ofLp h0') 3
    have h2 : ((a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 : V12) 2) =
        0 := congrFun (congrArg WithLp.ofLp h0') 2
    have ha : a = 0 := by simpa using h3
    have hb : b = 0 := by simpa using h2
    exact hne (by
      change tangentV7ToV7 u = 0
      rw [← hEq, ha, hb]
      simp)

theorem ex1_submodule_ne_bot_of_mem {x : V7} (S : Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x))
    (v : V7) (hv : v7ToTangentV7 x v ∈ S) (hne : v ≠ 0) : S ≠ ⊥ := by
  intro h
  rw [h] at hv
  exact hne hv

theorem ex1_transv_submodule_ne_bot_of_mem {x : V7}
    (S : Submodule ℝ (TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x)))
    (Z : V12) (hZ : v12ToTangentV12 (ex1LinearMap x) Z ∈ S) (hne : Z ≠ 0) : S ≠ ⊥ := by
  intro h
  rw [h] at hZ
  exact hne hZ

/-- Example 1 (`ex1SASI`) is a **proper** SASI-lightlike submanifold (`D ≠ 0, D^* ≠ 0, D_0 ≠ 0,
D_1 ≠ 0, D_2 ≠ 0, D_3 ≠ 0`), and therefore is not screen semi-invariant (`¬ IsSSILightlike`). -/
theorem ex1SASI_isProper :
    ex1SASI.IsProper ∧
      (∀ x : V7, ex1SASI.D x ≠ ⊥ ∧ ex1SASI.Dstar x ≠ ⊥ ∧ ex1SASI.D0 x ≠ ⊥ ∧
        ex1SASI.D1 x ≠ ⊥ ∧ ex1SASI.D2 x ≠ ⊥ ∧ ex1SASI.D3 x ≠ ⊥) ∧
      ¬ IsSSILightlike ex1Lightlike indefR12J := by
  have he7_ne : ∀ i : Fin 7, e7 i ≠ 0 := fun i h ↦ by
    have hi := congrFun (congrArg WithLp.ofLp h) i
    simp at hi
  have he7_2_Dplus : (e7 2 : V7) ∈ ex1D0Sub ⊔ ex1D1Sub :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  have he7_4_D : (e7 4 : V7) ∈ ex1DSub :=
    Submodule.subset_span (Set.mem_insert _ _)
  have he7_6_Dstar : (e7 6 : V7) ∈ ex1DstarSub :=
    Submodule.subset_span (Set.mem_singleton _)
  have he7_2_D0 : (e7 2 : V7) ∈ ex1D0Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have he7_3_D1 : (e7 3 : V7) ∈ ex1D1Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have hW1_D2 : ex1W1 (Real.pi / 2) ∈ ex1D2Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have hW3_D3 : ex1W3 (Real.pi / 2) 0 ∈ ex1D3Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have hprop : ex1SASI.IsProper := by
    intro x
    refine ⟨⟨⟨v7ToTangentV7 x (e7 2), he7_2_Dplus⟩, 0,
      fun h ↦ he7_ne 2 (congrArg Subtype.val h)⟩⟩
  have hall : ∀ x : V7, ex1SASI.D x ≠ ⊥ ∧ ex1SASI.Dstar x ≠ ⊥ ∧ ex1SASI.D0 x ≠ ⊥ ∧
      ex1SASI.D1 x ≠ ⊥ ∧ ex1SASI.D2 x ≠ ⊥ ∧ ex1SASI.D3 x ≠ ⊥ := by
    intro x
    refine ⟨ex1_submodule_ne_bot_of_mem _ (e7 4) he7_4_D (he7_ne 4),
      ex1_submodule_ne_bot_of_mem _ (e7 6) he7_6_Dstar (he7_ne 6),
      ex1_submodule_ne_bot_of_mem _ (e7 2) he7_2_D0 (he7_ne 2),
      ex1_submodule_ne_bot_of_mem _ (e7 3) he7_3_D1 (he7_ne 3),
      ex1_transv_submodule_ne_bot_of_mem _ (ex1W1 (Real.pi / 2)) hW1_D2 (fun h ↦ by
        have h3 := congrFun (congrArg WithLp.ofLp h) 3
        simp at h3),
      ex1_transv_submodule_ne_bot_of_mem _ (ex1W3 (Real.pi / 2) 0) hW3_D3 (fun h ↦ by
        have h2 := congrFun (congrArg WithLp.ofLp h) 2
        simp at h2)⟩
  refine ⟨hprop, hall, fun hssi ↦ ?_⟩
  have hinv := (ex1SASI.isSSILightlike_iff_Dplus_invariant).mp hssi
  obtain ⟨w, hw, hJw⟩ := hinv 0 (v := v7ToTangentV7 0 (e7 2)) he7_2_Dplus
  simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap] at hJw
  have hproj : tangentV12ToV12 ((ex1Lightlike.screenTransvProj 0
      (v12ToTangentV12 (ex1LinearMap 0) (indefR12J₀ (ex1LinearMap (e7 2)))) :
      TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) =
      tangentV12ToV12 ((ex1Lightlike.screenTransvProj 0
        (v12ToTangentV12 (ex1LinearMap 0) (ex1LinearMap (tangentV7ToV7 w))) :
        TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) :=
    congrArg (fun z : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0) ↦
      tangentV12ToV12 (ex1Lightlike.screenTransvProj 0 z).1) hJw
  have hmem : (1 : ℝ) • ex1W1 (Real.pi / 2) + (0 * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈
      ex1ScreenTransvSub :=
    Submodule.mem_sup_right
      (Submodule.add_mem_sup
        (Submodule.smul_mem ex1D2Sub (1 : ℝ) hW1_D2)
        (Submodule.smul_mem ex1D3Sub (0 * (Real.pi / 4)) hW3_D3))
  have hp := ex1_screenTransvProj_apply 0
    ((1 * (Real.pi / 2)⁻¹) • e7 3 - (0 * (Real.pi / 4)) • e7 2)
    ((1 : ℝ) • ex1W1 (Real.pi / 2) + (0 * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
  have hp0 := ex1_screenTransvProj_apply 0 (tangentV7ToV7 w) 0 (Submodule.zero_mem _)
  rw [add_zero] at hp0
  have heq1 : (e7 2 : V7) = (1 : ℝ) • e7 2 + (0 : ℝ) • e7 3 := by simp
  rw [heq1, ex1_J_Dplus_decomp (1 : ℝ) (0 : ℝ), hp, hp0] at hproj
  have h3 := congrFun (congrArg WithLp.ofLp hproj) 3
  simp at h3

/-! ### 3. Counterexample to the Sign in `W₂` (`main.tex:541`) -/

/-- **Source erratum 1 (`main.tex:541`)**: for `F₇ = -sin l ∂x₉ + cos l ∂x₁₀` and `\bar{J}`
satisfying `\bar{J} ∂x₉ = ∂x₁₀, \bar{J} ∂x₁₀ = -∂x₉`, `\bar{J} F₇ = -cos l ∂x₉ - sin l ∂x₁₀`.
The printed formula `W₂ = -cos l ∂x₉ + sin l ∂x₁₀` fails `\bar{J} F₇ = W₂` whenever
`sin l ≠ 0` (for example at `l = π / 2`). -/
theorem erratum_example1_W2_sign :
    let l : ℝ := Real.pi / 2
    let W₂_printed : V12 := -Real.cos l • e12 8 + Real.sin l • e12 9
    indefR12J₀ (ex1F7 l) ≠ W₂_printed := by
  intro l W₂_printed h
  have h9 := congrFun (congrArg WithLp.ofLp h) 9
  rw [indefR12J₀_apply] at h9
  have h9' : (-1 : ℝ) = 1 := by simpa [l, W₂_printed] using h9
  norm_num at h9'

end Papers.arxiv_2210_04509
