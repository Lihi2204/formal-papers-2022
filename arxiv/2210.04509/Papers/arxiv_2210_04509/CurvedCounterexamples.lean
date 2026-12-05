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

public import Papers.arxiv_2210_04509.CurvedCounterexamplesBase
public import Papers.arxiv_2210_04509.CurvedFrame

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curved SASI-Lightlike Submanifold Counterexamples in `ℝ¹²₂`

This module constructs explicit smooth curved proper `SASISubmanifold` instances in `(ℝ¹²₂, \bar{ρ},
\bar{J})` witnessing the three curved counterexamples for Theorems 5(i), and
`\label{D}` (`arXiv:2210.04509v1`, Section 3). Counterexamples 4–5 (Theorems `\label{F}` and
`\label{G}`) live in `CurvedCounterexamplesFG.lean`.

## Main results

- `Papers.arxiv_2210_04509.erratum_theorem5_sign`: curved proper SASI submanifold with
  involutive `D''` where the repaired Theorem 5(i) condition holds and the printed sign-flipped
  `∇^s` condition fails (`main.tex:744-755`).
- `Papers.arxiv_2210_04509.erratum_theoremC_necessity`: curved proper SASI submanifold where
  `D^*` is parallel at `0` while `A_{w F₇} F₇` has a nonzero `D''` component and `∇^s_{F₇}(w F₇)`
  has a nonzero `μ` component (Theorem `\label{C}`, `main.tex:819-830`).
- `Papers.arxiv_2210_04509.erratum_theoremD_necessity`: nonlinear Example 1 immersion
  `example1Map 0 0` on `{y : V7 | 0 < y 2}`, where `D''` is parallel everywhere yet
  `h^s(F₃, T F₃) + ∇^s_{F₃}(w F₃) = (1/2) W₃ ≠ 0` at `(0, 0, π/2, 0, 0, 0, 0)`
  (Theorem `\label{D}`, `main.tex:864-874`).
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

private theorem v12_8_apply (a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) (i : Fin 12) :
    v12_8 a2 a3 a4 a5 a6 a7 a8 a9 i = ![0, 0, a2, a3, a4, a5, a6, a7, a8, a9, 0, 0] i := rfl

/-! ### 1. Counterexample 1: Theorem 5(i) Sign Discrepancy (`main.tex:744-755`) -/

private noncomputable def curved5Map (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, -Real.sin (y 2), y 6 * Real.sin (y 2),
      -Real.exp (y 2) * Real.cos (y 3), -Real.exp (y 2) * Real.sin (y 3),
      y 4, y 5, y 6 * Real.cos (y 2), Real.cos (y 2), y 0, y 1]

private noncomputable def c5F3 (y : V7) : V12 :=
  v12_8 (-Real.cos (y 2)) (y 6 * Real.cos (y 2)) (-Real.exp (y 2) * Real.cos (y 3))
    (-Real.exp (y 2) * Real.sin (y 3)) 0 0 (-y 6 * Real.sin (y 2)) (-Real.sin (y 2))
private noncomputable def c5F4 (y : V7) : V12 :=
  v12_8 0 0 (Real.exp (y 2) * Real.sin (y 3)) (-Real.exp (y 2) * Real.cos (y 3)) 0 0 0 0
private noncomputable def c5F5 : V12 := v12_8 0 0 0 0 1 0 0 0
private noncomputable def c5F6 : V12 := v12_8 0 0 0 0 0 1 0 0
private noncomputable def c5F7 (y : V7) : V12 :=
  v12_8 0 (Real.sin (y 2)) 0 0 0 0 (Real.cos (y 2)) 0
private noncomputable def c5W1 (y : V7) : V12 :=
  v12_8 (-y 6 * Real.cos (y 2)) (-Real.cos (y 2)) 0 0 0 0 (Real.sin (y 2)) (-y 6 * Real.sin (y 2))
private noncomputable def c5W2 (y : V7) : V12 :=
  v12_8 (-Real.sin (y 2)) 0 0 0 0 0 0 (Real.cos (y 2))
private noncomputable def c5W3 (y : V7) : V12 :=
  v12_8 (-Real.exp (y 2) ^ 2 * Real.cos (y 2)) (Real.exp (y 2) ^ 2 * y 6 * Real.cos (y 2))
    ((1 + y 6 ^ 2) * Real.exp (y 2) * Real.cos (y 3))
    ((1 + y 6 ^ 2) * Real.exp (y 2) * Real.sin (y 3))
    0 0 (-Real.exp (y 2) ^ 2 * y 6 * Real.sin (y 2)) (-Real.exp (y 2) ^ 2 * Real.sin (y 2))
private noncomputable def c5Den (y : V7) : ℝ := 1 + y 6 ^ 2 + Real.exp (y 2) ^ 2
private theorem c5Den_pos (y : V7) : 0 < c5Den y := by
  dsimp only [c5Den]; linarith [sq_nonneg (y 6), sq_pos_of_pos (Real.exp_pos (y 2))]

private theorem curved5Map_contMDiff : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ curved5Map :=
  contMDiff_v12_8 (contDiff_coord7 2).sin.neg ((contDiff_coord7 6).mul (contDiff_coord7 2).sin)
    ((contDiff_coord7 2).exp.neg.mul (contDiff_coord7 3).cos)
    ((contDiff_coord7 2).exp.neg.mul (contDiff_coord7 3).sin)
    (contDiff_coord7 4) (contDiff_coord7 5)
    ((contDiff_coord7 6).mul (contDiff_coord7 2).cos) (contDiff_coord7 2).cos

private theorem curved5Map_mfderiv (y : V7) :
    let F : Fin 7 → V12 := ![ex1F1 0, ex1F2 0, c5F3 y, c5F4 y, c5F5, c5F6, c5F7 y]
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curved5Map y (toT7 y (e7 k))) =
      F k :=
  mfderiv_v12_8_map_cols y (c5F3 y) (c5F4 y) c5F5 c5F6 (c5F7 y)
    (HasFDerivAt.sin (hasFDerivAt_coord7 2 y)).neg
    ((hasFDerivAt_coord7 6 y).mul (HasFDerivAt.sin (hasFDerivAt_coord7 2 y)))
    ((HasFDerivAt.exp (hasFDerivAt_coord7 2 y)).neg.mul
      (HasFDerivAt.cos (hasFDerivAt_coord7 3 y)))
    ((HasFDerivAt.exp (hasFDerivAt_coord7 2 y)).neg.mul
      (HasFDerivAt.sin (hasFDerivAt_coord7 3 y)))
    (hasFDerivAt_coord7 4 y) (hasFDerivAt_coord7 5 y)
    ((hasFDerivAt_coord7 6 y).mul (HasFDerivAt.cos (hasFDerivAt_coord7 2 y)))
    (HasFDerivAt.cos (hasFDerivAt_coord7 2 y))
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _)
    (fun k hk ↦ by fin_cases k <;> (try exact absurd hk (by decide)) <;>
      simp [proj7_apply, e7_apply])
    (fun k hk ↦ by
      fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [c5F3, c5F4, c5F5, c5F6, c5F7, v12_8_apply, proj7_apply, e7_apply] <;> ring))

private theorem c5_ortho (x : V7) :
    ∀ i j : Fin 8, i ≠ j →
      let b : Fin 8 → V12 := ![c5F3 x, c5F4 x, c5F5, c5F6, c5F7 x, c5W1 x, c5W2 x, c5W3 x]
      indefR12Bilin (b i) (b j) = 0 := by
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_; rw [vec8_eq]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (dsimp only; simp only [c5F3, c5F4, c5F5, c5F6, c5F7, c5W1, c5W2, c5W3]
     rw [indefR12Bilin_v12_8]; first | ring1 | (ring_nf; simp only [Real.cos_sq']; ring1))

private noncomputable def curved5Data : OrthogonalSASIData V7 where
  ι := curved5Map; hι := curved5Map_contMDiff
  f3 _ := e7 2; f4 _ := e7 3; f5 _ := e7 4; f6 _ := e7 5; f7 _ := e7 6
  F3 := c5F3; F4 := c5F4; F5 _ := c5F5; F6 _ := c5F6; F7 := c5F7
  W1 := c5W1; W2 := c5W2; W3 := c5W3
  α3 _ := 1; β3 _ := 1; α4 y := -Real.exp (y 2) ^ 2 * (c5Den y)⁻¹; β4 y := (c5Den y)⁻¹; c5 _ := 1
  hF1 x := curved5Map_mfderiv x 0; hF2 x := curved5Map_mfderiv x 1
  hF3 x := curved5Map_mfderiv x 2; hF4 x := curved5Map_mfderiv x 3
  hF5 x := curved5Map_mfderiv x 4; hF6 x := curved5Map_mfderiv x 5
  hF7 x := curved5Map_mfderiv x 6
  hf_coords _ := by simp [e7_apply]
  h8_coords x i := by fin_cases i <;> exact v12_8_coords _ _ _ _ _ _ _ _
  h8_ortho := c5_ortho
  h8_pos x i := by
    have h1 := Real.cos_sq_add_sin_sq (x 2); have h2 := Real.cos_sq_add_sin_sq (x 3)
    fin_cases i
    · change 0 < indefR12Bilin (c5F3 x) (c5F3 x)
      suffices h : indefR12Bilin (c5F3 x) (c5F3 x) = c5Den x by rw [h]; exact c5Den_pos x
      dsimp only [c5F3, c5Den]; rw [indefR12Bilin_v12_8]
      linear_combination (1 + x 6 ^ 2) * h1 + Real.exp (x 2) ^ 2 * h2
    · change 0 < indefR12Bilin (c5F4 x) (c5F4 x)
      suffices h : indefR12Bilin (c5F4 x) (c5F4 x) = Real.exp (x 2) ^ 2 by rw [h]; positivity
      dsimp only [c5F4]; rw [indefR12Bilin_v12_8]; linear_combination Real.exp (x 2) ^ 2 * h2
    · change 0 < indefR12Bilin c5F5 c5F5; dsimp only [c5F5]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin c5F6 c5F6; dsimp only [c5F6]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin (c5F7 x) (c5F7 x)
      dsimp only [c5F7]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin (c5W1 x) (c5W1 x)
      suffices h : indefR12Bilin (c5W1 x) (c5W1 x) = 1 + x 6 ^ 2 by rw [h]; positivity
      dsimp only [c5W1]; rw [indefR12Bilin_v12_8]; linear_combination (1 + x 6 ^ 2) * h1
    · change 0 < indefR12Bilin (c5W2 x) (c5W2 x)
      dsimp only [c5W2]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin (c5W3 x) (c5W3 x)
      suffices h : indefR12Bilin (c5W3 x) (c5W3 x) =
          (1 + x 6 ^ 2) * Real.exp (x 2) ^ 2 * c5Den x by
        rw [h]; exact mul_pos (mul_pos (by positivity) (by positivity)) (c5Den_pos x)
      dsimp only [c5W3, c5Den]; rw [indefR12Bilin_v12_8]
      linear_combination (1 + x 6 ^ 2) * Real.exp (x 2) ^ 4 * h1 +
        (1 + x 6 ^ 2) ^ 2 * Real.exp (x 2) ^ 2 * h2
  hα3_ne _ := one_ne_zero; hβ3_ne _ := one_ne_zero
  hα4_ne y := mul_ne_zero (neg_ne_zero.mpr (sq_pos_of_pos (Real.exp_pos _)).ne')
    (inv_ne_zero (c5Den_pos y).ne')
  hβ4_ne y := inv_ne_zero (c5Den_pos y).ne'; hc5_ne _ := one_ne_zero
  hJ_F5 _ := by dsimp only [c5F5, c5F6]; rw [indefR12J₀_v12_8, one_smul]; ring_nf
  hJ_F7 y := by dsimp only [c5F7, c5W2]; rw [indefR12J₀_v12_8]; ring_nf
  hJ_F3 y := by
    dsimp only [c5F3, c5F4, c5W1]; rw [indefR12J₀_v12_8, one_smul, one_smul, v12_8_add]
    congr 1 <;> ring
  hJ_F4 y := by
    have hd : c5Den y ≠ 0 := (c5Den_pos y).ne'
    dsimp only [c5F4, c5F3, c5W3]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul, v12_8_add]
    congr 1 <;> field_simp [hd] <;> dsimp only [c5Den] <;> ring

private theorem curved5_Dplus_involutive :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, V7) (mkOrthogonalSASI curved5Data).Dplus := by
  have heq : (mkOrthogonalSASI curved5Data).Dplus =
      fun _ : V7 ↦ Submodule.span ℝ {e7 2} ⊔ Submodule.span ℝ {e7 3} := by
    funext x; rw [mkOrthogonalSASI_Dplus_eq]; rfl
  rw [heq]; exact TauCeti.isInvolutiveDistribution_const (Submodule.isClosed_of_finiteDimensional _)

private theorem hasFDerivAt_c5Den_inv_zero :
    HasFDerivAt (fun y ↦ (c5Den y)⁻¹) (-(1 / 2 : ℝ) • proj7 2) (0 : V7) := by
  have h6 : HasFDerivAt (fun y : V7 ↦ y 6 ^ 2) 0 0 :=
    (hasFDerivAt_sq (hasFDerivAt_coord7 6 0)).congr_fderiv (by ext v; simp)
  have h2 : HasFDerivAt (fun y : V7 ↦ Real.exp (y 2) ^ 2) ((2 : ℝ) • proj7 2) 0 :=
    (hasFDerivAt_sq (HasFDerivAt.exp (hasFDerivAt_coord7 2 0))).congr_fderiv
      (by ext v; simp [proj7_apply])
  have hc0 : HasFDerivAt c5Den ((2 : ℝ) • proj7 2) 0 :=
    (((hasFDerivAt_const (1 : ℝ) 0).add h6).add h2).congr_fderiv (by ext v; simp)
  have hd0 : c5Den (0 : V7) = 2 := by simp [c5Den]; norm_num
  refine ((hasFDerivAt_inv (by rw [hd0]; norm_num)).comp (0 : V7) hc0).congr_fderiv ?_
  rw [hd0]; ext v; simp [proj7_apply]; ring

private theorem curved5_calc_at_zero :
    let L := mkOrthogonalLightlike curved5Data
    let S := mkOrthogonalSASI curved5Data
    let Damb := flatAmbientDeriv curved5Data.ι curved5Data.hι
    let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb := {}
    let Z : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
    let U : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 3)
    (GW.hS Z (fun y ↦ S.tanJ y (U y)) (0 : V7) :
        TangentSpace 𝓘(ℝ, V12) (curved5Map (0 : V7))) =
      v12ToTangentV12 (curved5Map (0 : V7)) ((1 / 4 : ℝ) • c5W3 0 + (1 / 2 : ℝ) • c5W2 0) ∧
    (GW.hS U (fun y ↦ S.tanJ y (Z y)) (0 : V7) :
        TangentSpace 𝓘(ℝ, V12) (curved5Map (0 : V7))) =
      v12ToTangentV12 (curved5Map (0 : V7)) ((1 / 2 : ℝ) • c5W3 0) ∧
    (GW.connScreen (fun y ↦ S.transvJ y (U y)) Z (0 : V7) :
        TangentSpace 𝓘(ℝ, V12) (curved5Map (0 : V7))) =
      v12ToTangentV12 (curved5Map (0 : V7)) ((1 / 4 : ℝ) • c5W3 0 - (1 / 2 : ℝ) • c5W2 0) ∧
    (GW.connScreen (fun y ↦ S.transvJ y (Z y)) U (0 : V7) :
        TangentSpace 𝓘(ℝ, V12) (curved5Map (0 : V7))) = 0 := by
  intro L S Damb GW Z U
  have hTU : (fun y ↦ S.tanJ y (U y)) = fun y ↦ curved5Data.α4 y • toT7 y (e7 2) :=
    funext (mkOrthogonalSASI_tanJ_f4 curved5Data)
  have hTZ : (fun y ↦ S.tanJ y (Z y)) = fun y ↦ toT7 y (e7 3) := by
    ext y; rw [show Z y = toT7 y (curved5Data.f3 y) from rfl, mkOrthogonalSASI_tanJ_f3]
    simp [curved5Data]
  have hwU : (fun y ↦ S.transvJ y (U y)) =
      fun y ↦ v12ToTangentV12 (curved5Data.ι y) (curved5Data.β4 y • c5W3 y) :=
    funext (mkOrthogonalSASI_transvJ_f4 curved5Data)
  have hwZ : (fun y ↦ S.transvJ y (Z y)) =
      fun y ↦ v12ToTangentV12 (curved5Data.ι y) (c5W1 y) := by
    ext y; rw [show Z y = toT7 y (curved5Data.f3 y) from rfl, mkOrthogonalSASI_transvJ_f3]
    simp [curved5Data]
  have hd0 : (c5Den (0 : V7))⁻¹ = (1 / 2 : ℝ) := by simp [c5Den]; norm_num
  have h0c : HasFDerivAt (fun _ : V7 ↦ (0 : ℝ)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
    hasFDerivAt_const (0 : ℝ) (0 : V7)
  have hexp2 : HasFDerivAt (fun y : V7 ↦ Real.exp (y 2) ^ 2) ((2 : ℝ) • proj7 2) 0 :=
    (hasFDerivAt_sq (HasFDerivAt.exp (hasFDerivAt_coord7 2 0))).congr_fderiv
      (by ext v; simp [proj7_apply])
  have hα4_diff : HasFDerivAt curved5Data.α4 (-(1 / 2 : ℝ) • proj7 2) 0 :=
    (hexp2.neg.mul hasFDerivAt_c5Den_inv_zero).congr_fderiv
      (by ext v; simp [hd0, proj7_apply]; ring)
  have hα4_0 : curved5Data.α4 (0 : V7) = -(1 / 2 : ℝ) := by simp [curved5Data, c5Den]; norm_num
  have hTU_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curved5Data.ι y
        (S.tanJ y (U y))) Z 0) =
      curved5Data.pushL 0 (toT7 0 (-(3 / 4 : ℝ) • e7 2)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ((1 / 4 : ℝ) • c5W3 0 + (1 / 2 : ℝ) • c5W2 0) := by
    have hmf : (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curved5Data.ι y (S.tanJ y (U y))) =
        fun y ↦ v12ToTangentV12 (curved5Data.ι y) (v12_8
          (curved5Data.α4 y * (-Real.cos (y 2))) (curved5Data.α4 y * (y 6 * Real.cos (y 2)))
          (curved5Data.α4 y * (-Real.exp (y 2) * Real.cos (y 3)))
          (curved5Data.α4 y * (-Real.exp (y 2) * Real.sin (y 3))) 0 0
          (curved5Data.α4 y * (-y 6 * Real.sin (y 2))) (curved5Data.α4 y * (-Real.sin (y 2)))) := by
      ext y; rw [congrFun hTU y, map_smul]
      change v12ToTangentV12 (curved5Data.ι y)
        (curved5Data.α4 y • tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curved5Data.ι y
          (toT7 y (curved5Data.f3 y)))) = _
      rw [curved5Data.hF3 y]
      change v12ToTangentV12 (curved5Data.ι y) (curved5Data.α4 y • c5F3 y) = _
      simp only [c5F3, v12_8_smul, mul_zero]
    rw [hmf]
    have h2 : HasFDerivAt (fun y : V7 ↦ curved5Data.α4 y * (-Real.cos (y 2)))
        ((1 / 2 : ℝ) • proj7 2) 0 :=
      (hα4_diff.mul (HasFDerivAt.cos (hasFDerivAt_coord7 2 0)).neg).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h3 : HasFDerivAt (fun y : V7 ↦ curved5Data.α4 y * (y 6 * Real.cos (y 2)))
        (-(1 / 2 : ℝ) • proj7 6) 0 :=
      (hα4_diff.mul ((hasFDerivAt_coord7 6 0).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 2 0)))).congr_fderiv
        (by ext v; simp [hα4_0, proj7_apply])
    have h4 : HasFDerivAt (fun y : V7 ↦ curved5Data.α4 y * (-Real.exp (y 2) * Real.cos (y 3)))
        ((1 : ℝ) • proj7 2) 0 :=
      (hα4_diff.mul ((HasFDerivAt.exp (hasFDerivAt_coord7 2 0)).neg.mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp [hα4_0, proj7_apply]; ring)
    have h5 : HasFDerivAt (fun y : V7 ↦ curved5Data.α4 y * (-Real.exp (y 2) * Real.sin (y 3)))
        ((1 / 2 : ℝ) • proj7 3) 0 :=
      (hα4_diff.mul ((HasFDerivAt.exp (hasFDerivAt_coord7 2 0)).neg.mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp [hα4_0, proj7_apply])
    have h8 : HasFDerivAt (fun y : V7 ↦ curved5Data.α4 y * (-y 6 * Real.sin (y 2))) 0 0 :=
      (hα4_diff.mul ((hasFDerivAt_coord7 6 0).neg.mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 2 0)))).congr_fderiv (by ext v; simp)
    have h9 : HasFDerivAt (fun y : V7 ↦ curved5Data.α4 y * (-Real.sin (y 2)))
        ((1 / 2 : ℝ) • proj7 2) 0 :=
      (hα4_diff.mul (HasFDerivAt.sin (hasFDerivAt_coord7 2 0)).neg).congr_fderiv
        (by ext v; simp [hα4_0, proj7_apply])
    rw [flatAmbientDeriv_v12_8 curved5Data.hι h2 h3 h4 h5 h0c h0c h8 h9 Z,
      toT7_smul, map_smul, show e7 2 = curved5Data.f3 0 from rfl, curved5Data.pushL_f3]
    ext i; fin_cases i <;>
      simp [curved5Data, c5F3, c5W3, c5W2, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, Z] <;>
        norm_num
  have h1 := (mkGW_gauss_decomp curved5Data 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curved5Data 0 _).mpr
      ⟨0, 1 / 2, 1 / 4, by simp [curved5Data]; abel⟩) hTU_deriv).2.2
  have hTZ_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curved5Data.ι y
        (S.tanJ y (Z y))) U 0) =
      curved5Data.pushL 0 (toT7 0 (-(1 / 2 : ℝ) • e7 2)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ((1 / 2 : ℝ) • c5W3 0) := by
    have hmf : (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curved5Data.ι y (S.tanJ y (Z y))) =
        fun y ↦ v12ToTangentV12 (curved5Data.ι y) (c5F4 y) := by
      ext y; rw [congrFun hTZ y]; exact curved5Data.hF4 y
    rw [hmf]
    have h4 : HasFDerivAt (fun y : V7 ↦ Real.exp (y 2) * Real.sin (y 3)) (proj7 3) 0 :=
      ((HasFDerivAt.exp (hasFDerivAt_coord7 2 0)).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 3 0))).congr_fderiv (by ext v; simp [proj7_apply])
    have h5 : HasFDerivAt (fun y : V7 ↦ -Real.exp (y 2) * Real.cos (y 3)) (-proj7 2) 0 :=
      ((HasFDerivAt.exp (hasFDerivAt_coord7 2 0)).neg.mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 3 0))).congr_fderiv (by ext v; simp [proj7_apply])
    dsimp only [c5F4]
    rw [flatAmbientDeriv_v12_8 curved5Data.hι h0c h0c h4 h5 h0c h0c h0c h0c U,
      toT7_smul, map_smul, show e7 2 = curved5Data.f3 0 from rfl, curved5Data.pushL_f3]
    ext i; fin_cases i <;>
      simp [curved5Data, c5F3, c5W3, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, U];
      norm_num
  have h2 := (mkGW_gauss_decomp curved5Data 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curved5Data 0 _).mpr
      ⟨0, 0, 1 / 2, by simp [curved5Data]⟩) hTZ_deriv).2.2
  have hwU_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (U y)) Z 0) =
      curved5Data.pushL 0 (toT7 0 ((1 / 4 : ℝ) • e7 2)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ((1 / 4 : ℝ) • c5W3 0 - (1 / 2 : ℝ) • c5W2 0) := by
    have hwU' : (fun y ↦ S.transvJ y (U y)) = fun y ↦ v12ToTangentV12 (curved5Data.ι y) (v12_8
        (curved5Data.β4 y * (-Real.exp (y 2) ^ 2 * Real.cos (y 2)))
        (curved5Data.β4 y * (Real.exp (y 2) ^ 2 * y 6 * Real.cos (y 2)))
        (curved5Data.β4 y * ((1 + y 6 ^ 2) * Real.exp (y 2) * Real.cos (y 3)))
        (curved5Data.β4 y * ((1 + y 6 ^ 2) * Real.exp (y 2) * Real.sin (y 3))) 0 0
        (curved5Data.β4 y * (-Real.exp (y 2) ^ 2 * y 6 * Real.sin (y 2)))
        (curved5Data.β4 y * (-Real.exp (y 2) ^ 2 * Real.sin (y 2)))) := by
      ext y; rw [congrFun hwU y]; simp only [c5W3, v12_8_smul, mul_zero]
    rw [hwU']
    have h1y6 : HasFDerivAt (fun y : V7 ↦ 1 + y 6 ^ 2) 0 0 :=
      ((hasFDerivAt_const (1 : ℝ) 0).add
        (hasFDerivAt_sq (hasFDerivAt_coord7 6 0))).congr_fderiv (by ext v; simp)
    have h2 : HasFDerivAt (fun y : V7 ↦ curved5Data.β4 y * (-Real.exp (y 2) ^ 2 * Real.cos (y 2)))
        (-(1 / 2 : ℝ) • proj7 2) 0 :=
      (hasFDerivAt_c5Den_inv_zero.mul
        (hexp2.neg.mul (HasFDerivAt.cos (hasFDerivAt_coord7 2 0)))).congr_fderiv
        (by ext v; simp [hd0, proj7_apply]; ring)
    have h3 : HasFDerivAt (fun y : V7 ↦
          curved5Data.β4 y * (Real.exp (y 2) ^ 2 * y 6 * Real.cos (y 2)))
        ((1 / 2 : ℝ) • proj7 6) 0 :=
      (hasFDerivAt_c5Den_inv_zero.mul ((hexp2.mul (hasFDerivAt_coord7 6 0)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 2 0)))).congr_fderiv
        (by ext v; simp [hd0, proj7_apply])
    have h4 : HasFDerivAt (fun y : V7 ↦
          curved5Data.β4 y * ((1 + y 6 ^ 2) * Real.exp (y 2) * Real.cos (y 3))) 0 0 :=
      (hasFDerivAt_c5Den_inv_zero.mul ((h1y6.mul (HasFDerivAt.exp (hasFDerivAt_coord7 2 0))).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 3 0)))).congr_fderiv (by ext v; simp [hd0])
    have h5 : HasFDerivAt (fun y : V7 ↦
          curved5Data.β4 y * ((1 + y 6 ^ 2) * Real.exp (y 2) * Real.sin (y 3)))
        ((1 / 2 : ℝ) • proj7 3) 0 :=
      (hasFDerivAt_c5Den_inv_zero.mul ((h1y6.mul (HasFDerivAt.exp (hasFDerivAt_coord7 2 0))).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 3 0)))).congr_fderiv (by ext v; simp [hd0,
          proj7_apply])
    have h8 : HasFDerivAt (fun y : V7 ↦
          curved5Data.β4 y * (-Real.exp (y 2) ^ 2 * y 6 * Real.sin (y 2))) 0 0 :=
      (hasFDerivAt_c5Den_inv_zero.mul ((hexp2.neg.mul (hasFDerivAt_coord7 6 0)).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 2 0)))).congr_fderiv (by ext v; simp)
    have h9 : HasFDerivAt (fun y : V7 ↦ curved5Data.β4 y * (-Real.exp (y 2) ^ 2 * Real.sin (y 2)))
        (-(1 / 2 : ℝ) • proj7 2) 0 :=
      (hasFDerivAt_c5Den_inv_zero.mul
        (hexp2.neg.mul (HasFDerivAt.sin (hasFDerivAt_coord7 2 0)))).congr_fderiv
        (by ext v; simp [hd0, proj7_apply])
    rw [flatAmbientDeriv_v12_8 curved5Data.hι h2 h3 h4 h5 h0c h0c h8 h9 Z,
      toT7_smul, map_smul, show e7 2 = curved5Data.f3 0 from rfl, curved5Data.pushL_f3]
    ext i; fin_cases i <;>
      simp [curved5Data, c5F3, c5W3, c5W2, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, Z];
        norm_num
  have h3 := (mkGW_decomp curved5Data 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curved5Data 0 _).mpr
      ⟨0, -(1 / 2), 1 / 4, by simp [curved5Data]; abel⟩) hwU_deriv).2
  have hwZ_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (Z y)) U 0) =
      curved5Data.pushL 0 (toT7 0 (0 : V7)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (0 : V12) := by
    rw [hwZ]
    have h2 : HasFDerivAt (fun y : V7 ↦ -y 6 * Real.cos (y 2)) (-proj7 6) 0 :=
      ((hasFDerivAt_coord7 6 0).neg.mul (HasFDerivAt.cos (hasFDerivAt_coord7 2 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h3' : HasFDerivAt (fun y : V7 ↦ -Real.cos (y 2)) 0 0 :=
      (HasFDerivAt.cos (hasFDerivAt_coord7 2 0)).neg.congr_fderiv (by ext v; simp)
    have h8 : HasFDerivAt (fun y : V7 ↦ Real.sin (y 2)) (proj7 2) 0 :=
      (HasFDerivAt.sin (hasFDerivAt_coord7 2 0)).congr_fderiv (by ext v; simp [proj7_apply])
    have h9 : HasFDerivAt (fun y : V7 ↦ -y 6 * Real.sin (y 2)) 0 0 :=
      ((hasFDerivAt_coord7 6 0).neg.mul (HasFDerivAt.sin (hasFDerivAt_coord7 2 0))).congr_fderiv
        (by ext v; simp)
    dsimp only [c5W1]
    rw [flatAmbientDeriv_v12_8 curved5Data.hι h2 h3' h0c h0c h0c h0c h8 h9 U,
      show toT7 (0 : V7) (0 : V7) = 0 from rfl, map_zero]
    ext i; fin_cases i <;> simp [v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, U]
  have h4 := (mkGW_decomp curved5Data 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curved5Data 0 _).mpr ⟨0, 0, 0, by simp⟩)
    hwZ_deriv).2
  exact ⟨h1, h2, h3, h4⟩

/-- **Formalization Note 3 (`main.tex:744-755`, Theorem 5(i))**:
there exists a smooth curved proper `SASISubmanifold` of `(ℝ¹²₂, \bar{ρ}, \bar{J})` whose mixed
distribution `D''` is involutive, such that for constant sections `Z = F₃, U = F₄ ∈ Γ(D'')` at
`0`:
- the repaired Theorem 5(i) expression
  `h^s(Z, T U) - h^s(U, T Z) + ∇^s_Z(w U) - ∇^s_U(w Z)` vanishes (hence lies in `μ`), while
- the printed sign-flipped expression
  `h^s(Z, T U) - h^s(U, T Z) + ∇^s_U(w Z) - ∇^s_Z(w U)` leaves `μ`. -/
theorem erratum_theorem5_sign :
    ∃ (ι : V7 → V12)
      (L : PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric ι)
      (S : SASISubmanifold L indefR12IsKaehler)
      (Damb : PseudoRiemannian.AmbientDerivAlong (I' := 𝓘(ℝ, V7)) indefR12Metric indefR12Cov ι)
      (GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb),
      S.IsProper ∧
      TauCeti.IsInvolutiveDistribution 𝓘(ℝ, V7) S.Dplus ∧
      (let Z : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
      let U : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 3)
      (∀ y : V7, Z y ∈ S.Dplus y) ∧ (∀ y : V7, U y ∈ S.Dplus y) ∧
      ((GW.hS Z (fun y ↦ S.tanJ y (U y)) (0 : V7) : TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) -
        (GW.hS U (fun y ↦ S.tanJ y (Z y)) (0 : V7) : TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) +
        (GW.connScreen (fun y ↦ S.transvJ y (U y)) Z (0 : V7) :
          TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) -
        (GW.connScreen (fun y ↦ S.transvJ y (Z y)) U (0 : V7) :
          TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) ∈ S.mu (0 : V7)) ∧
      ((GW.hS Z (fun y ↦ S.tanJ y (U y)) (0 : V7) : TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) -
        (GW.hS U (fun y ↦ S.tanJ y (Z y)) (0 : V7) : TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) +
        (GW.connScreen (fun y ↦ S.transvJ y (Z y)) U (0 : V7) :
          TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) -
        (GW.connScreen (fun y ↦ S.transvJ y (U y)) Z (0 : V7) :
          TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) ∉ S.mu (0 : V7))) := by
  refine ⟨curved5Data.ι, mkOrthogonalLightlike curved5Data, mkOrthogonalSASI curved5Data,
    flatAmbientDeriv curved5Data.ι curved5Data.hι, {},
    mkOrthogonalSASI_isProper curved5Data, curved5_Dplus_involutive, ?_⟩
  dsimp only
  let Z : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
  let U : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 3)
  let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov
      (mkOrthogonalLightlike curved5Data)
      (flatAmbientDeriv curved5Data.ι curved5Data.hι) := {}
  let S := mkOrthogonalSASI curved5Data
  obtain ⟨h1, h2, h3, h4⟩ := curved5_calc_at_zero
  refine ⟨fun y ↦ by
      rw [mkOrthogonalSASI_Dplus_eq]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl),
    fun y ↦ by
      rw [mkOrthogonalSASI_Dplus_eq]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl),
    ?_, ?_⟩
  · have hzero : ((GW.hS Z (fun y ↦ S.tanJ y (U y)) 0 : TangentSpace 𝓘(ℝ, V12) (curved5Map 0)) -
        (GW.hS U (fun y ↦ S.tanJ y (Z y)) 0 : TangentSpace 𝓘(ℝ, V12) (curved5Map 0)) +
        (GW.connScreen (fun y ↦ S.transvJ y (U y)) Z 0 : TangentSpace 𝓘(ℝ, V12) (curved5Map 0)) -
        (GW.connScreen (fun y ↦ S.transvJ y (Z y)) U 0 :
          TangentSpace 𝓘(ℝ, V12) (curved5Map 0))) = (0 : V12) := by
      rw [h1, h2, h3, h4]
      change ((1 / 4 : ℝ) • c5W3 0 + (1 / 2 : ℝ) • c5W2 0) - (1 / 2 : ℝ) • c5W3 0 +
        ((1 / 4 : ℝ) • c5W3 0 - (1 / 2 : ℝ) • c5W2 0) - 0 = 0
      module
    rw [hzero]; exact Submodule.zero_mem _
  · intro hmem
    rw [mkOrthogonalSASI_mu_eq] at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨_, hu1, _, hu3, hu⟩
    rw [Submodule.mem_span_singleton] at hu1 hu3
    rcases hu1 with ⟨a, rfl⟩; rcases hu3 with ⟨b, rfl⟩
    have hu' : a • c5W1 0 + b • c5W3 0 =
        ((1 / 4 : ℝ) • c5W3 0 + (1 / 2 : ℝ) • c5W2 0) - (1 / 2 : ℝ) • c5W3 0 + 0 -
          ((1 / 4 : ℝ) • c5W3 0 - (1 / 2 : ℝ) • c5W2 0) := by
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4] at hu; exact hu
    have h9 := congrFun (congrArg WithLp.ofLp hu') 9
    simp [c5W1, c5W2, c5W3, v12_8_apply] at h9; linarith

/-! ### 2. Counterexample 2: Necessity of Theorem `\label{C}` (`main.tex:819-830`) -/

private noncomputable def curvedCMap (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, y 2 * Real.cos (y 6), Real.cos (y 6), -y 2, y 3, y 4, y 5,
      y 2 * Real.sin (y 6), Real.sin (y 6), y 0, y 1]

private noncomputable def cCF3 (y : V7) : V12 :=
  v12_8 (Real.cos (y 6)) 0 (-1) 0 0 0 (Real.sin (y 6)) 0
private noncomputable def cCF4 : V12 := v12_8 0 0 0 1 0 0 0 0
private noncomputable def cCF5 : V12 := v12_8 0 0 0 0 1 0 0 0
private noncomputable def cCF6 : V12 := v12_8 0 0 0 0 0 1 0 0
private noncomputable def cCF7 (y : V7) : V12 :=
  v12_8 (-y 2 * Real.sin (y 6)) (-Real.sin (y 6)) 0 0 0 0 (y 2 * Real.cos (y 6)) (Real.cos (y 6))
private noncomputable def cCW1 (y : V7) : V12 :=
  v12_8 0 (Real.cos (y 6)) 0 0 0 0 0 (Real.sin (y 6))
private noncomputable def cCW2 (y : V7) : V12 :=
  v12_8 (Real.sin (y 6)) (-y 2 * Real.sin (y 6)) 0 0 0 0 (-Real.cos (y 6)) (y 2 * Real.cos (y 6))
private noncomputable def cCW3 (y : V7) : V12 :=
  v12_8 (-Real.cos (y 6)) 0 (-1) 0 0 0 (-Real.sin (y 6)) 0

private theorem curvedCMap_contMDiff : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ curvedCMap :=
  contMDiff_v12_8 ((contDiff_coord7 2).mul (contDiff_coord7 6).cos) (contDiff_coord7 6).cos
    (contDiff_coord7 2).neg (contDiff_coord7 3) (contDiff_coord7 4) (contDiff_coord7 5)
    ((contDiff_coord7 2).mul (contDiff_coord7 6).sin) (contDiff_coord7 6).sin

private theorem curvedCMap_mfderiv (y : V7) :
    let F : Fin 7 → V12 := ![ex1F1 0, ex1F2 0, cCF3 y, cCF4, cCF5, cCF6, cCF7 y]
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedCMap y (toT7 y (e7 k))) =
      F k :=
  mfderiv_v12_8_map_cols y (cCF3 y) cCF4 cCF5 cCF6 (cCF7 y)
    ((hasFDerivAt_coord7 2 y).mul (HasFDerivAt.cos (hasFDerivAt_coord7 6 y)))
    (HasFDerivAt.cos (hasFDerivAt_coord7 6 y)) (hasFDerivAt_coord7 2 y).neg
    (hasFDerivAt_coord7 3 y) (hasFDerivAt_coord7 4 y) (hasFDerivAt_coord7 5 y)
    ((hasFDerivAt_coord7 2 y).mul (HasFDerivAt.sin (hasFDerivAt_coord7 6 y)))
    (HasFDerivAt.sin (hasFDerivAt_coord7 6 y))
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _)
    (fun k hk ↦ by fin_cases k <;> (try exact absurd hk (by decide)) <;>
      simp [proj7_apply, e7_apply])
    (fun k hk ↦ by
      fin_cases k <;> (try exact absurd hk (by decide)) <;>
        simp [cCF3, cCF4, cCF5, cCF6, cCF7, v12_8_apply, proj7_apply, e7_apply])

private theorem cC_ortho (x : V7) :
    ∀ i j : Fin 8, i ≠ j →
      let b : Fin 8 → V12 := ![cCF3 x, cCF4, cCF5, cCF6, cCF7 x, cCW1 x, cCW2 x, cCW3 x]
      indefR12Bilin (b i) (b j) = 0 := by
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_; rw [vec8_eq]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (dsimp only; simp only [cCF3, cCF4, cCF5, cCF6, cCF7, cCW1, cCW2, cCW3]
     rw [indefR12Bilin_v12_8]; first | ring1 | (ring_nf; simp only [Real.cos_sq']; ring1))

private noncomputable def curvedCData : OrthogonalSASIData V7 where
  ι := curvedCMap; hι := curvedCMap_contMDiff
  f3 _ := e7 2; f4 _ := e7 3; f5 _ := e7 4; f6 _ := e7 5; f7 _ := e7 6
  F3 := cCF3; F4 _ := cCF4; F5 _ := cCF5; F6 _ := cCF6; F7 := cCF7
  W1 := cCW1; W2 := cCW2; W3 := cCW3
  α3 _ := -1; β3 _ := 1; α4 _ := 1 / 2; β4 _ := 1 / 2; c5 _ := 1
  hF1 x := curvedCMap_mfderiv x 0; hF2 x := curvedCMap_mfderiv x 1
  hF3 x := curvedCMap_mfderiv x 2; hF4 x := curvedCMap_mfderiv x 3
  hF5 x := curvedCMap_mfderiv x 4; hF6 x := curvedCMap_mfderiv x 5
  hF7 x := curvedCMap_mfderiv x 6
  hf_coords _ := by simp [e7_apply]
  h8_coords x i := by fin_cases i <;> exact v12_8_coords _ _ _ _ _ _ _ _
  h8_ortho := cC_ortho
  h8_pos x i := by
    have h1 := Real.cos_sq_add_sin_sq (x 6)
    fin_cases i
    · change 0 < indefR12Bilin (cCF3 x) (cCF3 x)
      dsimp only [cCF3]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin cCF4 cCF4; dsimp only [cCF4]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin cCF5 cCF5; dsimp only [cCF5]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin cCF6 cCF6; dsimp only [cCF6]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin (cCF7 x) (cCF7 x)
      suffices h : indefR12Bilin (cCF7 x) (cCF7 x) = x 2 ^ 2 + 1 by rw [h]; positivity
      dsimp only [cCF7]; rw [indefR12Bilin_v12_8]; linear_combination (x 2 ^ 2 + 1) * h1
    · change 0 < indefR12Bilin (cCW1 x) (cCW1 x)
      dsimp only [cCW1]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin (cCW2 x) (cCW2 x)
      suffices h : indefR12Bilin (cCW2 x) (cCW2 x) = 1 + x 2 ^ 2 by rw [h]; positivity
      dsimp only [cCW2]; rw [indefR12Bilin_v12_8]; linear_combination (1 + x 2 ^ 2) * h1
    · change 0 < indefR12Bilin (cCW3 x) (cCW3 x)
      dsimp only [cCW3]; rw [indefR12Bilin_v12_8]; linarith
  hα3_ne _ := by norm_num
  hβ3_ne _ := one_ne_zero
  hα4_ne _ := by norm_num
  hβ4_ne _ := by norm_num
  hc5_ne _ := one_ne_zero
  hJ_F5 _ := by dsimp only [cCF5, cCF6]; rw [indefR12J₀_v12_8, one_smul]; ring_nf
  hJ_F7 y := by dsimp only [cCF7, cCW2]; rw [indefR12J₀_v12_8]; ring_nf
  hJ_F3 y := by
    dsimp only [cCF3, cCF4, cCW1]; rw [indefR12J₀_v12_8, one_smul, v12_8_smul, v12_8_add]
    congr 1 <;> ring
  hJ_F4 y := by
    dsimp only [cCF4, cCF3, cCW3]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul, v12_8_add]
    congr 1 <;> ring

private theorem curvedC_Dstar_parallel_zero :
    let L := mkOrthogonalLightlike curvedCData
    let S := mkOrthogonalSASI curvedCData
    let Damb := flatAmbientDeriv curvedCData.ι curvedCData.hι
    let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb := {}
    ∀ (V W : Π y : V7, TangentSpace 𝓘(ℝ, V7) y),
      MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
        (fun y ↦ TotalSpace.mk' V7 y (V y)) (0 : V7) →
      MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
        (fun y ↦ TotalSpace.mk' V7 y (W y)) (0 : V7) →
      (∀ y, V y ∈ S.Dstar y) → (∀ y, W y ∈ S.Dstar y) →
      GW.inducedConn W V (0 : V7) ∈ S.Dstar (0 : V7) := by
  intro L S Damb GW V W hV _ hVD hWD
  have hmem : ∀ (y : V7) (U : TangentSpace 𝓘(ℝ, V7) y), U ∈ S.Dstar y →
      ofT7 U = (ofT7 U 6) • e7 6 := fun y U hU ↦ by
    rw [mkOrthogonalSASI_Dstar_eq, Submodule.mem_span_singleton] at hU
    rcases hU with ⟨c, hc⟩
    have hc' : c • e7 6 = ofT7 U := hc
    have h6 : c = ofT7 U 6 := by simpa [e7_apply] using congrFun (congrArg WithLp.ofLp hc') 6
    rw [← h6, ← hc']
  let a : V7 → ℝ := fun y ↦ ofT7 (V y) 6
  let b : ℝ := ofT7 (W 0) 6
  have ha_diff : DifferentiableAt ℝ a 0 := by
    rw [mdifferentiableAt_section] at hV; simp only [trivializationAt_model_space_apply] at hV
    exact (proj7 6).differentiableAt.comp 0 hV.differentiableAt
  let da : V7 →L[ℝ] ℝ := fderiv ℝ a 0
  have ha_fderiv : HasFDerivAt a da 0 := ha_diff.hasFDerivAt
  have hmf : (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedCData.ι y (V y)) =
      fun y ↦ v12ToTangentV12 (curvedCData.ι y) (v12_8
        (a y * (-y 2 * Real.sin (y 6))) (a y * (-Real.sin (y 6))) 0 0 0 0
        (a y * (y 2 * Real.cos (y 6))) (a y * Real.cos (y 6))) := by
    ext y
    have hVy : V y = a y • toT7 y (e7 6) := by
      rw [← toT7_ofT7 (V y), hmem y (V y) (hVD y)]; rfl
    rw [hVy, map_smul]
    change v12ToTangentV12 (curvedCData.ι y)
      (a y • tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedCData.ι y
        (toT7 y (curvedCData.f7 y)))) = _
    rw [curvedCData.hF7 y]
    change v12ToTangentV12 (curvedCData.ι y) (a y • cCF7 y) = _
    simp only [cCF7, v12_8_smul, mul_zero]
  have h2a : HasFDerivAt (fun y : V7 ↦ -y 2 * Real.sin (y 6)) (0 : V7 →L[ℝ] ℝ) 0 := by
    have hmul := (hasFDerivAt_coord7 2 0).neg.mul (HasFDerivAt.sin (hasFDerivAt_coord7 6 0))
    exact hmul.congr_fderiv (by ext v; simp)
  have h2 : HasFDerivAt (fun y : V7 ↦ a y * (-y 2 * Real.sin (y 6))) 0 0 :=
    (ha_fderiv.mul h2a).congr_fderiv (by ext v; simp)
  have h3 : HasFDerivAt (fun y : V7 ↦ a y * (-Real.sin (y 6))) ((-a 0) • proj7 6) 0 :=
    (ha_fderiv.mul (HasFDerivAt.sin (hasFDerivAt_coord7 6 0)).neg).congr_fderiv
      (by ext v; simp [proj7_apply])
  have h8a : HasFDerivAt (fun y : V7 ↦ y 2 * Real.cos (y 6)) (proj7 2) 0 := by
    have hmul := (hasFDerivAt_coord7 2 0).mul (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))
    exact hmul.congr_fderiv (by ext v; simp [proj7_apply])
  have h8 : HasFDerivAt (fun y : V7 ↦ a y * (y 2 * Real.cos (y 6))) (a 0 • proj7 2) 0 :=
    (ha_fderiv.mul h8a).congr_fderiv (by ext v; simp [proj7_apply])
  have h9 : HasFDerivAt (fun y : V7 ↦ a y * Real.cos (y 6)) da 0 :=
    (ha_fderiv.mul (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))).congr_fderiv (by ext v; simp)
  have h0c : HasFDerivAt (fun _ : V7 ↦ (0 : ℝ)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
    hasFDerivAt_const (0 : ℝ) (0 : V7)
  have hD : tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedCData.ι y
        (V y)) W 0) =
      curvedCData.pushL 0 (toT7 0 ((da (ofT7 (W 0))) • e7 6)) +
        ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) + ((-a 0 * b) • cCW1 0) := by
    rw [hmf, flatAmbientDeriv_v12_8 curvedCData.hι h2 h3 h0c h0c h0c h0c h8 h9 W,
      toT7_smul, map_smul, show e7 6 = curvedCData.f7 0 from rfl, curvedCData.pushL_f7]
    have hW0 := hmem 0 (W 0) (hWD 0)
    have hW2 : proj7 2 (ofT7 (W 0)) = 0 := by rw [hW0]; simp [proj7_apply, e7_apply]
    have hW6 : proj7 6 (ofT7 (W 0)) = b := by rw [hW0]; simp [proj7_apply, e7_apply, b]
    ext i; fin_cases i <;> simp [curvedCData, cCF7, cCW1, v12_8_apply, hW2, hW6]
  have hconn := (mkGW_gauss_decomp curvedCData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedCData 0 _).mpr
      ⟨-a 0 * b, 0, 0, by simp [curvedCData]⟩) hD).1
  rw [hconn, mkOrthogonalSASI_Dstar_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **Formalization Note 4 (`main.tex:819-830`, Theorem `\label{C}` necessity)**:
there exists a smooth curved proper `SASISubmanifold` of `(ℝ¹²₂, \bar{ρ}, \bar{J})` such that
`D^*` is parallel at `0` (`∀ V W ∈ Γ(D^*), ∇_W V ∈ D^*` at `0`), yet for the constant section
`V = F₇ ∈ Γ(D^*)`, `A_{w V} V` has a nonzero `D''` component and `∇^s_V(w V)` has a nonzero
`μ` component at `0`. -/
theorem erratum_theoremC_necessity :
    ∃ (ι : V7 → V12)
      (L : PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric ι)
      (S : SASISubmanifold L indefR12IsKaehler)
      (Damb : PseudoRiemannian.AmbientDerivAlong (I' := 𝓘(ℝ, V7)) indefR12Metric indefR12Cov ι)
      (GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb),
      S.IsProper ∧
      (∀ (V W : Π y : V7, TangentSpace 𝓘(ℝ, V7) y),
        MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
          (fun y ↦ TotalSpace.mk' V7 y (V y)) (0 : V7) →
        MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
          (fun y ↦ TotalSpace.mk' V7 y (W y)) (0 : V7) →
        (∀ y, V y ∈ S.Dstar y) → (∀ y, W y ∈ S.Dstar y) →
        GW.inducedConn W V (0 : V7) ∈ S.Dstar (0 : V7)) ∧
      (let V : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 6)
       (∀ y, V y ∈ S.Dstar y) ∧
       (∃ z ∈ S.Dplus (0 : V7),
         PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric ι (0 : V7)
           (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) V (0 : V7)) z ≠ 0) ∧
       (∃ E ∈ S.mu (0 : V7),
         indefR12Metric (ι (0 : V7))
           (GW.connScreen (fun y ↦ S.transvJ y (V y)) V (0 : V7) :
             TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) E ≠ 0)) := by
  refine ⟨curvedCData.ι, mkOrthogonalLightlike curvedCData, mkOrthogonalSASI curvedCData,
    flatAmbientDeriv curvedCData.ι curvedCData.hι, {},
    mkOrthogonalSASI_isProper curvedCData, curvedC_Dstar_parallel_zero, ?_⟩
  dsimp only
  let V : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 6)
  let S := mkOrthogonalSASI curvedCData
  let Damb := flatAmbientDeriv curvedCData.ι curvedCData.hι
  let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov
      (mkOrthogonalLightlike curvedCData) Damb := {}
  have hwV : (fun y ↦ S.transvJ y (V y)) = fun y ↦ v12ToTangentV12 (curvedCData.ι y) (cCW2 y) :=
    funext (mkOrthogonalSASI_transvJ_f7 curvedCData)
  have h0c : HasFDerivAt (fun _ : V7 ↦ (0 : ℝ)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
    hasFDerivAt_const (0 : ℝ) (0 : V7)
  have hD : tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (V y)) V 0) =
      curvedCData.pushL 0 (toT7 0 ((1 / 2 : ℝ) • e7 2)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (-(1 / 2 : ℝ) • cCW3 0) := by
    rw [hwV]
    have h2 : HasFDerivAt (fun y : V7 ↦ Real.sin (y 6)) (proj7 6) 0 :=
      (HasFDerivAt.sin (hasFDerivAt_coord7 6 0)).congr_fderiv (by ext v; simp [proj7_apply])
    have h3 : HasFDerivAt (fun y : V7 ↦ -y 2 * Real.sin (y 6)) 0 0 :=
      ((hasFDerivAt_coord7 2 0).neg.mul (HasFDerivAt.sin (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp)
    have h8 : HasFDerivAt (fun y : V7 ↦ -Real.cos (y 6)) 0 0 :=
      (HasFDerivAt.cos (hasFDerivAt_coord7 6 0)).neg.congr_fderiv (by ext v; simp)
    have h9 : HasFDerivAt (fun y : V7 ↦ y 2 * Real.cos (y 6)) (proj7 2) 0 :=
      ((hasFDerivAt_coord7 2 0).mul (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    dsimp only [cCW2]
    rw [flatAmbientDeriv_v12_8 curvedCData.hι h2 h3 h0c h0c h0c h0c h8 h9 V,
      toT7_smul, map_smul, show e7 2 = curvedCData.f3 0 from rfl, curvedCData.pushL_f3]
    ext i; fin_cases i <;>
      simp [curvedCData, cCF3, cCW3, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, V];
      norm_num
  have hGW := mkGW_decomp curvedCData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedCData 0 _).mpr
      ⟨0, 0, -(1 / 2), by simp [curvedCData]⟩) hD
  refine ⟨fun y ↦ by rw [mkOrthogonalSASI_Dstar_eq]; exact Submodule.subset_span rfl, ?_, ?_⟩
  · refine ⟨toT7 0 (e7 2), by
        rw [mkOrthogonalSASI_Dplus_eq]; exact Submodule.mem_sup_left (Submodule.subset_span rfl),
          ?_⟩
    rw [hGW.1, PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply,
      map_neg, toT7_smul, map_smul]
    change indefR12Bilin (-((1 / 2 : ℝ) •
        tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedCMap 0 (toT7 0 (e7 2)))))
      (tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedCMap 0 (toT7 0 (e7 2)))) ≠ 0
    rw [curvedCMap_mfderiv 0 2, map_neg, neg_apply, map_smul, smul_apply]
    change -((1 / 2 : ℝ) • indefR12Bilin (cCF3 0) (cCF3 0)) ≠ 0
    dsimp only [cCF3]; rw [indefR12Bilin_v12_8]; norm_num
  · refine ⟨v12ToTangentV12 (curvedCData.ι 0) (cCW3 0), by
        rw [mkOrthogonalSASI_mu_eq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl), ?_⟩
    rw [hGW.2, indefR12Metric_apply]
    change indefR12Bilin (-(1 / 2 : ℝ) • cCW3 0) (cCW3 0) ≠ 0
    rw [map_smul, smul_apply]; dsimp only [cCW3]; rw [indefR12Bilin_v12_8]; norm_num

/-! ### 3. Counterexample 3: Necessity of Theorem `\label{D}` (`main.tex:864-874`) -/

private noncomputable def Ex1Open : TopologicalSpace.Opens V7 :=
  ⟨{y : V7 | 0 < y 2}, isOpen_lt continuous_const (proj7 2).continuous⟩

private noncomputable def ex1OpenMap (y : Ex1Open) : V12 := example1Map 0 0 y.1

private noncomputable def ex1Map00 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, -Real.cos (y 2), Real.sin (y 2), -y 2 * Real.cos (y 3),
      -y 2 * Real.sin (y 3), y 4, y 6, Real.cos (y 5), Real.sin (y 5), y 0, y 1]

private theorem ex1OpenMap_eq : ex1OpenMap = ex1Map00 ∘ Subtype.val := by
  funext y
  refine congrArg (WithLp.equiv 2 (Fin 12 → ℝ)).symm (funext fun i ↦ ?_)
  fin_cases i <;> simp [Real.cos_zero, Real.sin_zero]

private theorem ex1_v12_8 (t m l : ℝ) :
    ex1F3 t m = v12_8 (Real.sin t) (Real.cos t) (-Real.cos m) (-Real.sin m) 0 0 0 0 ∧
    ex1F4 t m = v12_8 0 0 (t * Real.sin m) (-t * Real.cos m) 0 0 0 0 ∧
    ex1F5 0 = v12_8 0 0 0 0 1 0 0 0 ∧ ex1F6 0 = v12_8 0 0 0 0 0 1 0 0 ∧
    ex1F7 l = v12_8 0 0 0 0 0 0 (-Real.sin l) (Real.cos l) ∧
    ex1W1 t = v12_8 (-Real.cos t) (Real.sin t) 0 0 0 0 0 0 ∧
    ex1W2 l = v12_8 0 0 0 0 0 0 (-Real.cos l) (-Real.sin l) ∧
    ex1W3 t m = v12_8 (Real.sin t) (Real.cos t) (Real.cos m) (Real.sin m) 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [ex1F3_apply, ex1F4_apply, ex1F5_apply, ex1F6_apply,
      ex1F7_apply, ex1W1_apply, ex1W2_apply, ex1W3_apply, v12_8_apply])

private theorem ex1OpenMap_contMDiff : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ ex1OpenMap := by
  rw [ex1OpenMap_eq]
  refine (contMDiff_v12_8 (contDiff_coord7 2).cos.neg (contDiff_coord7 2).sin
    ((contDiff_coord7 2).neg.mul (contDiff_coord7 3).cos)
    ((contDiff_coord7 2).neg.mul (contDiff_coord7 3).sin)
    (contDiff_coord7 4) (contDiff_coord7 6)
    (contDiff_coord7 5).cos (contDiff_coord7 5).sin).comp contMDiff_subtype_val

private theorem ex1OpenMap_mfderiv (y : Ex1Open) :
    let F : Fin 7 → V12 :=
      ![ex1F1 0, ex1F2 0, ex1F3 (y.1 2) (y.1 3), ex1F4 (y.1 2) (y.1 3),
        ex1F5 0, ex1F7 (y.1 5), ex1F6 0]
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1OpenMap y (toT7 y (e7 k))) =
      F k := by
  intro F k
  rw [ex1OpenMap_eq, TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  have h8 := ex1_v12_8 (y.1 2) (y.1 3) (y.1 5)
  refine mfderiv_v12_8_map y.1 F (HasFDerivAt.cos (hasFDerivAt_coord7 2 y.1)).neg
    (HasFDerivAt.sin (hasFDerivAt_coord7 2 y.1))
    ((hasFDerivAt_coord7 2 y.1).neg.mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 y.1)))
    ((hasFDerivAt_coord7 2 y.1).neg.mul (HasFDerivAt.sin (hasFDerivAt_coord7 3 y.1)))
    (hasFDerivAt_coord7 4 y.1) (hasFDerivAt_coord7 6 y.1)
    (HasFDerivAt.cos (hasFDerivAt_coord7 5 y.1))
    (HasFDerivAt.sin (hasFDerivAt_coord7 5 y.1)) rfl rfl
    (fun j hj ↦ by dsimp only [F]; fin_cases j <;> (try exact absurd hj (by decide)) <;>
      simp [h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, v12_8_coords])
    (fun j hj ↦ by fin_cases j <;> (try exact absurd hj (by decide)) <;>
      simp [proj7_apply, e7_apply])
    (fun j hj ↦ by
      fin_cases j <;> (try exact absurd hj (by decide)) <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [F, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, v12_8_apply, proj7_apply,
            e7_apply])) k

private theorem ex1_ortho (x : Ex1Open) :
    ∀ i j : Fin 8, i ≠ j →
      let b : Fin 8 → V12 := ![ex1F3 (x.1 2) (x.1 3), ex1F4 (x.1 2) (x.1 3), ex1F5 0, ex1F6 0,
        ex1F7 (x.1 5), ex1W1 (x.1 2), ex1W2 (x.1 5), ex1W3 (x.1 2) (x.1 3)]
      indefR12Bilin (b i) (b j) = 0 := by
  have h8 := ex1_v12_8 (x.1 2) (x.1 3) (x.1 5)
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_; rw [vec8_eq]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (dsimp only; simp only [h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
      h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2]
     rw [indefR12Bilin_v12_8]; first | ring1 | (ring_nf; simp only [Real.cos_sq']; ring1))

private noncomputable def ex1Data : OrthogonalSASIData Ex1Open where
  ι := ex1OpenMap; hι := ex1OpenMap_contMDiff
  f3 _ := e7 2; f4 _ := e7 3; f5 _ := e7 4; f6 _ := e7 6; f7 _ := e7 5
  F3 x := ex1F3 (x.1 2) (x.1 3); F4 x := ex1F4 (x.1 2) (x.1 3); F5 _ := ex1F5 0
  F6 _ := ex1F6 0; F7 x := ex1F7 (x.1 5); W1 x := ex1W1 (x.1 2); W2 x := ex1W2 (x.1 5)
  W3 x := ex1W3 (x.1 2) (x.1 3); α3 x := (x.1 2)⁻¹; β3 _ := 1; α4 x := -(x.1 2 / 2)
  β4 x := x.1 2 / 2; c5 _ := 1
  hF1 x := ex1OpenMap_mfderiv x 0; hF2 x := ex1OpenMap_mfderiv x 1
  hF3 x := ex1OpenMap_mfderiv x 2; hF4 x := ex1OpenMap_mfderiv x 3
  hF5 x := ex1OpenMap_mfderiv x 4; hF6 x := ex1OpenMap_mfderiv x 6
  hF7 x := ex1OpenMap_mfderiv x 5
  hf_coords _ := by simp [e7_apply]
  h8_coords x i := by
    have h8 := ex1_v12_8 (x.1 2) (x.1 3) (x.1 5); rw [vec8_eq]
    fin_cases i <;> dsimp only <;> simp [h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
      h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2, v12_8_apply]
  h8_ortho := ex1_ortho
  h8_pos x i := by
    rcases ex1_metric_relations 0 0 (x.1 2) (x.1 3) (x.1 5) with
      ⟨_, _, _, _, _, _, _, _, h3, h4, h5, h6, h7, hw1, hw2, hw3, _, _, _⟩
    fin_cases i
    · change 0 < indefR12Bilin (ex1F3 (x.1 2) (x.1 3)) (ex1F3 (x.1 2) (x.1 3)); linarith
    · change 0 < indefR12Bilin (ex1F4 (x.1 2) (x.1 3)) (ex1F4 (x.1 2) (x.1 3))
      rw [h4]; exact sq_pos_of_pos x.2
    · change 0 < indefR12Bilin (ex1F5 0) (ex1F5 0); linarith
    · change 0 < indefR12Bilin (ex1F6 0) (ex1F6 0); linarith
    · change 0 < indefR12Bilin (ex1F7 (x.1 5)) (ex1F7 (x.1 5)); linarith
    · change 0 < indefR12Bilin (ex1W1 (x.1 2)) (ex1W1 (x.1 2)); linarith
    · change 0 < indefR12Bilin (ex1W2 (x.1 5)) (ex1W2 (x.1 5)); linarith
    · change 0 < indefR12Bilin (ex1W3 (x.1 2) (x.1 3)) (ex1W3 (x.1 2) (x.1 3)); linarith
  hα3_ne x := inv_ne_zero x.2.ne'; hβ3_ne _ := one_ne_zero
  hα4_ne x := neg_ne_zero.mpr (half_pos x.2).ne'; hβ4_ne x := (half_pos x.2).ne'
  hc5_ne _ := one_ne_zero
  hJ_F5 _ := by rw [(ex1_J_relations 0 0 1 0 0 one_ne_zero).2.1, one_smul]
  hJ_F7 x := (ex1_J_relations 0 0 (x.1 2) (x.1 3) (x.1 5) x.2.ne').2.2.1
  hJ_F3 x := by
    rw [(ex1_J_relations 0 0 (x.1 2) (x.1 3) (x.1 5) x.2.ne').2.2.2.2.1, one_smul, add_comm]
  hJ_F4 x := by
    rw [(ex1_J_relations 0 0 (x.1 2) (x.1 3) (x.1 5) x.2.ne').2.2.2.2.2.1, neg_smul,
      sub_eq_add_neg, add_comm]

private theorem ex1Open_Dplus_parallel :
    let L := mkOrthogonalLightlike ex1Data
    let S := mkOrthogonalSASI ex1Data
    let Damb := flatAmbientDeriv ex1Data.ι ex1Data.hι
    let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb := {}
    ∀ (x : Ex1Open) (Z U : Π y : Ex1Open, TangentSpace 𝓘(ℝ, V7) y),
      MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
        (fun y ↦ TotalSpace.mk' V7 y (U y)) x →
      (∀ y, U y ∈ S.Dplus y) → GW.inducedConn Z U x ∈ S.Dplus x := by
  intro L S Damb GW x Z U hU hUD
  have hU_span : ∀ y : Ex1Open,
      U y = ofT7 (U y) 2 • toT7 y (e7 2) + ofT7 (U y) 3 • toT7 y (e7 3) := fun y ↦ by
    have hu := hUD y; dsimp only [S] at hu; rw [mkOrthogonalSASI_Dplus_eq] at hu
    rcases Submodule.mem_sup.mp hu with ⟨_, hu2, _, hu3, heq⟩
    rw [Submodule.mem_span_singleton] at hu2 hu3; rcases hu2 with ⟨a, rfl⟩; rcases hu3 with ⟨b, rfl⟩
    have heq' : a • e7 2 + b • e7 3 = ofT7 (U y) := by
      rw [← ofT7_toT7 y (a • e7 2 + b • e7 3), toT7_add, toT7_smul, toT7_smul]
      exact congrArg ofT7 heq
    have ha : a = ofT7 (U y) 2 := by
      simpa [e7_apply] using congrFun (congrArg WithLp.ofLp heq') 2
    have hb : b = ofT7 (U y) 3 := by
      simpa [e7_apply] using congrFun (congrArg WithLp.ofLp heq') 3
    rw [← ha, ← hb]; exact heq.symm
  let g : Ex1Open → V12 := fun y ↦ tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (U y))
  have hg_eq : g = fun y ↦ ofT7 (U y) 2 • ex1F3 (y.1 2) (y.1 3) +
      ofT7 (U y) 3 • ex1F4 (y.1 2) (y.1 3) := by
    funext y; dsimp only [g]; conv_lhs => rw [hU_span y, map_add, map_smul, map_smul]
    change ofT7 (U y) 2 • tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (toT7 y (e7 2))) +
      ofT7 (U y) 3 • tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (toT7 y (e7 3))) = _
    rw [show tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (toT7 y (e7 2))) =
        ex1Data.F3 y from ex1Data.hF3 y,
      show tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (toT7 y (e7 3))) =
        ex1Data.F4 y from ex1Data.hF4 y]
    dsimp only [ex1Data]
  have hU_ofT7 := (mdiffAt_section_open_iff U).mp hU
  have hu2_diff : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, ℝ) (fun y ↦ ofT7 (U y) 2) x :=
    (proj7 2).differentiableAt.mdifferentiableAt.comp x hU_ofT7
  have hu3_diff : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, ℝ) (fun y ↦ ofT7 (U y) 3) x :=
    (proj7 3).differentiableAt.mdifferentiableAt.comp x hU_ofT7
  have hF3_diff : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, V12)
      (fun y : Ex1Open ↦ ex1F3 (y.1 2) (y.1 3)) x :=
    ((((((contDiff_coord7 2).sin.smul contDiff_const).add
      ((contDiff_coord7 2).cos.smul contDiff_const)).sub
      ((contDiff_coord7 3).cos.smul contDiff_const)).sub
      ((contDiff_coord7 3).sin.smul contDiff_const)).contMDiff.comp
      contMDiff_subtype_val).mdifferentiableAt (by simp)
  have hF4_diff : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, V12)
      (fun y : Ex1Open ↦ ex1F4 (y.1 2) (y.1 3)) x :=
    (((((contDiff_coord7 2).mul (contDiff_coord7 3).sin).smul contDiff_const).sub
      (((contDiff_coord7 2).mul (contDiff_coord7 3).cos).smul contDiff_const)).contMDiff.comp
      contMDiff_subtype_val).mdifferentiableAt (by simp)
  have hg_diff : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, V12) g x := by
    rw [hg_eq]; exact (hu2_diff.smul hF3_diff).add (hu3_diff.smul hF4_diff)
  let w : V12 := tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y
    (U y)) Z x)
  have hw_zero : ∀ i : Fin 12, i ∉ ({2, 3, 4, 5} : Finset (Fin 12)) → w i = 0 := by
    intro i hi
    have hcomp : (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 12 ↦ ℝ) i) ∘ g = fun _ ↦ (0 : ℝ) := by
      funext y; change g y i = 0; rw [hg_eq]
      fin_cases i <;> simp at hi <;> simp [ex1F3_apply, ex1F4_apply]
    have hmf := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 12 ↦ ℝ) i).hasMFDerivAt.comp x
      hg_diff.hasMFDerivAt).mfderiv
    rw [hcomp, mfderiv_const] at hmf
    dsimp only [w]; rw [flatAmbientDeriv_deriv_eq ex1Data.hι hg_diff Z]
    exact (DFunLike.congr_fun hmf (Z x)).symm
  let t : ℝ := x.1 2; let m : ℝ := x.1 3
  let p : ℝ := w 2 * Real.sin t + w 3 * Real.cos t
  let q : ℝ := -w 2 * Real.cos t + w 3 * Real.sin t
  let r : ℝ := w 4 * Real.cos m + w 5 * Real.sin m
  let s : ℝ := w 4 * Real.sin m - w 5 * Real.cos m
  let c3 : ℝ := (p - r) / 2; let c4 : ℝ := s / t; let cw1 : ℝ := q; let cw3 : ℝ := (p + r) / 2
  have hD : w = ex1Data.pushL x (toT7 x (c3 • e7 2 + c4 • e7 3)) +
      ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) + (cw1 • ex1Data.W1 x + cw3 • ex1Data.W3 x) := by
    rw [toT7_add, map_add, toT7_smul, toT7_smul, map_smul, map_smul,
      show e7 2 = ex1Data.f3 x from rfl, ex1Data.pushL_f3,
      show e7 3 = ex1Data.f4 x from rfl, ex1Data.pushL_f4]
    have ht0 : t ≠ 0 := x.2.ne'
    have htrig1 := Real.cos_sq_add_sin_sq t; have htrig2 := Real.cos_sq_add_sin_sq m
    have hc4_sin : c4 * (t * Real.sin m) = s * Real.sin m := by
      dsimp only [c4]; rw [← mul_assoc, div_mul_cancel₀ _ ht0]
    have hc4_cos : c4 * (t * Real.cos m) = s * Real.cos m := by
      dsimp only [c4]; rw [← mul_assoc, div_mul_cancel₀ _ ht0]
    have h8 := ex1_v12_8 t m (x.1 5)
    dsimp only [ex1Data]; rw [h8.1, h8.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.2]
    ext i; fin_cases i <;>
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        v12_8_apply, ex1N1_apply, ex1N2_apply] <;>
      (try (rw [hw_zero _ (by decide)]; norm_num))
    · dsimp only [c3, cw1, cw3, p, q, r, m]; norm_num
      conv_lhs => rw [← mul_one (w 2), ← htrig1]
      ring
    · dsimp only [c3, cw1, cw3, p, q, r, m]; norm_num
      conv_lhs => rw [← mul_one (w 3), ← htrig1]
      ring
    · norm_num; rw [hc4_sin]; dsimp only [c3, cw3, p, r, s]
      conv_lhs => rw [← mul_one (w 4), ← htrig2]
      ring
    · norm_num; rw [hc4_cos]; dsimp only [c3, cw3, p, r, s]
      conv_lhs => rw [← mul_one (w 5), ← htrig2]
      ring
  have hconn := (mkGW_gauss_decomp ex1Data x _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff ex1Data x _).mpr ⟨cw1, 0, cw3, by simp⟩)
    hD).1
  rw [hconn, mkOrthogonalSASI_Dplus_eq]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- **Formalization Note 5 (`main.tex:864-874`, Theorem `\label{D}` necessity)**:
on the nonlinear Example 1 immersion `example1Map 0 0` restricted to `{y : V7 | 0 < y 2}`,
`D''` is parallel everywhere (`∀ x Z U, ... → ∇_Z U ∈ D''`), yet at `(0, 0, π/2, 0, 0, 0, 0)`
for `Z = F₃ ∈ Γ(D'')`, `h^s(Z, T Z) + ∇^s_Z(w Z) = (1/2) W₃ ∈ μ` and nonzero. -/
theorem erratum_theoremD_necessity :
    ∃ (U0 : TopologicalSpace.Opens V7) (ι : U0 → V12)
      (L : PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric ι)
      (S : SASISubmanifold L indefR12IsKaehler)
      (Damb : PseudoRiemannian.AmbientDerivAlong (I' := 𝓘(ℝ, V7)) indefR12Metric indefR12Cov ι)
      (GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb),
      S.IsProper ∧
      (∀ (x : U0) (Z U : Π y : U0, TangentSpace 𝓘(ℝ, V7) y),
        MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
          (fun y ↦ TotalSpace.mk' V7 y (U y)) x →
        (∀ y, U y ∈ S.Dplus y) → GW.inducedConn Z U x ∈ S.Dplus x) ∧
      (∃ (y₀ : U0), let Z : Π y : U0, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
        (∀ y, Z y ∈ S.Dplus y) ∧
        ((GW.hS Z (fun y ↦ S.tanJ y (Z y)) y₀ : TangentSpace 𝓘(ℝ, V12) (ι y₀)) +
          (GW.connScreen (fun y ↦ S.transvJ y (Z y)) Z y₀ : TangentSpace 𝓘(ℝ, V12) (ι y₀)) ∈
          S.mu y₀) ∧
        ((GW.hS Z (fun y ↦ S.tanJ y (Z y)) y₀ : TangentSpace 𝓘(ℝ, V12) (ι y₀)) +
          (GW.connScreen (fun y ↦ S.transvJ y (Z y)) Z y₀ : TangentSpace 𝓘(ℝ, V12) (ι y₀)) ≠
          0)) := by
  refine ⟨Ex1Open, ex1Data.ι, mkOrthogonalLightlike ex1Data, mkOrthogonalSASI ex1Data,
    flatAmbientDeriv ex1Data.ι ex1Data.hι, {},
    mkOrthogonalSASI_isProper ex1Data, ex1Open_Dplus_parallel, ?_⟩
  let y₀ : Ex1Open := ⟨(WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, Real.pi / 2, 0, 0, 0, 0],
    show 0 < (!₂[0, 0, Real.pi / 2, 0, 0, 0, 0] : V7) 2 from by simp [Real.pi_pos]⟩
  refine ⟨y₀, ?_⟩; dsimp only
  let Z : Π y : Ex1Open, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
  let S := mkOrthogonalSASI ex1Data
  let Damb := flatAmbientDeriv ex1Data.ι ex1Data.hι
  let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov
      (mkOrthogonalLightlike ex1Data) Damb := {}
  have hTZ_ext : (fun y : Ex1Open ↦ tangentV12ToV12
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (S.tanJ y (Z y)))) =
      (fun z : V7 ↦ Real.sin (z 3) • e12 4 - Real.cos (z 3) • e12 5) ∘ Subtype.val := by
    funext y
    rw [show S.tanJ y (Z y) = ex1Data.α3 y • toT7 y (e7 3) from mkOrthogonalSASI_tanJ_f3 ex1Data y,
      map_smul]
    change ex1Data.α3 y • tangentV12ToV12
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (toT7 y (e7 3))) = _
    rw [show tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (toT7 y (e7 3))) =
      ex1Data.F4 y from ex1Data.hF4 y]
    have hy2 : y.1 2 ≠ 0 := ne_of_gt y.2
    ext i; fin_cases i <;> simp [ex1Data, ex1F4_apply, inv_mul_cancel_left₀ hy2]
  have hTZ_deriv : tangentV12ToV12 (Damb.deriv
      (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1Data.ι y (S.tanJ y (Z y))) Z y₀) =
      ex1Data.pushL y₀ (toT7 y₀ (0 : V7)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (0 : V12) := by
    let g_ext : V7 → V12 := fun z ↦ Real.sin (z 3) • e12 4 - Real.cos (z 3) • e12 5
    have hg_diff : HasFDerivAt g_ext
        (((Real.cos (y₀.1 3) • proj7 3).smulRight (e12 4)) -
          ((-Real.sin (y₀.1 3) • proj7 3).smulRight (e12 5))) y₀.1 :=
      ((HasFDerivAt.sin (hasFDerivAt_coord7 3 y₀.1)).smul_const (e12 4)).sub
        ((HasFDerivAt.cos (hasFDerivAt_coord7 3 y₀.1)).smul_const (e12 5))
    have hmd : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, V12) (g_ext ∘ Subtype.val) y₀ :=
      (HasMFDerivAt.mdifferentiableAt hg_diff.hasMFDerivAt).comp y₀
        (contMDiff_subtype_val (U := Ex1Open) (n := ∞) |>.mdifferentiableAt (by simp))
    rw [flatAmbientDeriv_deriv_eq ex1Data.hι (by rw [hTZ_ext]; exact hmd) Z, hTZ_ext,
      mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
    change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) g_ext y₀.1 (toT7 y₀.1 (e7 2))) = _
    have hsm : tangentV12ToV12
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) g_ext y₀.1 (toT7 y₀.1 (e7 2))) = 0 := by
      rw [hg_diff.hasMFDerivAt.mfderiv]
      change (Real.cos (y₀.1 3) * proj7 3 (e7 2)) • e12 4 -
        (-Real.sin (y₀.1 3) * proj7 3 (e7 2)) • e12 5 = 0
      simp [proj7_apply]
    rw [hsm, show toT7 y₀ (0 : V7) = 0 from rfl, map_zero]
    ext i; fin_cases i <;> simp
  have h1 := (mkGW_gauss_decomp ex1Data y₀ _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff ex1Data y₀ _).mpr ⟨0, 0, 0, by simp⟩)
    hTZ_deriv).2.2
  have hwZ_ext : (fun y : Ex1Open ↦ tangentV12ToV12 (S.transvJ y (Z y))) =
      (fun z : V7 ↦ ex1W1 (z 2)) ∘ Subtype.val := by
    funext y; change tangentV12ToV12 (S.transvJ y (toT7 y (ex1Data.f3 y))) = _
    rw [mkOrthogonalSASI_transvJ_f3 ex1Data y]; simp [ex1Data]; rfl
  have hwZ_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (Z y)) Z y₀) =
      ex1Data.pushL y₀ (toT7 y₀ ((1 / 2 : ℝ) • e7 2)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ((1 / 2 : ℝ) • ex1Data.W3 y₀) := by
    let w_ext : V7 → V12 := fun z ↦ ex1W1 (z 2)
    have hw_diff : HasFDerivAt w_ext
        (((-(-Real.sin (y₀.1 2) • proj7 2)).smulRight (e12 2)) +
          ((Real.cos (y₀.1 2) • proj7 2).smulRight (e12 3))) y₀.1 :=
      ((HasFDerivAt.cos (hasFDerivAt_coord7 2 y₀.1)).neg.smul_const (e12 2)).add
        ((HasFDerivAt.sin (hasFDerivAt_coord7 2 y₀.1)).smul_const (e12 3))
    have hmd : MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, V12) (w_ext ∘ Subtype.val) y₀ :=
      (HasMFDerivAt.mdifferentiableAt hw_diff.hasMFDerivAt).comp y₀
        (contMDiff_subtype_val (U := Ex1Open) (n := ∞) |>.mdifferentiableAt (by simp))
    rw [flatAmbientDeriv_deriv_eq ex1Data.hι (by rw [hwZ_ext]; exact hmd) Z, hwZ_ext,
      mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
    change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) w_ext y₀.1 (toT7 y₀.1 (e7 2))) = _
    have hsm : tangentV12ToV12
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) w_ext y₀.1 (toT7 y₀.1 (e7 2))) = e12 2 := by
      rw [hw_diff.hasMFDerivAt.mfderiv]
      change (-(-Real.sin (y₀.1 2) * proj7 2 (e7 2))) • e12 2 +
        (Real.cos (y₀.1 2) * proj7 2 (e7 2)) • e12 3 = e12 2
      simp [y₀, proj7_apply]
    rw [hsm, toT7_smul, map_smul, show e7 2 = ex1Data.f3 y₀ from rfl, ex1Data.pushL_f3]
    ext i; fin_cases i <;> simp [ex1Data, ex1F3_apply, ex1W3_apply, y₀]; norm_num
  have h2 := (mkGW_decomp ex1Data y₀ _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff ex1Data y₀ _).mpr ⟨0, 0, 1 / 2, by simp⟩)
    hwZ_deriv).2
  refine ⟨fun y ↦ by
      rw [mkOrthogonalSASI_Dplus_eq]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl),
    ?_, ?_⟩
  · rw [h1, show v12ToTangentV12 (ex1Data.ι y₀) 0 = 0 from rfl, h2, zero_add,
      mkOrthogonalSASI_mu_eq]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · rw [h1, show v12ToTangentV12 (ex1Data.ι y₀) 0 = 0 from rfl, h2, zero_add]; intro h0
    have h2c := congrFun (congrArg WithLp.ofLp (congrArg tangentV12ToV12 h0)) 2
    change ((1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0) 2 = (0 : V12) 2 at h2c
    simp [ex1W3_apply] at h2c

end Papers.arxiv_2210_04509
