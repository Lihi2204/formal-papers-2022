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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curved SASI-Lightlike Submanifold Counterexamples for Theorems 10 and 11 in `ℝ¹²₂`

This module constructs explicit smooth curved proper `SASISubmanifold` instances in `(ℝ¹²₂, \bar{ρ},
\bar{J})` witnessing Counterexamples 4 and 5 (`arXiv:2210.04509v1`, Section 3) for Theorems
`\label{F}` and `\label{G}`.

## Main results

- `Papers.arxiv_2210_04509.erratum_theoremF_vacuous`: curved proper SASI submanifold where all
  printed conditions of Theorem 10(ii) hold at `0` while `h^s(F₅, F₇) ≠ 0`
  (`main.tex:982-994`).
- `Papers.arxiv_2210_04509.erratum_theoremG_missing_h`: curved proper SASI submanifold with
  `h(F₅, F₃) = 0` and `h^s(F₅, T F₃) ≠ 0` at `0`, where the repaired Theorem 11(ii) equation holds
  and the printed equation without `h^s(X, T Z)` fails (`main.tex:1021-1039`).
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-! ### 4. Counterexample 4: Vacuity in Theorem `\label{F}` (`main.tex:982-994`) -/

private theorem v12_8_apply (a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) (i : Fin 12) :
    v12_8 a2 a3 a4 a5 a6 a7 a8 a9 i = ![0, 0, a2, a3, a4, a5, a6, a7, a8, a9, 0, 0] i := rfl

private noncomputable def curvedFMap (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, y 2, 0, -y 2, y 3, y 4 * Real.cos (y 6), Real.exp (y 5) * Real.cos (y 6),
      y 4 * Real.sin (y 6), Real.exp (y 5) * Real.sin (y 6), y 0, y 1]

private noncomputable def cFF3 : V12 := v12_8 1 0 (-1) 0 0 0 0 0
private noncomputable def cFF4 : V12 := v12_8 0 0 0 1 0 0 0 0
private noncomputable def cFF5 (y : V7) : V12 :=
  v12_8 0 0 0 0 (Real.cos (y 6)) 0 (Real.sin (y 6)) 0
private noncomputable def cFF6 (y : V7) : V12 :=
  v12_8 0 0 0 0 0 (Real.exp (y 5) * Real.cos (y 6)) 0 (Real.exp (y 5) * Real.sin (y 6))
private noncomputable def cFF7 (y : V7) : V12 :=
  v12_8 0 0 0 0 (-y 4 * Real.sin (y 6)) (-Real.exp (y 5) * Real.sin (y 6))
    (y 4 * Real.cos (y 6)) (Real.exp (y 5) * Real.cos (y 6))
private noncomputable def cFW1 : V12 := v12_8 0 1 0 0 0 0 0 0
private noncomputable def cFW2 (y : V7) : V12 :=
  v12_8 0 0 0 0 (Real.exp (y 5) * Real.sin (y 6)) (-y 4 * Real.sin (y 6))
    (-Real.exp (y 5) * Real.cos (y 6)) (y 4 * Real.cos (y 6))
private noncomputable def cFW3 : V12 := v12_8 (-1) 0 (-1) 0 0 0 0 0

private theorem curvedFMap_contMDiff : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ curvedFMap :=
  contMDiff_v12_8 (contDiff_coord7 2) contDiff_const (contDiff_coord7 2).neg (contDiff_coord7 3)
    ((contDiff_coord7 4).mul (contDiff_coord7 6).cos)
    ((contDiff_coord7 5).exp.mul (contDiff_coord7 6).cos)
    ((contDiff_coord7 4).mul (contDiff_coord7 6).sin)
    ((contDiff_coord7 5).exp.mul (contDiff_coord7 6).sin)

private theorem curvedFMap_mfderiv (y : V7) :
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFMap y (toT7 y (e7 k))) =
      ![ex1F1 0, ex1F2 0, cFF3, cFF4, cFF5 y, cFF6 y, cFF7 y] k :=
  mfderiv_v12_8_map_cols y cFF3 cFF4 (cFF5 y) (cFF6 y) (cFF7 y)
    (hasFDerivAt_coord7 2 y) (hasFDerivAt_const (0 : ℝ) y)
    (hasFDerivAt_coord7 2 y).neg (hasFDerivAt_coord7 3 y)
    ((hasFDerivAt_coord7 4 y).mul (HasFDerivAt.cos (hasFDerivAt_coord7 6 y)))
    ((HasFDerivAt.exp (hasFDerivAt_coord7 5 y)).mul (HasFDerivAt.cos (hasFDerivAt_coord7 6 y)))
    ((hasFDerivAt_coord7 4 y).mul (HasFDerivAt.sin (hasFDerivAt_coord7 6 y)))
    ((HasFDerivAt.exp (hasFDerivAt_coord7 5 y)).mul (HasFDerivAt.sin (hasFDerivAt_coord7 6 y)))
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _)
    (fun k hk ↦ by fin_cases k <;> (try exact absurd hk (by decide)) <;> simp [proj7_apply,
      e7_apply])
    (fun k hk ↦ by
      fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [cFF3, cFF4, cFF5, cFF6, cFF7, v12_8_apply, proj7_apply, e7_apply] <;> ring))

private theorem cF_ortho (x : V7) :
    ∀ i j : Fin 8, i ≠ j →
      let b : Fin 8 → V12 := ![cFF3, cFF4, cFF5 x, cFF6 x, cFF7 x, cFW1, cFW2 x, cFW3]
      indefR12Bilin (b i) (b j) = 0 := by
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_
  rw [vec8_eq]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (dsimp only; simp only [cFF3, cFF4, cFF5, cFF6, cFF7, cFW1, cFW2, cFW3]
     rw [indefR12Bilin_v12_8]; ring)

private noncomputable def curvedFData : OrthogonalSASIData V7 where
  ι := curvedFMap
  hι := curvedFMap_contMDiff
  f3 _ := e7 2; f4 _ := e7 3; f5 _ := e7 4; f6 _ := e7 5; f7 _ := e7 6
  F3 _ := cFF3; F4 _ := cFF4; F5 := cFF5; F6 := cFF6; F7 := cFF7
  W1 _ := cFW1; W2 := cFW2; W3 _ := cFW3
  α3 _ := -1; β3 _ := 1; α4 _ := 1 / 2; β4 _ := 1 / 2; c5 y := Real.exp (-y 5)
  hF1 x := curvedFMap_mfderiv x 0; hF2 x := curvedFMap_mfderiv x 1
  hF3 x := curvedFMap_mfderiv x 2; hF4 x := curvedFMap_mfderiv x 3
  hF5 x := curvedFMap_mfderiv x 4; hF6 x := curvedFMap_mfderiv x 5
  hF7 x := curvedFMap_mfderiv x 6
  hf_coords _ := by simp [e7_apply]
  h8_coords x i := by fin_cases i <;> exact v12_8_coords _ _ _ _ _ _ _ _
  h8_ortho := cF_ortho
  h8_pos x i := by
    have h1 : Real.cos (x 6) ^ 2 + Real.sin (x 6) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hexp : 0 < Real.exp (x 5) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    fin_cases i
    · change 0 < indefR12Bilin cFF3 cFF3; dsimp only [cFF3]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin cFF4 cFF4; dsimp only [cFF4]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin (cFF5 x) (cFF5 x)
      dsimp only [cFF5]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin (cFF6 x) (cFF6 x)
      suffices h : indefR12Bilin (cFF6 x) (cFF6 x) = Real.exp (x 5) ^ 2 by rw [h]; exact hexp
      dsimp only [cFF6]; rw [indefR12Bilin_v12_8]; linear_combination Real.exp (x 5) ^ 2 * h1
    · change 0 < indefR12Bilin (cFF7 x) (cFF7 x)
      suffices h : indefR12Bilin (cFF7 x) (cFF7 x) = x 4 ^ 2 + Real.exp (x 5) ^ 2 by
        rw [h]; linarith [sq_nonneg (x 4)]
      dsimp only [cFF7]; rw [indefR12Bilin_v12_8]
      linear_combination (x 4 ^ 2 + Real.exp (x 5) ^ 2) * h1
    · change 0 < indefR12Bilin cFW1 cFW1; dsimp only [cFW1]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin (cFW2 x) (cFW2 x)
      suffices h : indefR12Bilin (cFW2 x) (cFW2 x) = x 4 ^ 2 + Real.exp (x 5) ^ 2 by
        rw [h]; linarith [sq_nonneg (x 4)]
      dsimp only [cFW2]; rw [indefR12Bilin_v12_8]
      linear_combination (x 4 ^ 2 + Real.exp (x 5) ^ 2) * h1
    · change 0 < indefR12Bilin cFW3 cFW3; dsimp only [cFW3]; rw [indefR12Bilin_v12_8]; norm_num
  hα3_ne _ := by norm_num
  hβ3_ne _ := one_ne_zero
  hα4_ne _ := by norm_num
  hβ4_ne _ := by norm_num
  hc5_ne _ := Real.exp_ne_zero _
  hJ_F5 y := by
    dsimp only [cFF5, cFF6]; rw [indefR12J₀_v12_8, v12_8_smul]
    simp [← mul_assoc, ← Real.exp_add]
  hJ_F7 y := by dsimp only [cFF7, cFW2]; rw [indefR12J₀_v12_8]; ring_nf
  hJ_F3 _ := by dsimp only [cFF3, cFF4, cFW1]; rw [indefR12J₀_v12_8, v12_8_smul, one_smul,
    v12_8_add]; congr 1 <;> ring
  hJ_F4 _ := by dsimp only [cFF4, cFF3, cFW3]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul,
    v12_8_add]; congr 1 <;> ring

/-- **Formalization Note 6 (`main.tex:982-994`, Theorem 10(ii) `\label{F}`)**:
there exists a smooth curved proper `SASISubmanifold` of `(ℝ¹²₂, \bar{ρ}, \bar{J})` such that for
`X = F₅ ∈ Γ(D) ⊆ Γ(D')` and `V = F₇ ∈ Γ(D^*)` at `0`:
1. `D^l(X, w V) = 0`;
2. for all `w ∈ D^*`, `C_s(J(dι w)) = 0` (so `g(∇^s_X(w V), C_s E) = 0` holds vacuously);
3. for all `E ∈ μ`, `g_N(A_{w V} X, B E) = g(∇^s_X(w V), C_s E)` holds;
4. yet `h^s(X, V) ≠ 0` and `h(X, V) ≠ 0`. -/
theorem erratum_theoremF_vacuous :
    ∃ (ι : V7 → V12)
      (L : PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric ι)
      (S : SASISubmanifold L indefR12IsKaehler)
      (Damb : PseudoRiemannian.AmbientDerivAlong (I' := 𝓘(ℝ, V7)) indefR12Metric indefR12Cov ι)
      (GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb),
      S.IsProper ∧
      (let X : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 4)
       let V : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 6)
       (∀ y, X y ∈ S.D y) ∧ (∀ y, X y ∈ S.Dprime y) ∧ (∀ y, V y ∈ S.Dstar y) ∧
       (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) (0 : V7) :
         TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) = 0 ∧
       (∀ w ∈ S.Dstar (0 : V7),
         (L.screenTransvProj (0 : V7) (indefR12J.toEndomorphism (ι (0 : V7))
           (indefR12J.toEndomorphism (ι (0 : V7))
             (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι (0 : V7) w))) :
           TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) = 0) ∧
       (∀ E ∈ S.mu (0 : V7),
         PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric ι (0 : V7)
           (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X (0 : V7)) (S.tanTransvJ (0 : V7) E) =
           indefR12Metric (ι (0 : V7))
             (GW.connScreen (fun y ↦ S.transvJ y (V y)) X (0 : V7) :
               TangentSpace 𝓘(ℝ, V12) (ι (0 : V7)))
             (L.screenTransvProj (0 : V7) (indefR12J.toEndomorphism (ι (0 : V7)) E) :
               TangentSpace 𝓘(ℝ, V12) (ι (0 : V7)))) ∧
       (GW.hS X V (0 : V7) : TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) ≠ 0 ∧
       GW.secondFF X V (0 : V7) ≠ 0) := by
  refine ⟨curvedFData.ι, mkOrthogonalLightlike curvedFData, mkOrthogonalSASI curvedFData,
    flatAmbientDeriv curvedFData.ι curvedFData.hι, {},
    mkOrthogonalSASI_isProper curvedFData, ?_⟩
  dsimp only
  let L := mkOrthogonalLightlike curvedFData
  let S := mkOrthogonalSASI curvedFData
  let Damb := flatAmbientDeriv curvedFData.ι curvedFData.hι
  let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb := {}
  let X : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 4)
  let V : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 6)
  have h0c : HasFDerivAt (fun _ : V7 ↦ (0 : ℝ)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
    hasFDerivAt_const (0 : ℝ) (0 : V7)
  have hwV : (fun y ↦ S.transvJ y (V y)) =
      fun y ↦ v12ToTangentV12 (curvedFData.ι y) (cFW2 y) :=
    funext (mkOrthogonalSASI_transvJ_f7 curvedFData)
  have hwV_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (V y)) X 0) =
      curvedFData.pushL 0 (toT7 0 (e7 6)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (0 : V12) := by
    rw [hwV]
    have h6 : HasFDerivAt (fun z : V7 ↦ Real.exp (z 5) * Real.sin (z 6)) (proj7 6) (0 : V7) :=
      ((HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7))).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h7 : HasFDerivAt (fun z : V7 ↦ -z 4 * Real.sin (z 6)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (((hasFDerivAt_coord7 4 (0 : V7)).neg).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp)
    have h8 : HasFDerivAt (fun z : V7 ↦ -Real.exp (z 5) * Real.cos (z 6))
        (-proj7 5) (0 : V7) :=
      (((HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7))).neg).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h9 : HasFDerivAt (fun z : V7 ↦ z 4 * Real.cos (z 6)) (proj7 4) (0 : V7) :=
      ((hasFDerivAt_coord7 4 (0 : V7)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    dsimp only [cFW2]
    rw [flatAmbientDeriv_v12_8 curvedFData.hι h0c h0c h0c h0c h6 h7 h8 h9 X,
      show e7 6 = curvedFData.f7 0 from rfl, curvedFData.pushL_f7]
    ext i; fin_cases i <;> simp [curvedFData, cFF7, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply,
      X]
  have hGW := mkGW_decomp curvedFData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedFData 0 _).mpr ⟨0, 0, 0, by simp⟩)
    hwV_deriv
  have hDL0 : (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) 0 :
      TangentSpace 𝓘(ℝ, V12) (curvedFData.ι 0)) = 0 := by
    have hwg := GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) X 0
    have hwV0 : Damb.deriv (fun y ↦ S.transvJ y (V y)) X 0 =
        mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0 (toT7 0 (e7 6)) := by
      change tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (V y)) X 0) =
        tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0 (toT7 0 (e7 6)))
      rw [hwV_deriv, zero_smul, zero_smul, add_zero, add_zero, add_zero,
        show e7 6 = curvedFData.f7 0 from rfl, curvedFData.pushL_f7]
      exact (curvedFData.hF7 0).symm
    rw [hwV0, hGW.1, hGW.2, map_neg, neg_neg,
      show v12ToTangentV12 (curvedFData.ι 0) 0 = 0 from rfl, add_zero] at hwg
    exact add_eq_left.mp hwg.symm
  have hV_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι y
        (V y)) X 0) =
      curvedFData.pushL 0 (toT7 0 (0 : V7)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (-cFW2 0) := by
    have hmf : (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι y (V y)) =
        fun y ↦ v12ToTangentV12 (curvedFData.ι y) (cFF7 y) :=
      funext (fun y ↦ curvedFMap_mfderiv y 6)
    rw [hmf]
    have h6 : HasFDerivAt (fun z : V7 ↦ -z 4 * Real.sin (z 6)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (((hasFDerivAt_coord7 4 (0 : V7)).neg).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp)
    have h7 : HasFDerivAt (fun z : V7 ↦ -Real.exp (z 5) * Real.sin (z 6))
        (-proj7 6) (0 : V7) :=
      (((HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7))).neg).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h8 : HasFDerivAt (fun z : V7 ↦ z 4 * Real.cos (z 6)) (proj7 4) (0 : V7) :=
      ((hasFDerivAt_coord7 4 (0 : V7)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h9 : HasFDerivAt (fun z : V7 ↦ Real.exp (z 5) * Real.cos (z 6)) (proj7 5) (0 : V7) :=
      ((HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7))).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 6 0))).congr_fderiv
        (by ext v; simp [proj7_apply])
    dsimp only [cFF7]
    rw [flatAmbientDeriv_v12_8 curvedFData.hι h0c h0c h0c h0c h6 h7 h8 h9 X,
      show toT7 (0 : V7) (0 : V7) = 0 from rfl, map_zero]
    ext i; fin_cases i <;> simp [cFW2, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, X]
  have hG2 := mkGW_gauss_decomp curvedFData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedFData 0 _).mpr
      ⟨0, -1, 0, by simp [curvedFData]⟩) hV_deriv
  refine ⟨fun y ↦ by rw [mkOrthogonalSASI_D_eq]; exact Submodule.subset_span (Or.inl rfl),
    fun y ↦ Submodule.mem_sup_left
      (by rw [mkOrthogonalSASI_D_eq]; exact Submodule.subset_span (Or.inl rfl)),
    fun y ↦ by rw [mkOrthogonalSASI_Dstar_eq]; exact Submodule.subset_span rfl,
    hDL0, ?_, ?_, ?_, ?_⟩
  · intro w _
    have hJ2 : (indefR12J.toEndomorphism (curvedFData.ι 0)
        (indefR12J.toEndomorphism (curvedFData.ι 0)
          (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0 w))) =
        -mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0 w := by
      rw [indefR12J_toEndomorphism]
      exact indefR12J₀_sq _
    rw [hJ2, map_neg, Submodule.coe_neg, L.screenTransvProj_mfderiv, neg_zero]
  · intro E hE
    rw [hGW.1, hGW.2, show v12ToTangentV12 (curvedFData.ι 0) 0 = 0 from rfl,
      map_zero, zero_apply]
    rcases Submodule.mem_sup.mp (by rwa [mkOrthogonalSASI_mu_eq] at hE) with ⟨_, hE1, _, hE3, rfl⟩
    rw [Submodule.mem_span_singleton] at hE1 hE3
    rcases hE1 with ⟨a, rfl⟩; rcases hE3 with ⟨b, rfl⟩
    have hJW1 : indefR12J.toEndomorphism (curvedFData.ι 0)
        (v12ToTangentV12 (curvedFData.ι 0) cFW1) =
        mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0 ((-(1 / 2 : ℝ)) • toT7 0 (e7 2)) +
          v12ToTangentV12 (curvedFData.ι 0) ((1 / 2 : ℝ) • cFW3) := by
      rw [indefR12J_toEndomorphism, map_smul, show mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0
        (toT7 0 (e7 2)) = v12ToTangentV12 (curvedFData.ι 0) cFF3 from curvedFMap_mfderiv 0 2]
      change v12ToTangentV12 (curvedFData.ι 0) (indefR12J₀ cFW1) =
        v12ToTangentV12 (curvedFData.ι 0) ((-(1 / 2 : ℝ)) • cFF3 + (1 / 2 : ℝ) • cFW3)
      dsimp only [cFW1, cFF3, cFW3]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul, v12_8_add]
      congr 1; ring
    have hJW3 : indefR12J.toEndomorphism (curvedFData.ι 0)
        (v12ToTangentV12 (curvedFData.ι 0) cFW3) =
        mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0 (-toT7 0 (e7 3)) +
          v12ToTangentV12 (curvedFData.ι 0) (-cFW1) := by
      rw [indefR12J_toEndomorphism, map_neg, show mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFData.ι 0
        (toT7 0 (e7 3)) = v12ToTangentV12 (curvedFData.ι 0) cFF4 from curvedFMap_mfderiv 0 3]
      change v12ToTangentV12 (curvedFData.ι 0) (indefR12J₀ cFW3) =
        v12ToTangentV12 (curvedFData.ι 0) (-cFF4 + -cFW1)
      dsimp only [cFW3, cFF4, cFW1]; rw [indefR12J₀_v12_8]
      congr 1; ext i; fin_cases i <;> simp [v12_8_apply]
    have hBW1 : S.tanTransvJ 0 (v12ToTangentV12 (curvedFData.ι 0) cFW1) =
        (-(1 / 2 : ℝ)) • toT7 0 (e7 2) := by
      rw [SASISubmanifold.tanTransvJ_apply]; dsimp only
      rw [hJW1, map_add, L.tanProj_mfderiv,
        L.tanProj_of_mem_screenTransversal 0
          ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedFData 0 _).mpr
            ⟨0, 0, 1 / 2, by simp [curvedFData]⟩), add_zero]
    have hBW3 : S.tanTransvJ 0 (v12ToTangentV12 (curvedFData.ι 0) cFW3) = -toT7 0 (e7 3) := by
      rw [SASISubmanifold.tanTransvJ_apply]; dsimp only
      rw [hJW3, map_add, L.tanProj_mfderiv,
        L.tanProj_of_mem_screenTransversal 0
          ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedFData 0 _).mpr
            ⟨-1, 0, 0, by simp [curvedFData]⟩), add_zero]
    have hBE : S.tanTransvJ 0 (a • v12ToTangentV12 (curvedFData.ι 0) (curvedFData.W1 0) +
        b • v12ToTangentV12 (curvedFData.ι 0) (curvedFData.W3 0)) =
        a • (-(1 / 2 : ℝ)) • toT7 0 (e7 2) + b • (-toT7 0 (e7 3)) := by
      change S.tanTransvJ 0 (a • v12ToTangentV12 (curvedFData.ι 0) cFW1 +
        b • v12ToTangentV12 (curvedFData.ι 0) cFW3) = _
      rw [map_add, map_smul, map_smul, hBW1, hBW3]
    rw [hBE, PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply, map_neg, map_add,
      map_smul, map_smul, map_smul, map_neg]
    change indefR12Bilin
        (-tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFMap 0 (toT7 0 (e7 6))))
        (a • (-(1 / 2 : ℝ)) •
            tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFMap 0 (toT7 0 (e7 2))) +
          b • -tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedFMap 0 (toT7 0 (e7 3)))) = 0
    rw [curvedFMap_mfderiv 0 6, curvedFMap_mfderiv 0 2, curvedFMap_mfderiv 0 3]
    change indefR12Bilin (-cFF7 0) (a • (-(1 / 2 : ℝ)) • cFF3 + b • -cFF4) = 0
    simp only [map_add, map_smul, map_neg, neg_apply, cFF7, cFF3, cFF4, indefR12Bilin_v12_8]
    ring
  · rw [hG2.2.2]; intro h0
    have h8c := congrFun (congrArg WithLp.ofLp (congrArg tangentV12ToV12 h0)) 8
    change (-cFW2 0) 8 = (0 : V12) 8 at h8c
    simp [cFW2, v12_8_apply] at h8c
  · intro h0
    have hL0 : GW.hL X V 0 = 0 := by
      have hl : GW.hL X V 0 ∈ L.lightlikeTransversal 0 ⊓ L.screenTransversal 0 := by
        refine ⟨GW.hL_mem_ltr X V 0, ?_⟩
        change GW.hL X V 0 + GW.hS X V 0 = 0 at h0
        rw [eq_neg_of_add_eq_zero_left h0]
        exact Submodule.neg_mem _ (GW.hS_mem_screenTransversal X V 0)
      rw [(L.disjoint_ltr_screenTransversal 0).eq_bot, Submodule.mem_bot] at hl; exact hl
    have hS0 : (GW.hS X V 0 : TangentSpace 𝓘(ℝ, V12) (curvedFData.ι 0)) = 0 := by
      change GW.hL X V 0 + GW.hS X V 0 = 0 at h0
      rw [hL0, zero_add] at h0; exact h0
    rw [hG2.2.2] at hS0
    have h8c := congrFun (congrArg WithLp.ofLp (congrArg tangentV12ToV12 hS0)) 8
    change (-cFW2 0) 8 = (0 : V12) 8 at h8c
    simp [cFW2, v12_8_apply] at h8c

/-! ### 5. Counterexample 5: Omitted `h^s(X, T Z)` in Theorem `\label{G}` (`main.tex:1021-1039`) -/

private noncomputable def curvedGMap (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, y 2, 0, -y 2 * Real.cos (y 3) + y 4 * Real.sin (y 3),
      Real.exp (y 5) * Real.sin (y 3), y 2 * Real.sin (y 3) + y 4 * Real.cos (y 3),
      Real.exp (y 5) * Real.cos (y 3), y 6, 0, y 0, y 1]

private noncomputable def cGDen (y : V7) : ℝ := y 4 ^ 2 / 2 + Real.exp (y 5) ^ 2
private theorem cGDen_pos (y : V7) : 0 < cGDen y := by
  dsimp only [cGDen]; linarith [sq_nonneg (y 4), sq_pos_of_pos (Real.exp_pos (y 5))]

private noncomputable def cGF3 (y : V7) : V12 :=
  v12_8 1 0 (-Real.cos (y 3)) 0 (Real.sin (y 3)) 0 0 0
private noncomputable def cGF4 (y : V7) : V12 :=
  v12_8 (y 4 / 2) 0 (y 4 / 2 * Real.cos (y 3)) (Real.exp (y 5) * Real.cos (y 3))
    (-y 4 / 2 * Real.sin (y 3)) (-Real.exp (y 5) * Real.sin (y 3)) 0 0
private noncomputable def cGF5 (y : V7) : V12 := v12_8 0 0 (Real.sin (y 3)) 0 (Real.cos (y 3)) 0 0 0
private noncomputable def cGF6 (y : V7) : V12 :=
  v12_8 0 0 0 (Real.exp (y 5) * Real.sin (y 3)) 0 (Real.exp (y 5) * Real.cos (y 3)) 0 0
private noncomputable def cGF7 : V12 := v12_8 0 0 0 0 0 0 1 0
private noncomputable def cGW1 (y : V7) : V12 :=
  v12_8 (Real.exp (y 5) * (y 4 / 2)) (cGDen y) (Real.exp (y 5) * (y 4 / 2) * Real.cos (y 3))
    (-(y 4 ^ 2 / 2) * Real.cos (y 3)) (-Real.exp (y 5) * (y 4 / 2) * Real.sin (y 3))
    ((y 4 ^ 2 / 2) * Real.sin (y 3)) 0 0
private noncomputable def cGW2 : V12 := v12_8 0 0 0 0 0 0 0 1
private noncomputable def cGW3 (y : V7) : V12 :=
  v12_8 (-Real.exp (y 5)) (y 4) (-Real.exp (y 5) * Real.cos (y 3)) (y 4 * Real.cos (y 3))
    (Real.exp (y 5) * Real.sin (y 3)) (-y 4 * Real.sin (y 3)) 0 0

private theorem curvedGMap_contMDiff : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ curvedGMap :=
  contMDiff_v12_8 (contDiff_coord7 2) contDiff_const
    (((contDiff_coord7 2).neg.mul (contDiff_coord7 3).cos).add
      ((contDiff_coord7 4).mul (contDiff_coord7 3).sin))
    ((contDiff_coord7 5).exp.mul (contDiff_coord7 3).sin)
    (((contDiff_coord7 2).mul (contDiff_coord7 3).sin).add
      ((contDiff_coord7 4).mul (contDiff_coord7 3).cos))
    ((contDiff_coord7 5).exp.mul (contDiff_coord7 3).cos)
    (contDiff_coord7 6) contDiff_const

private theorem curvedGMap_mfderiv (y : V7) :
    let d3 : V12 := v12_8 0 0 (y 2 * Real.sin (y 3) + y 4 * Real.cos (y 3))
      (Real.exp (y 5) * Real.cos (y 3)) (y 2 * Real.cos (y 3) - y 4 * Real.sin (y 3))
      (-Real.exp (y 5) * Real.sin (y 3)) 0 0
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGMap y (toT7 y (e7 k))) =
      ![ex1F1 0, ex1F2 0, cGF3 y, d3, cGF5 y, cGF6 y, cGF7] k := by
  intro d3
  refine mfderiv_v12_8_map_cols y (cGF3 y) d3 (cGF5 y) (cGF6 y) cGF7
    (hasFDerivAt_coord7 2 y) (hasFDerivAt_const (0 : ℝ) y)
    (((hasFDerivAt_coord7 2 y).neg.mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 y))).add
      ((hasFDerivAt_coord7 4 y).mul (HasFDerivAt.sin (hasFDerivAt_coord7 3 y))))
    ((HasFDerivAt.exp (hasFDerivAt_coord7 5 y)).mul (HasFDerivAt.sin (hasFDerivAt_coord7 3 y)))
    (((hasFDerivAt_coord7 2 y).mul (HasFDerivAt.sin (hasFDerivAt_coord7 3 y))).add
      ((hasFDerivAt_coord7 4 y).mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 y))))
    ((HasFDerivAt.exp (hasFDerivAt_coord7 5 y)).mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 y)))
    (hasFDerivAt_coord7 6 y) (hasFDerivAt_const (0 : ℝ) y)
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _) (v12_8_coords _ _ _ _ _ _ _ _)
    (v12_8_coords _ _ _ _ _ _ _ _)
    (fun k hk ↦ by fin_cases k <;> (try exact absurd hk (by decide)) <;> simp [proj7_apply,
      e7_apply])
    (fun k hk ↦ by
      fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [d3, cGF3, cGF5, cGF6, cGF7, v12_8_apply, proj7_apply, e7_apply] <;> ring))

private theorem cG_ortho (x : V7) :
    ∀ i j : Fin 8, i ≠ j →
      let b : Fin 8 → V12 := ![cGF3 x, cGF4 x, cGF5 x, cGF6 x, cGF7, cGW1 x, cGW2, cGW3 x]
      indefR12Bilin (b i) (b j) = 0 := by
  have h1 : Real.cos (x.ofLp 3) ^ 2 + Real.sin (x.ofLp 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_
  rw [vec8_eq]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (dsimp only; simp only [cGF3, cGF4, cGF5, cGF6, cGF7, cGW1, cGW2, cGW3, cGDen]
     rw [indefR12Bilin_v12_8]; try ring1)
  · linear_combination -(x.ofLp 4 / 2) * h1
  · linear_combination -(Real.exp (x.ofLp 5) * x.ofLp 4 / 2) * h1
  · linear_combination Real.exp (x.ofLp 5) * h1
  · linear_combination -(x.ofLp 4 ^ 2 * Real.exp (x.ofLp 5) / 4) * h1
  · linear_combination (x.ofLp 4 * Real.exp (x.ofLp 5) / 2) * h1
  · linear_combination -((Real.exp (x.ofLp 5) ^ 2 * x.ofLp 4 + x.ofLp 4 ^ 3) / 2) * h1

private noncomputable def curvedGData : OrthogonalSASIData V7 where
  ι := curvedGMap
  hι := curvedGMap_contMDiff
  f3 _ := e7 2
  f4 y := e7 3 - y 2 • e7 4 + (y 4 / 2) • e7 2
  f5 _ := e7 4; f6 _ := e7 5; f7 _ := e7 6
  F3 := cGF3; F4 := cGF4; F5 := cGF5; F6 := cGF6; F7 _ := cGF7
  W1 := cGW1; W2 _ := cGW2; W3 := cGW3
  α3 y := -Real.exp (y 5) / cGDen y; β3 y := (cGDen y)⁻¹
  α4 y := Real.exp (y 5) / 2; β4 _ := 1 / 2; c5 y := Real.exp (-y 5)
  hF1 x := curvedGMap_mfderiv x 0; hF2 x := curvedGMap_mfderiv x 1
  hF3 x := curvedGMap_mfderiv x 2
  hF4 x := by
    rw [toT7_add, show toT7 x (e7 3 - x 2 • e7 4) = toT7 x (e7 3) - x 2 • toT7 x (e7 4) from rfl,
      toT7_smul, map_add, map_sub, map_smul, map_smul]
    change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGMap x (toT7 x (e7 3))) -
        x 2 • tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGMap x (toT7 x (e7 4))) +
        (x 4 / 2) • tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGMap x (toT7 x (e7 2))) = _
    rw [curvedGMap_mfderiv x 3, curvedGMap_mfderiv x 4, curvedGMap_mfderiv x 2]
    ext i; fin_cases i <;> simp [cGF3, cGF4, cGF5, v12_8_apply] <;> ring
  hF5 x := curvedGMap_mfderiv x 4; hF6 x := curvedGMap_mfderiv x 5; hF7 x := curvedGMap_mfderiv x 6
  hf_coords x := by simp [e7_apply]
  h8_coords x i := by fin_cases i <;> exact v12_8_coords _ _ _ _ _ _ _ _
  h8_ortho := cG_ortho
  h8_pos x i := by
    have h1 : Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hexp : 0 < Real.exp (x 5) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    fin_cases i
    · change 0 < indefR12Bilin (cGF3 x) (cGF3 x)
      dsimp only [cGF3]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin (cGF4 x) (cGF4 x)
      suffices h : indefR12Bilin (cGF4 x) (cGF4 x) = cGDen x by rw [h]; exact cGDen_pos x
      dsimp only [cGF4, cGDen]; rw [indefR12Bilin_v12_8]
      linear_combination (x 4 ^ 2 / 4 + Real.exp (x 5) ^ 2) * h1
    · change 0 < indefR12Bilin (cGF5 x) (cGF5 x)
      dsimp only [cGF5]; rw [indefR12Bilin_v12_8]; linarith
    · change 0 < indefR12Bilin (cGF6 x) (cGF6 x)
      suffices h : indefR12Bilin (cGF6 x) (cGF6 x) = Real.exp (x 5) ^ 2 by rw [h]; exact hexp
      dsimp only [cGF6]; rw [indefR12Bilin_v12_8]; linear_combination Real.exp (x 5) ^ 2 * h1
    · change 0 < indefR12Bilin cGF7 cGF7; dsimp only [cGF7]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin (cGW1 x) (cGW1 x)
      suffices h : indefR12Bilin (cGW1 x) (cGW1 x) =
          cGDen x * (x 4 ^ 2 + Real.exp (x 5) ^ 2) by
        rw [h]; exact mul_pos (cGDen_pos x) (by linarith [sq_nonneg (x 4)])
      dsimp only [cGW1, cGDen]; rw [indefR12Bilin_v12_8]
      linear_combination (x 4 ^ 4 / 4 + Real.exp (x 5) ^ 2 * x 4 ^ 2 / 4) * h1
    · change 0 < indefR12Bilin cGW2 cGW2; dsimp only [cGW2]; rw [indefR12Bilin_v12_8]; norm_num
    · change 0 < indefR12Bilin (cGW3 x) (cGW3 x)
      suffices h : indefR12Bilin (cGW3 x) (cGW3 x) = 2 * (x 4 ^ 2 + Real.exp (x 5) ^ 2) by
        rw [h]; linarith [sq_nonneg (x 4)]
      dsimp only [cGW3]; rw [indefR12Bilin_v12_8]
      linear_combination (x 4 ^ 2 + Real.exp (x 5) ^ 2) * h1
  hα3_ne y := div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) (cGDen_pos y).ne'
  hβ3_ne y := inv_ne_zero (cGDen_pos y).ne'
  hα4_ne y := div_ne_zero (Real.exp_ne_zero _) two_ne_zero
  hβ4_ne _ := by norm_num
  hc5_ne _ := Real.exp_ne_zero _
  hJ_F5 y := by dsimp only [cGF5, cGF6]; rw [indefR12J₀_v12_8, v12_8_smul]; simp [← mul_assoc,
    ← Real.exp_add]
  hJ_F7 _ := by dsimp only [cGF7, cGW2]; rw [indefR12J₀_v12_8]; ring_nf
  hJ_F3 y := by
    have hd : cGDen y ≠ 0 := (cGDen_pos y).ne'
    dsimp only [cGF3, cGF4, cGW1]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul, v12_8_add]
    congr 1 <;> field_simp [hd] <;> dsimp only [cGDen] <;> ring
  hJ_F4 y := by
    dsimp only [cGF4, cGF3, cGW3]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul, v12_8_add]
    congr 1 <;> ring

/-- **Formalization Note 6 (`main.tex:1021-1039`, Theorem 11(ii) `\label{G}`)**:
there exists a smooth curved proper `SASISubmanifold` of `(ℝ¹²₂, \bar{ρ}, \bar{J})` such that for
`X = F₅ ∈ Γ(D) ⊆ Γ(D')`, `Z = F₃ ∈ Γ(D'')`, and `E = W₁(0) ∈ μ(0)` at `0`:
1. `h(X, Z) = 0` and `h^s(X, T Z) = (1/2) W₃(0) ≠ 0`;
2. the repaired Theorem 11(ii) equation
   `g_N(A_{w Z} X - ∇_X(T Z), B E) = g(h^s(X, T Z) + ∇^s_X(w Z), C_s E)` holds (`0 = 0`);
3. the printed equation omitting `h^s(X, T Z)`,
   `g_N(A_{w Z} X - ∇_X(T Z), B E) = g(∇^s_X(w Z), C_s E)`, fails (`0 ≠ -1/2`). -/
theorem erratum_theoremG_missing_h :
    ∃ (ι : V7 → V12)
      (L : PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric ι)
      (S : SASISubmanifold L indefR12IsKaehler)
      (Damb : PseudoRiemannian.AmbientDerivAlong (I' := 𝓘(ℝ, V7)) indefR12Metric indefR12Cov ι)
      (GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb),
      S.IsProper ∧
      (let X : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 4)
       let Z : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
       (∀ y, X y ∈ S.D y) ∧ (∀ y, X y ∈ S.Dprime y) ∧ (∀ y, Z y ∈ S.Dplus y) ∧
       GW.secondFF X Z (0 : V7) = 0 ∧
       (GW.hS X (fun y ↦ S.tanJ y (Z y)) (0 : V7) : TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) ≠ 0 ∧
       ∃ E ∈ S.mu (0 : V7),
         (PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric ι (0 : V7)
             (GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X (0 : V7) -
               GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) (0 : V7))
             (S.tanTransvJ (0 : V7) E) =
           indefR12Metric (ι (0 : V7))
             ((GW.hS X (fun y ↦ S.tanJ y (Z y)) (0 : V7) :
                 TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))) +
               (GW.connScreen (fun y ↦ S.transvJ y (Z y)) X (0 : V7) :
                 TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))))
             (L.screenTransvProj (0 : V7) (indefR12J.toEndomorphism (ι (0 : V7)) E) :
               TangentSpace 𝓘(ℝ, V12) (ι (0 : V7)))) ∧
         (PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric ι (0 : V7)
             (GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X (0 : V7) -
               GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) (0 : V7))
             (S.tanTransvJ (0 : V7) E) ≠
           indefR12Metric (ι (0 : V7))
             (GW.connScreen (fun y ↦ S.transvJ y (Z y)) X (0 : V7) :
               TangentSpace 𝓘(ℝ, V12) (ι (0 : V7)))
             (L.screenTransvProj (0 : V7) (indefR12J.toEndomorphism (ι (0 : V7)) E) :
               TangentSpace 𝓘(ℝ, V12) (ι (0 : V7))))) := by
  refine ⟨curvedGData.ι, mkOrthogonalLightlike curvedGData, mkOrthogonalSASI curvedGData,
    flatAmbientDeriv curvedGData.ι curvedGData.hι, {},
    mkOrthogonalSASI_isProper curvedGData, ?_⟩
  dsimp only
  let L := mkOrthogonalLightlike curvedGData
  let S := mkOrthogonalSASI curvedGData
  let Damb := flatAmbientDeriv curvedGData.ι curvedGData.hι
  let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov L Damb := {}
  let X : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 4)
  let Z : Π y : V7, TangentSpace 𝓘(ℝ, V7) y := fun y ↦ toT7 y (e7 2)
  have h0c : HasFDerivAt (fun _ : V7 ↦ (0 : ℝ)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
    hasFDerivAt_const (0 : ℝ) (0 : V7)
  have hZ_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGData.ι y
        (Z y)) X 0) =
      curvedGData.pushL 0 (toT7 0 (0 : V7)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (0 : V12) := by
    have hmf : (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGData.ι y (Z y)) =
        fun y ↦ v12ToTangentV12 (curvedGData.ι y) (cGF3 y) := funext fun y ↦ curvedGMap_mfderiv y 2
    rw [hmf]
    have h4 : HasFDerivAt (fun y : V7 ↦ -Real.cos (y 3)) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (HasFDerivAt.cos (hasFDerivAt_coord7 3 (0 : V7))).neg.congr_fderiv (by ext v; simp)
    have h6 : HasFDerivAt (fun y : V7 ↦ Real.sin (y 3)) (proj7 3) (0 : V7) :=
      (HasFDerivAt.sin (hasFDerivAt_coord7 3 (0 : V7))).congr_fderiv (by ext v; simp [proj7_apply])
    dsimp only [cGF3]
    rw [flatAmbientDeriv_v12_8 curvedGData.hι (hasFDerivAt_const (1 : ℝ) (0 : V7))
      h0c h4 h0c h6 h0c h0c h0c X, show toT7 (0 : V7) (0 : V7) = 0 from rfl, map_zero]
    ext i; fin_cases i <;> simp [v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, X]
  have hGZ := mkGW_gauss_decomp curvedGData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedGData 0 _).mpr ⟨0, 0, 0, by simp⟩)
    hZ_deriv
  have hsec0 : GW.secondFF X Z 0 = 0 := by
    change (GW.hL X Z 0 : TangentSpace 𝓘(ℝ, V12) (curvedGData.ι 0)) +
      (GW.hS X Z 0 : TangentSpace 𝓘(ℝ, V12) (curvedGData.ι 0)) = 0
    rw [hGZ.2.1, hGZ.2.2]; simp only [zero_smul, add_zero, zero_add]; rfl
  have hy4h : HasFDerivAt (fun y : V7 ↦ y 4 / 2) ((1 / 2 : ℝ) • proj7 4) (0 : V7) := by
    have h := (hasFDerivAt_const (1 / 2 : ℝ) (0 : V7)).mul (hasFDerivAt_coord7 4 0)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change y 4 / 2 = (1 / 2 : ℝ) * y 4; ring)).congr_fderiv (by ext v; simp)
  have hy4sq : HasFDerivAt (fun y : V7 ↦ y 4 ^ 2 / 2) (0 : V7 →L[ℝ] ℝ) (0 : V7) := by
    have h := (hasFDerivAt_const (1 / 2 : ℝ) (0 : V7)).mul
      (hasFDerivAt_sq (hasFDerivAt_coord7 4 0))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change y 4 ^ 2 / 2 = (1 / 2 : ℝ) * y 4 ^ 2; ring)).congr_fderiv (by ext v; simp)
  have hd0 : cGDen (0 : V7) = 1 := by simp [cGDen]
  have hden_diff : HasFDerivAt cGDen ((2 : ℝ) • proj7 5) (0 : V7) := by
    have h5 : HasFDerivAt (fun y : V7 ↦ Real.exp (y 5) ^ 2) ((2 : ℝ) • proj7 5) (0 : V7) :=
      (hasFDerivAt_sq (HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7)))).congr_fderiv
        (by ext v; simp [proj7_apply])
    exact (hy4sq.add h5).congr_fderiv (by ext v; simp)
  have hβ3_diff : HasFDerivAt curvedGData.β3 (-(2 : ℝ) • proj7 5) (0 : V7) := by
    refine ((hasFDerivAt_inv (by rw [hd0]; norm_num)).comp (0 : V7) hden_diff).congr_fderiv ?_
    rw [hd0]; ext v; simp [proj7_apply]
  have hβ3_0 : curvedGData.β3 (0 : V7) = 1 := by simp [curvedGData, hd0]
  have hα3_diff : HasFDerivAt curvedGData.α3 (proj7 5) (0 : V7) := by
    have h1 : HasFDerivAt (fun y : V7 ↦ -Real.exp (y 5) * curvedGData.β3 y) (proj7 5) (0 : V7) :=
      ((HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7))).neg.mul hβ3_diff).congr_fderiv
        (by ext v; simp [hβ3_0, proj7_apply]; ring)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [curvedGData, div_eq_mul_inv])
  have hα3_0 : curvedGData.α3 (0 : V7) = -1 := by simp [curvedGData, hd0]
  have hTZ : (fun y ↦ S.tanJ y (Z y)) = fun y ↦ curvedGData.α3 y • toT7 y (curvedGData.f4 y) :=
    funext (mkOrthogonalSASI_tanJ_f3 curvedGData)
  have hTZ_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGData.ι y
        (S.tanJ y (Z y))) X 0) =
      curvedGData.pushL 0 (toT7 0 (0 : V7)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ((1 / 2 : ℝ) • cGW3 0) := by
    have hmf : (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGData.ι y (S.tanJ y (Z y))) =
        fun y ↦ v12ToTangentV12 (curvedGData.ι y) (v12_8
          (curvedGData.α3 y * (y 4 / 2)) 0 (curvedGData.α3 y * (y 4 / 2 * Real.cos (y 3)))
          (curvedGData.α3 y * (Real.exp (y 5) * Real.cos (y 3)))
          (curvedGData.α3 y * (-(y 4 / 2) * Real.sin (y 3)))
          (curvedGData.α3 y * (-Real.exp (y 5) * Real.sin (y 3))) 0 0) := by
      ext y; rw [congrFun hTZ y, map_smul, show curvedGData.ι = curvedGMap from rfl]
      have h4 : mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGMap y (toT7 y (curvedGData.f4 y)) =
          v12ToTangentV12 (curvedGMap y) (cGF4 y) := curvedGData.hF4 y
      rw [h4]; change v12ToTangentV12 (curvedGMap y) (curvedGData.α3 y • cGF4 y) = _
      simp only [cGF4, v12_8_smul, mul_zero, neg_div]
    rw [hmf]
    have h2 : HasFDerivAt (fun y : V7 ↦ curvedGData.α3 y * (y 4 / 2))
        (-(1 / 2 : ℝ) • proj7 4) (0 : V7) :=
      (hα3_diff.mul hy4h).congr_fderiv (by ext v; simp [hα3_0, proj7_apply])
    have h4 : HasFDerivAt (fun y : V7 ↦ curvedGData.α3 y * (y 4 / 2 * Real.cos (y 3)))
        (-(1 / 2 : ℝ) • proj7 4) (0 : V7) :=
      (hα3_diff.mul (hy4h.mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp [hα3_0, proj7_apply])
    have h5 : HasFDerivAt (fun y : V7 ↦ curvedGData.α3 y * (Real.exp (y 5) * Real.cos (y 3)))
        (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (hα3_diff.mul ((HasFDerivAt.exp (hasFDerivAt_coord7 5 0)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp [hα3_0])
    have h6 : HasFDerivAt (fun y : V7 ↦ curvedGData.α3 y * (-(y 4 / 2) * Real.sin (y 3)))
        (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (hα3_diff.mul (hy4h.neg.mul (HasFDerivAt.sin (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp)
    have h7 : HasFDerivAt (fun y : V7 ↦ curvedGData.α3 y * (-Real.exp (y 5) * Real.sin (y 3)))
        (proj7 3) (0 : V7) :=
      (hα3_diff.mul ((HasFDerivAt.exp (hasFDerivAt_coord7 5 0)).neg.mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp [hα3_0])
    rw [flatAmbientDeriv_v12_8 curvedGData.hι h2 h0c h4 h5 h6 h7 h0c h0c X,
      show toT7 (0 : V7) (0 : V7) = 0 from rfl, map_zero]
    ext i; fin_cases i <;>
      simp [cGW3, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, X]
  have hGTZ := mkGW_gauss_decomp curvedGData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedGData 0 _).mpr
      ⟨0, 0, 1 / 2, by simp [curvedGData]⟩) hTZ_deriv
  have hwZ : (fun y ↦ S.transvJ y (Z y)) =
      fun y ↦ v12ToTangentV12 (curvedGData.ι y) (curvedGData.β3 y • cGW1 y) :=
    funext (mkOrthogonalSASI_transvJ_f3 curvedGData)
  have hwZ_deriv : tangentV12ToV12 (Damb.deriv (fun y ↦ S.transvJ y (Z y)) X 0) =
      curvedGData.pushL 0 (toT7 0 (0 : V7)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        (-(1 / 2 : ℝ) • cGW3 0) := by
    have hwZ' : (fun y ↦ S.transvJ y (Z y)) = fun y ↦ v12ToTangentV12 (curvedGData.ι y) (v12_8
        (curvedGData.β3 y * (Real.exp (y 5) * (y 4 / 2))) (1 : ℝ)
        (curvedGData.β3 y * (Real.exp (y 5) * (y 4 / 2) * Real.cos (y 3)))
        (curvedGData.β3 y * (-(y 4 ^ 2 / 2) * Real.cos (y 3)))
        (curvedGData.β3 y * (-Real.exp (y 5) * (y 4 / 2) * Real.sin (y 3)))
        (curvedGData.β3 y * ((y 4 ^ 2 / 2) * Real.sin (y 3))) 0 0) := by
      ext y; rw [congrFun hwZ y]; simp only [cGW1, v12_8_smul, mul_zero]
      congr 2; exact inv_mul_cancel₀ (cGDen_pos y).ne'
    rw [hwZ']
    have hexp4 : HasFDerivAt (fun y : V7 ↦ Real.exp (y 5) * (y 4 / 2))
        ((1 / 2 : ℝ) • proj7 4) (0 : V7) :=
      ((HasFDerivAt.exp (hasFDerivAt_coord7 5 (0 : V7))).mul hy4h).congr_fderiv
        (by ext v; simp [proj7_apply])
    have h2 : HasFDerivAt (fun y : V7 ↦ curvedGData.β3 y * (Real.exp (y 5) * (y 4 / 2)))
        ((1 / 2 : ℝ) • proj7 4) (0 : V7) :=
      (hβ3_diff.mul hexp4).congr_fderiv (by ext v; simp [hβ3_0, proj7_apply])
    have h4 : HasFDerivAt (fun y : V7 ↦ curvedGData.β3 y *
          (Real.exp (y 5) * (y 4 / 2) * Real.cos (y 3))) ((1 / 2 : ℝ) • proj7 4) (0 : V7) :=
      (hβ3_diff.mul (hexp4.mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp [hβ3_0, proj7_apply])
    have h5 : HasFDerivAt (fun y : V7 ↦ curvedGData.β3 y * (-(y 4 ^ 2 / 2) * Real.cos (y 3)))
        (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (hβ3_diff.mul (hy4sq.neg.mul (HasFDerivAt.cos (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp)
    have h6 : HasFDerivAt (fun y : V7 ↦ curvedGData.β3 y *
          (-Real.exp (y 5) * (y 4 / 2) * Real.sin (y 3))) (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (hβ3_diff.mul (((HasFDerivAt.exp (hasFDerivAt_coord7 5 0)).neg.mul hy4h).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 3 0)))).congr_fderiv (by ext v; simp)
    have h7 : HasFDerivAt (fun y : V7 ↦ curvedGData.β3 y * ((y 4 ^ 2 / 2) * Real.sin (y 3)))
        (0 : V7 →L[ℝ] ℝ) (0 : V7) :=
      (hβ3_diff.mul (hy4sq.mul (HasFDerivAt.sin (hasFDerivAt_coord7 3 0)))).congr_fderiv
        (by ext v; simp)
    rw [flatAmbientDeriv_v12_8 curvedGData.hι h2 (hasFDerivAt_const (1 : ℝ) 0) h4 h5 h6 h7 h0c
      h0c X, show toT7 (0 : V7) (0 : V7) = 0 from rfl, map_zero]
    ext i; fin_cases i <;>
      simp [cGW3, v12_8_apply, proj7_apply, ofT7_toT7, e7_apply, X]
  have hGwZ := mkGW_decomp curvedGData 0 _ 0 0
    ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedGData 0 _).mpr
      ⟨0, 0, -(1 / 2), by simp [curvedGData]⟩) hwZ_deriv
  refine ⟨fun y ↦ by rw [mkOrthogonalSASI_D_eq]; exact Submodule.subset_span (Or.inl rfl),
    fun y ↦ Submodule.mem_sup_left
      (by rw [mkOrthogonalSASI_D_eq]; exact Submodule.subset_span (Or.inl rfl)),
    fun y ↦ by
      rw [mkOrthogonalSASI_Dplus_eq]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl),
    hsec0, ?_, v12ToTangentV12 (curvedGData.ι 0) (cGW1 0), ?_, ?_, ?_⟩
  · rw [hGTZ.2.2]; intro h0
    have h2c := congrFun (congrArg WithLp.ofLp (congrArg tangentV12ToV12 h0)) 2
    change ((1 / 2 : ℝ) • cGW3 0) 2 = (0 : V12) 2 at h2c
    simp [cGW3, v12_8_apply] at h2c
  · rw [mkOrthogonalSASI_mu_eq]; exact Submodule.mem_sup_left (Submodule.subset_span rfl)
  · rw [hGwZ.1, hGTZ.1, show toT7 (0 : V7) (0 : V7) = 0 from rfl, neg_zero, sub_zero,
      map_zero, LinearMap.zero_apply, hGTZ.2.2, hGwZ.2]
    change 0 = indefR12Metric (curvedGData.ι 0)
      (v12ToTangentV12 (curvedGData.ι 0) ((1 / 2 : ℝ) • cGW3 0 + -(1 / 2 : ℝ) • cGW3 0)) _
    rw [neg_smul, add_neg_cancel, show v12ToTangentV12 (curvedGData.ι 0) 0 = 0 from rfl,
      map_zero, zero_apply]
  · have hJW1 : indefR12J.toEndomorphism (curvedGData.ι 0)
        (v12ToTangentV12 (curvedGData.ι 0) (cGW1 0)) =
        mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGData.ι 0 ((-(1 / 2 : ℝ)) • toT7 0 (e7 2)) +
          v12ToTangentV12 (curvedGData.ι 0) ((1 / 2 : ℝ) • cGW3 0) := by
      rw [indefR12J_toEndomorphism, map_smul, show mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) curvedGData.ι 0
        (toT7 0 (e7 2)) = v12ToTangentV12 (curvedGData.ι 0) (cGF3 0) from curvedGMap_mfderiv 0 2]
      change v12ToTangentV12 (curvedGData.ι 0) (indefR12J₀ (cGW1 0)) =
        v12ToTangentV12 (curvedGData.ι 0) ((-(1 / 2 : ℝ)) • cGF3 0 + (1 / 2 : ℝ) • cGW3 0)
      dsimp only [cGW1, cGF3, cGW3]; rw [indefR12J₀_v12_8, v12_8_smul, v12_8_smul, v12_8_add]
      congr 1; simp [hd0]; norm_num
    have hCE : (L.screenTransvProj 0 (indefR12J.toEndomorphism (curvedGData.ι 0)
        (v12ToTangentV12 (curvedGData.ι 0) (cGW1 0))) : TangentSpace 𝓘(ℝ, V12) (curvedGData.ι 0)) =
        v12ToTangentV12 (curvedGData.ι 0) ((1 / 2 : ℝ) • cGW3 0) := by
      rw [hJW1, map_add, Submodule.coe_add, L.screenTransvProj_mfderiv, zero_add]
      exact L.screenTransvProj_of_mem_screenTransversal 0
        ((mem_mkOrthogonalLightlike_screenTransversal_iff curvedGData 0 _).mpr
          ⟨0, 0, 1 / 2, by simp [curvedGData]⟩)
    rw [hGwZ.1, hGTZ.1, show toT7 (0 : V7) (0 : V7) = 0 from rfl, neg_zero, sub_zero,
      map_zero, LinearMap.zero_apply, hGwZ.2, hCE, indefR12Metric_apply]
    change 0 ≠ indefR12Bilin (-(1 / 2 : ℝ) • cGW3 0) ((1 / 2 : ℝ) • cGW3 0)
    simp only [map_smul, smul_apply, cGW3, indefR12Bilin_v12_8]; norm_num

end Papers.arxiv_2210_04509
