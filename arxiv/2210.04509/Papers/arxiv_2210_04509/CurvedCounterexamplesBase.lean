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

public import Papers.arxiv_2210_04509.CurvedFrame

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Shared Coordinate and Frame Helpers for Curved SASI Counterexamples

This module collects the shared coordinate-projection, `v12_8` embedding, `ContMDiff`,
`mfderiv`, and `flatAmbientDeriv` helpers used by the curved SASI-lightlike submanifold
counterexamples in `CurvedCounterexamples.lean` and `CurvedCounterexamplesFG.lean`.

## Main declarations

- `Papers.arxiv_2210_04509.proj7`, `v12_8`, `indefR12Bilin_v12_8`, `indefR12J₀_v12_8`:
  eight-coordinate frame embedding into `ℝ¹²₂` and bilinear/`J₀` evaluation lemmas.
- `Papers.arxiv_2210_04509.contMDiff_v12_8`, `mfderiv_v12_8_map`, `mfderiv_v12_8_map_cols`,
  `flatAmbientDeriv_v12_8`: smoothness, differential, and flat ambient covariant derivative
  helpers for `ℝ⁷ → ℝ¹²₂` immersions.
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-- Coordinate projection from `V7` to `ℝ`. -/
@[expose] noncomputable def proj7 (i : Fin 7) : V7 →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) i

theorem proj7_apply (i : Fin 7) (v : V7) : proj7 i v = v i := rfl

theorem contDiff_coord7 (i : Fin 7) : ContDiff ℝ ∞ (fun y : V7 ↦ y i) :=
  (proj7 i).contDiff

theorem hasFDerivAt_coord7 (i : Fin 7) (y : V7) :
    HasFDerivAt (fun z : V7 ↦ z i) (proj7 i) y :=
  (proj7 i).hasFDerivAt

theorem hasFDerivAt_sq {f : V7 → ℝ} {df : V7 →L[ℝ] ℝ} {y : V7}
    (hf : HasFDerivAt f df y) :
    HasFDerivAt (fun z ↦ f z ^ 2) ((2 * f y) • df) y :=
  ((hf.mul hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ sq (f z))).congr_fderiv
    (by ext v; simp; ring)

theorem hasFDerivAt_half {f : V7 → ℝ} {df : V7 →L[ℝ] ℝ} {y : V7}
    (hf : HasFDerivAt f df y) :
    HasFDerivAt (fun z ↦ f z / 2) ((1 / 2 : ℝ) • df) y :=
  (((hasFDerivAt_const (1 / 2 : ℝ) y).mul hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by change f z / 2 = (1 / 2 : ℝ) * f z; ring)).congr_fderiv
    (by ext v; simp)

/-- Embed eight middle-coordinate scalars (`2..9`) into `V12 = ℝ¹²₂` (`0` in `0, 1, 10, 11`). -/
@[expose] noncomputable def v12_8 (a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm ![0, 0, a2, a3, a4, a5, a6, a7, a8, a9, 0, 0]

theorem v12_8_coords (a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    (v12_8 a2 a3 a4 a5 a6 a7 a8 a9) 0 = 0 ∧ (v12_8 a2 a3 a4 a5 a6 a7 a8 a9) 1 = 0 ∧
      (v12_8 a2 a3 a4 a5 a6 a7 a8 a9) 10 = 0 ∧ (v12_8 a2 a3 a4 a5 a6 a7 a8 a9) 11 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem indefR12Bilin_v12_8 (a2 a3 a4 a5 a6 a7 a8 a9 b2 b3 b4 b5 b6 b7 b8 b9 : ℝ) :
    indefR12Bilin (v12_8 a2 a3 a4 a5 a6 a7 a8 a9) (v12_8 b2 b3 b4 b5 b6 b7 b8 b9) =
      a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7 + a8 * b8 + a9 * b9 := by
  simp only [indefR12Bilin_apply, v12_8]
  change -0 * 0 - 0 * 0 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5 +
    a6 * b6 + a7 * b7 + a8 * b8 + a9 * b9 + 0 * 0 + 0 * 0 = _
  ring

theorem indefR12J₀_v12_8 (a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    indefR12J₀ (v12_8 a2 a3 a4 a5 a6 a7 a8 a9) =
      v12_8 (-a3) a2 (-a5) a4 (-a7) a6 (-a9) a8 := by
  ext i; fin_cases i <;> simp [indefR12J₀_apply, v12_8]

theorem v12_8_add (a2 a3 a4 a5 a6 a7 a8 a9 b2 b3 b4 b5 b6 b7 b8 b9 : ℝ) :
    v12_8 a2 a3 a4 a5 a6 a7 a8 a9 + v12_8 b2 b3 b4 b5 b6 b7 b8 b9 =
      v12_8 (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8) (a9 + b9) := by
  ext i; fin_cases i <;> simp [v12_8]

theorem v12_8_smul (c a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    c • v12_8 a2 a3 a4 a5 a6 a7 a8 a9 =
      v12_8 (c * a2) (c * a3) (c * a4) (c * a5) (c * a6) (c * a7) (c * a8) (c * a9) := by
  ext i; fin_cases i <;> simp [v12_8]

theorem pairwise_ortho_of_upper {b : Fin 8 → V12}
    (h : ∀ i j : Fin 8, i < j → indefR12Bilin (b i) (b j) = 0) :
    ∀ i j : Fin 8, i ≠ j → indefR12Bilin (b i) (b j) = 0 := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · rw [indefR12Bilin_symm]; exact h j i hgt

theorem vec8_eq (v0 v1 v2 v3 v4 v5 v6 v7 : V12) :
    (![v0, v1, v2, v3, v4, v5, v6, v7] : Fin 8 → V12) = fun k ↦
      match k.1 with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
      | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7 := by
  ext k; fin_cases k <;> rfl

theorem contMDiff_v12_8 {a2 a3 a4 a5 a6 a7 a8 a9 : V7 → ℝ}
    (h2 : ContDiff ℝ ∞ a2) (h3 : ContDiff ℝ ∞ a3) (h4 : ContDiff ℝ ∞ a4)
    (h5 : ContDiff ℝ ∞ a5) (h6 : ContDiff ℝ ∞ a6) (h7 : ContDiff ℝ ∞ a7)
    (h8 : ContDiff ℝ ∞ a8) (h9 : ContDiff ℝ ∞ a9) :
    ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ (fun z : V7 ↦ (WithLp.equiv 2 (Fin 12 → ℝ)).symm
      ![z 0, z 1, a2 z, a3 z, a4 z, a5 z, a6 z, a7 z, a8 z, a9 z, z 0, z 1]) := by
  refine contMDiff_v12_of_coords fun i ↦ ?_
  fin_cases i <;> first
    | exact contDiff_coord7 0 | exact contDiff_coord7 1
    | exact h2 | exact h3 | exact h4 | exact h5
    | exact h6 | exact h7 | exact h8 | exact h9

theorem mfderiv_v12_8_map {a2 a3 a4 a5 a6 a7 a8 a9 : V7 → ℝ} (y : V7) (F : Fin 7 → V12)
    {d2 d3 d4 d5 d6 d7 d8 d9 : V7 →L[ℝ] ℝ}
    (hd2 : HasFDerivAt a2 d2 y) (hd3 : HasFDerivAt a3 d3 y)
    (hd4 : HasFDerivAt a4 d4 y) (hd5 : HasFDerivAt a5 d5 y)
    (hd6 : HasFDerivAt a6 d6 y) (hd7 : HasFDerivAt a7 d7 y)
    (hd8 : HasFDerivAt a8 d8 y) (hd9 : HasFDerivAt a9 d9 y)
    (hF0 : F 0 = ex1F1 0) (hF1 : F 1 = ex1F2 0)
    (hFc : ∀ k : Fin 7, 2 ≤ k.1 → (F k) 0 = 0 ∧ (F k) 1 = 0 ∧ (F k) 10 = 0 ∧ (F k) 11 = 0)
    (hd01 : ∀ k : Fin 7, k.1 < 2 →
      d2 (e7 k) = 0 ∧ d3 (e7 k) = 0 ∧ d4 (e7 k) = 0 ∧ d5 (e7 k) = 0 ∧
      d6 (e7 k) = 0 ∧ d7 (e7 k) = 0 ∧ d8 (e7 k) = 0 ∧ d9 (e7 k) = 0)
    (hdk : ∀ k : Fin 7, 2 ≤ k.1 →
      d2 (e7 k) = (F k) 2 ∧ d3 (e7 k) = (F k) 3 ∧ d4 (e7 k) = (F k) 4 ∧
      d5 (e7 k) = (F k) 5 ∧ d6 (e7 k) = (F k) 6 ∧ d7 (e7 k) = (F k) 7 ∧
      d8 (e7 k) = (F k) 8 ∧ d9 (e7 k) = (F k) 9) :
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12)
      (fun z : V7 ↦ (WithLp.equiv 2 (Fin 12 → ℝ)).symm
        ![z 0, z 1, a2 z, a3 z, a4 z, a5 z, a6 z, a7 z, a8 z, a9 z, z 0, z 1]) y
      (toT7 y (e7 k))) = F k := by
  have hd : ∀ i : Fin 12, HasFDerivAt (fun z : V7 ↦ ((WithLp.equiv 2 (Fin 12 → ℝ)).symm
        ![z 0, z 1, a2 z, a3 z, a4 z, a5 z, a6 z, a7 z, a8 z, a9 z, z 0, z 1]) i)
      (![proj7 0, proj7 1, d2, d3, d4, d5, d6, d7, d8, d9, proj7 0, proj7 1] i) y := by
    intro i; fin_cases i <;> first
      | exact hasFDerivAt_coord7 0 y | exact hasFDerivAt_coord7 1 y
      | exact hd2 | exact hd3 | exact hd4 | exact hd5
      | exact hd6 | exact hd7 | exact hd8 | exact hd9
  intro k; rw [mfderiv_v12_of_coords hd]
  by_cases hk0 : k = 0
  · subst hk0; rcases hd01 0 (by decide) with ⟨c2, c3, c4, c5, c6, c7, c8, c9⟩
    ext i; fin_cases i <;> simp [hF0, ex1F1_apply, proj7_apply, e7_apply, c2, c3, c4, c5, c6, c7,
      c8, c9]
  · by_cases hk1 : k = 1
    · subst hk1; rcases hd01 1 (by decide) with ⟨c2, c3, c4, c5, c6, c7, c8, c9⟩
      ext i; fin_cases i <;> simp [hF1, ex1F2_apply, proj7_apply, e7_apply, c2, c3, c4, c5, c6, c7,
        c8, c9]
    · have hk2 : 2 ≤ k.1 := by omega
      rcases hFc k hk2 with ⟨f0, f1, f10, f11⟩
      rcases hdk k hk2 with ⟨c2, c3, c4, c5, c6, c7, c8, c9⟩
      ext i; fin_cases i <;>
        simp [f0, f1, f10, f11, c2, c3, c4, c5, c6, c7, c8, c9, proj7_apply, e7_apply, hk0, hk1]

theorem mfderiv_v12_8_map_cols {a2 a3 a4 a5 a6 a7 a8 a9 : V7 → ℝ} (y : V7)
    (F2 F3 F4 F5 F6 : V12)
    {d2 d3 d4 d5 d6 d7 d8 d9 : V7 →L[ℝ] ℝ}
    (hd2 : HasFDerivAt a2 d2 y) (hd3 : HasFDerivAt a3 d3 y)
    (hd4 : HasFDerivAt a4 d4 y) (hd5 : HasFDerivAt a5 d5 y)
    (hd6 : HasFDerivAt a6 d6 y) (hd7 : HasFDerivAt a7 d7 y)
    (hd8 : HasFDerivAt a8 d8 y) (hd9 : HasFDerivAt a9 d9 y)
    (h2c : F2 0 = 0 ∧ F2 1 = 0 ∧ F2 10 = 0 ∧ F2 11 = 0)
    (h3c : F3 0 = 0 ∧ F3 1 = 0 ∧ F3 10 = 0 ∧ F3 11 = 0)
    (h4c : F4 0 = 0 ∧ F4 1 = 0 ∧ F4 10 = 0 ∧ F4 11 = 0)
    (h5c : F5 0 = 0 ∧ F5 1 = 0 ∧ F5 10 = 0 ∧ F5 11 = 0)
    (h6c : F6 0 = 0 ∧ F6 1 = 0 ∧ F6 10 = 0 ∧ F6 11 = 0)
    (hd01 : ∀ k : Fin 7, k.1 < 2 →
      d2 (e7 k) = 0 ∧ d3 (e7 k) = 0 ∧ d4 (e7 k) = 0 ∧ d5 (e7 k) = 0 ∧
      d6 (e7 k) = 0 ∧ d7 (e7 k) = 0 ∧ d8 (e7 k) = 0 ∧ d9 (e7 k) = 0)
    (hdk : ∀ k : Fin 7, 2 ≤ k.1 →
      let Fk := ![ex1F1 0, ex1F2 0, F2, F3, F4, F5, F6] k
      d2 (e7 k) = Fk 2 ∧ d3 (e7 k) = Fk 3 ∧ d4 (e7 k) = Fk 4 ∧
      d5 (e7 k) = Fk 5 ∧ d6 (e7 k) = Fk 6 ∧ d7 (e7 k) = Fk 7 ∧
      d8 (e7 k) = Fk 8 ∧ d9 (e7 k) = Fk 9) :
    ∀ k : Fin 7, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12)
      (fun z : V7 ↦ (WithLp.equiv 2 (Fin 12 → ℝ)).symm
        ![z 0, z 1, a2 z, a3 z, a4 z, a5 z, a6 z, a7 z, a8 z, a9 z, z 0, z 1]) y
      (toT7 y (e7 k))) = ![ex1F1 0, ex1F2 0, F2, F3, F4, F5, F6] k :=
  mfderiv_v12_8_map y ![ex1F1 0, ex1F2 0, F2, F3, F4, F5, F6]
    hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 rfl rfl
    (fun k hk ↦ by fin_cases k <;> simp_all)
    hd01 hdk

theorem hasFDerivAt_v12_8 {a2 a3 a4 a5 a6 a7 a8 a9 : V7 → ℝ}
    {da2 da3 da4 da5 da6 da7 da8 da9 : V7 →L[ℝ] ℝ} {y : V7}
    (h2 : HasFDerivAt a2 da2 y) (h3 : HasFDerivAt a3 da3 y)
    (h4 : HasFDerivAt a4 da4 y) (h5 : HasFDerivAt a5 da5 y)
    (h6 : HasFDerivAt a6 da6 y) (h7 : HasFDerivAt a7 da7 y)
    (h8 : HasFDerivAt a8 da8 y) (h9 : HasFDerivAt a9 da9 y) :
    ∀ i : Fin 12, HasFDerivAt (fun z ↦ v12_8 (a2 z) (a3 z) (a4 z) (a5 z) (a6 z) (a7 z)
      (a8 z) (a9 z) i) (![0, 0, da2, da3, da4, da5, da6, da7, da8, da9, 0, 0] i) y := by
  intro i; fin_cases i <;> first
    | exact hasFDerivAt_const (0 : ℝ) y
    | exact h2 | exact h3 | exact h4 | exact h5
    | exact h6 | exact h7 | exact h8 | exact h9

theorem flatAmbientDeriv_v12_8 {ι : V7 → V12} (hι : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ ι)
    {y : V7} {a2 a3 a4 a5 a6 a7 a8 a9 : V7 → ℝ}
    {da2 da3 da4 da5 da6 da7 da8 da9 : V7 →L[ℝ] ℝ}
    (h2 : HasFDerivAt a2 da2 y) (h3 : HasFDerivAt a3 da3 y)
    (h4 : HasFDerivAt a4 da4 y) (h5 : HasFDerivAt a5 da5 y)
    (h6 : HasFDerivAt a6 da6 y) (h7 : HasFDerivAt a7 da7 y)
    (h8 : HasFDerivAt a8 da8 y) (h9 : HasFDerivAt a9 da9 y)
    (X : Π z : V7, TangentSpace 𝓘(ℝ, V7) z) :
    tangentV12ToV12 ((flatAmbientDeriv ι hι).deriv
      (fun z ↦ v12ToTangentV12 (ι z) (v12_8 (a2 z) (a3 z) (a4 z) (a5 z) (a6 z) (a7 z)
        (a8 z) (a9 z))) X y) =
      v12_8 (da2 (ofT7 (X y))) (da3 (ofT7 (X y))) (da4 (ofT7 (X y))) (da5 (ofT7 (X y)))
        (da6 (ofT7 (X y))) (da7 (ofT7 (X y))) (da8 (ofT7 (X y))) (da9 (ofT7 (X y))) := by
  have hU : ∀ i : Fin 12,
      HasFDerivAt (fun z ↦ tangentV12ToV12 (v12ToTangentV12 (ι z) (v12_8 (a2 z) (a3 z)
        (a4 z) (a5 z) (a6 z) (a7 z) (a8 z) (a9 z))) i)
        (![0, 0, da2, da3, da4, da5, da6, da7, da8, da9, 0, 0] i) y :=
    hasFDerivAt_v12_8 h2 h3 h4 h5 h6 h7 h8 h9
  rw [flatAmbientDeriv_of_coords hι hU X]
  ext i; fin_cases i <;> rfl

end Papers.arxiv_2210_04509
