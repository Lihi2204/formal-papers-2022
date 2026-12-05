module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayatola Dramé, Ameth Ndiaye,
   Abdoul Salam Diallo, "2-Ruled Hypersurfaces in a Walker 4-Manifold", arXiv:2212.02121,
   https://arxiv.org/abs/2212.02121, DOI: https://doi.org/10.22190/FUMI221202005D. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02121.FundamentalForms

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Laplace-Beltrami Operators of 2-Ruled Walker Hypersurfaces

This module proves the Laplace-Beltrami operator component theorems (Theorems 3.6, 3.11, and 3.16;
`\label{eq3.23}`, `\label{eq4.9}`, `\label{eq5.9}`) for `2`-ruled hypersurfaces of type-1, type-2,
and type-3 in a strict Walker `4`-manifold `(U, g_f)`.

## Main declarations

- `Papers.«arxiv-2212.02121».inv_sqrt_abs_mul_deriv_div_sqrt_abs`,
  `Papers.«arxiv-2212.02121».inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_neg`,
  `Papers.«arxiv-2212.02121».inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_ne_zero`
- `Papers.«arxiv-2212.02121».ruledLaplaceType1OrthComp`,
  `Papers.«arxiv-2212.02121».walkerLaplaceBeltrami_type1_orth`
- `Papers.«arxiv-2212.02121».ruledLaplaceType2OrthComp`,
  `Papers.«arxiv-2212.02121».walkerLaplaceBeltrami_type2_orth`
- `Papers.«arxiv-2212.02121».ruledLaplaceType3Comp`,
  `Papers.«arxiv-2212.02121».walkerLaplaceBeltrami_type3`

## Source correspondence

- `main.tex` (`arXiv:2212.02121`, Section 3):
  - Theorem 3.6 (`\label{eq3.23}`): `ruledLaplaceType1OrthComp`,
    `walkerLaplaceBeltrami_type1_orth`.
  - Theorem 3.11 (`\label{eq4.9}`): `ruledLaplaceType2OrthComp`,
    `walkerLaplaceBeltrami_type2_orth`.
  - Theorem 3.16 (`\label{eq5.9}`): `ruledLaplaceType3Comp`, `walkerLaplaceBeltrami_type3`.

## Formalization notes

- In `\label{eq3.23}`, `\label{eq4.9}`, and `\label{eq5.9}`, differentiating `N_k / √|W|` yields
  `((N_k)_{u_k} W - (1/2) W_{u_k} N_k) / |W|^{3/2}` (missing the quotient-rule factor `1/2` in the
  preprint), and `coordPartialScalar k N_k u` includes the full product-rule derivative
  `∂_{u_k}(N_k)` (including differentiating the `-b` and `-c` coefficients in `N_2` and `N_3`).
- For orthogonal type-1 directors, `W = det[g_{ij}] ≤ 0` on `U` (`ruledDetType1_nonpos_of_orth`),
  so Theorems 3.6, 3.11, and 3.16 require non-degeneracy `det[g_{ij}] ≠ 0` (using `√|W|` and
  `|W|`) rather than `0 < det[g_{ij}]`.
- `\label{eq5.9}` uses the type-3 inverse metric matrix (`\label{eq5.5}`) and determinant
  `L = 2 b c e - a e²`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2212_02121

section LaplaceBeltrami

/-- Quotient-rule identity for `(√|W(t₀)|)⁻¹ * (d/dt)(N(t) / √|W(t)|)|_{t₀}` when `0 < W(t₀)`. -/
theorem inv_sqrt_abs_mul_deriv_div_sqrt_abs {W N : ℝ → ℝ} {t₀ : ℝ}
    (hW : DifferentiableAt ℝ W t₀) (hN : DifferentiableAt ℝ N t₀) (hpos : 0 < W t₀) :
    (Real.sqrt |W t₀|)⁻¹ * deriv (fun t ↦ N t / Real.sqrt |W t|) t₀ =
      (Real.sqrt |W t₀|)⁻¹ *
        ((deriv N t₀ * W t₀ - (1 / 2 : ℝ) * deriv W t₀ * N t₀) / (|W t₀| * Real.sqrt |W t₀|)) := by
  have habs : (fun t ↦ |W t|) =ᶠ[nhds t₀] W := by
    filter_upwards [(hW.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos))] with t ht
    exact abs_of_pos ht
  have hsq : HasDerivAt (fun t ↦ Real.sqrt |W t|)
      (deriv W t₀ / (2 * Real.sqrt (W t₀))) t₀ := by
    have hd := hW.hasDerivAt.sqrt (ne_of_gt hpos)
    exact hd.congr_of_eventuallyEq (habs.mono fun t ht ↦ by simp [ht])
  have hdiv := hN.hasDerivAt.fun_div hsq
    (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_gt hpos))))
  rw [hdiv.deriv, abs_of_pos hpos]
  have hsq2 : Real.sqrt (W t₀) ^ 2 = W t₀ := Real.sq_sqrt hpos.le
  have hrt : Real.sqrt (W t₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [ne_of_gt hpos, hrt]
  rw [hsq2]; ring

/-- Quotient-rule identity for `(√|W(t₀)|)⁻¹ * (d/dt)(-(N(t) / √|W(t)|))|_{t₀}` when
`W(t₀) < 0`. -/
theorem inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_neg {W N : ℝ → ℝ} {t₀ : ℝ}
    (hW : DifferentiableAt ℝ W t₀) (hN : DifferentiableAt ℝ N t₀) (hneg : W t₀ < 0) :
    (Real.sqrt |W t₀|)⁻¹ * deriv (fun t ↦ (-1 : ℝ) * (N t / Real.sqrt |W t|)) t₀ =
      (Real.sqrt |W t₀|)⁻¹ *
        ((deriv N t₀ * W t₀ - (1 / 2 : ℝ) * deriv W t₀ * N t₀) /
          (|W t₀| * Real.sqrt |W t₀|)) := by
  have habs : (fun t ↦ |W t|) =ᶠ[nhds t₀] fun t ↦ -W t := by
    filter_upwards [(hW.continuousAt.eventually (isOpen_Iio.mem_nhds hneg))] with t ht
    exact abs_of_neg ht
  have hnegW : HasDerivAt (fun t ↦ -W t) (-deriv W t₀) t₀ := hW.hasDerivAt.neg
  have hnpos : 0 < -W t₀ := neg_pos.mpr hneg
  have hsq : HasDerivAt (fun t ↦ Real.sqrt |W t|)
      (-deriv W t₀ / (2 * Real.sqrt (-W t₀))) t₀ := by
    have hd := hnegW.sqrt (ne_of_gt hnpos)
    exact hd.congr_of_eventuallyEq (habs.mono fun t ht ↦ by simp [ht])
  have hdiv := (hN.hasDerivAt.fun_div hsq
    (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hneg.ne)))).const_mul (-1 : ℝ)
  rw [hdiv.deriv, abs_of_neg hneg]
  have hsq2 : Real.sqrt (-W t₀) ^ 2 = -W t₀ := Real.sq_sqrt hnpos.le
  have hrt : Real.sqrt (-W t₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnpos)
  field_simp [hneg.ne, hnpos.ne', hrt]
  rw [hsq2]; ring

/-- Quotient-rule identity for
`(√|W(t₀)|)⁻¹ * (d/dt)(sgn(W(t₀)) * (N(t) / √|W(t)|))|_{t₀}` when `W(t₀) ≠ 0`. -/
theorem inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_ne_zero {W N : ℝ → ℝ} {t₀ : ℝ}
    (hW : DifferentiableAt ℝ W t₀) (hN : DifferentiableAt ℝ N t₀) (hne : W t₀ ≠ 0) :
    (Real.sqrt |W t₀|)⁻¹ *
        deriv (fun t ↦ (if 0 < W t₀ then (1 : ℝ) else -1) * (N t / Real.sqrt |W t|)) t₀ =
      (Real.sqrt |W t₀|)⁻¹ *
        ((deriv N t₀ * W t₀ - (1 / 2 : ℝ) * deriv W t₀ * N t₀) /
          (|W t₀| * Real.sqrt |W t₀|)) := by
  split_ifs with hpos
  · simp only [one_mul]
    exact inv_sqrt_abs_mul_deriv_div_sqrt_abs hW hN hpos
  · exact inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_neg hW hN (lt_of_le_of_ne (not_lt.mp hpos) hne)

private lemma sqrt_abs_mul_inv_eq_inv_sqrt_abs {x : ℝ} (hx : 0 < x) :
    Real.sqrt |x| * x⁻¹ = (Real.sqrt |x|)⁻¹ := by
  rw [abs_of_pos hx]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  calc Real.sqrt x * x⁻¹
      = Real.sqrt x * (Real.sqrt x * Real.sqrt x)⁻¹ := by rw [hsq]
    _ = (Real.sqrt x)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hrt, one_mul]

private lemma sqrt_abs_mul_inv_eq_neg_inv_sqrt_abs {x : ℝ} (hx : x < 0) :
    Real.sqrt |x| * x⁻¹ = (-1 : ℝ) * (Real.sqrt |x|)⁻¹ := by
  have hxpos : 0 < |x| := abs_pos.mpr hx.ne
  have h1 := sqrt_abs_mul_inv_eq_inv_sqrt_abs hxpos
  rw [abs_abs] at h1
  calc Real.sqrt |x| * x⁻¹
      = Real.sqrt |x| * (-|x|)⁻¹ := by rw [abs_of_neg hx, neg_neg]
    _ = (-1 : ℝ) * (Real.sqrt |x| * |x|⁻¹) := by rw [inv_neg]; ring
    _ = (-1 : ℝ) * (Real.sqrt |x|)⁻¹ := by rw [h1]

private lemma eventually_sqrt_abs_mul_inv {W : ℝ → ℝ} {t₀ : ℝ}
    (hW : ContinuousAt W t₀) (hne : W t₀ ≠ 0) :
    ∀ᶠ t in nhds t₀,
      Real.sqrt |W t| * (W t)⁻¹ =
        (if 0 < W t₀ then (1 : ℝ) else -1) * (Real.sqrt |W t|)⁻¹ := by
  split_ifs with hpos
  · filter_upwards [hW.eventually (isOpen_Ioi.mem_nhds hpos)] with t ht
    rw [one_mul]; exact sqrt_abs_mul_inv_eq_inv_sqrt_abs ht
  · have hneg : W t₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    filter_upwards [hW.eventually (isOpen_Iio.mem_nhds hneg)] with t ht
    exact sqrt_abs_mul_inv_eq_neg_inv_sqrt_abs ht

private lemma laplaceBeltrami_of_eventually_det_and_inv (f : ℝ → ℝ → ℝ)
    (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (coord : Fin 4)
    {W N0 N1 N2 : (Fin 3 → ℝ) → ℝ} {u : Fin 3 → ℝ}
    (hWne : W u ≠ 0)
    (hW : ∀ i : Fin 3, DifferentiableAt ℝ (fun t ↦ W (Function.update u i t)) (u i))
    (hN0 : DifferentiableAt ℝ (fun t ↦ N0 (Function.update u 0 t)) (u 0))
    (hN1 : DifferentiableAt ℝ (fun t ↦ N1 (Function.update u 1 t)) (u 1))
    (hN2 : DifferentiableAt ℝ (fun t ↦ N2 (Function.update u 2 t)) (u 2))
    (heqW : ∀ i : Fin 3,
      (fun t ↦ (walkerFirstFundForm f φ (Function.update u i t)).det) =ᶠ[nhds (u i)]
        fun t ↦ W (Function.update u i t))
    (heq0 : (fun t ↦ ∑ j : Fin 3, (walkerFirstFundForm f φ (Function.update u 0 t))⁻¹ 0 j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord)
          (Function.update u 0 t)) =ᶠ[nhds (u 0)]
      fun t ↦ (W (Function.update u 0 t))⁻¹ * N0 (Function.update u 0 t))
    (heq1 : (fun t ↦ ∑ j : Fin 3, (walkerFirstFundForm f φ (Function.update u 1 t))⁻¹ 1 j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord)
          (Function.update u 1 t)) =ᶠ[nhds (u 1)]
      fun t ↦ (W (Function.update u 1 t))⁻¹ * N1 (Function.update u 1 t))
    (heq2 : (fun t ↦ ∑ j : Fin 3, (walkerFirstFundForm f φ (Function.update u 2 t))⁻¹ 2 j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord)
          (Function.update u 2 t)) =ᶠ[nhds (u 2)]
      fun t ↦ (W (Function.update u 2 t))⁻¹ * N2 (Function.update u 2 t)) :
    walkerLaplaceBeltrami f φ (fun w ↦ φ w coord) u =
      (Real.sqrt |W u|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 0 N0 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 0 W u * N0 u) /
            (|W u| * Real.sqrt |W u|) +
          (PseudoEuclidean.coordPartialScalar 1 N1 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 1 W u * N1 u) /
            (|W u| * Real.sqrt |W u|) +
          (PseudoEuclidean.coordPartialScalar 2 N2 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 2 W u * N2 u) /
            (|W u| * Real.sqrt |W u|)) := by
  have hWu : (walkerFirstFundForm f φ u).det = W u := by
    simpa using (heqW 0).self_of_nhds
  rw [walkerLaplaceBeltrami_def, hWu, Fin.sum_univ_three]
  let s : ℝ := if 0 < W u then 1 else -1
  have hs0 : ∀ᶠ t in nhds (u 0),
      Real.sqrt |W (Function.update u 0 t)| * (W (Function.update u 0 t))⁻¹ =
        s * (Real.sqrt |W (Function.update u 0 t)|)⁻¹ := by
    simpa [s] using eventually_sqrt_abs_mul_inv (hW 0).continuousAt (by simpa using hWne)
  have hs1 : ∀ᶠ t in nhds (u 1),
      Real.sqrt |W (Function.update u 1 t)| * (W (Function.update u 1 t))⁻¹ =
        s * (Real.sqrt |W (Function.update u 1 t)|)⁻¹ := by
    simpa [s] using eventually_sqrt_abs_mul_inv (hW 1).continuousAt (by simpa using hWne)
  have hs2 : ∀ᶠ t in nhds (u 2),
      Real.sqrt |W (Function.update u 2 t)| * (W (Function.update u 2 t))⁻¹ =
        s * (Real.sqrt |W (Function.update u 2 t)|)⁻¹ := by
    simpa [s] using eventually_sqrt_abs_mul_inv (hW 2).continuousAt (by simpa using hWne)
  have hd0 : PseudoEuclidean.coordPartialScalar 0
      (fun v ↦ Real.sqrt |(walkerFirstFundForm f φ v).det| *
        ∑ j : Fin 3, (walkerFirstFundForm f φ v)⁻¹ 0 j *
          PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord) v) u =
      deriv (fun t ↦ s * (N0 (Function.update u 0 t) /
        Real.sqrt |W (Function.update u 0 t)|)) (u 0) := by
    rw [PseudoEuclidean.coordPartialScalar_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [heqW 0, heq0, hs0] with t hWt h0t hst
    rw [hWt, h0t, ← mul_assoc, hst, div_eq_mul_inv]
    ring
  have hd1 : PseudoEuclidean.coordPartialScalar 1
      (fun v ↦ Real.sqrt |(walkerFirstFundForm f φ v).det| *
        ∑ j : Fin 3, (walkerFirstFundForm f φ v)⁻¹ 1 j *
          PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord) v) u =
      deriv (fun t ↦ s * (N1 (Function.update u 1 t) /
        Real.sqrt |W (Function.update u 1 t)|)) (u 1) := by
    rw [PseudoEuclidean.coordPartialScalar_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [heqW 1, heq1, hs1] with t hWt h1t hst
    rw [hWt, h1t, ← mul_assoc, hst, div_eq_mul_inv]
    ring
  have hd2 : PseudoEuclidean.coordPartialScalar 2
      (fun v ↦ Real.sqrt |(walkerFirstFundForm f φ v).det| *
        ∑ j : Fin 3, (walkerFirstFundForm f φ v)⁻¹ 2 j *
          PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord) v) u =
      deriv (fun t ↦ s * (N2 (Function.update u 2 t) /
        Real.sqrt |W (Function.update u 2 t)|)) (u 2) := by
    rw [PseudoEuclidean.coordPartialScalar_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [heqW 2, heq2, hs2] with t hWt h2t hst
    rw [hWt, h2t, ← mul_assoc, hst, div_eq_mul_inv]
    ring
  have h0 : (Real.sqrt |W u|)⁻¹ *
      deriv (fun t ↦ s * (N0 (Function.update u 0 t) /
        Real.sqrt |W (Function.update u 0 t)|)) (u 0) =
      (Real.sqrt |W u|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 0 N0 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 0 W u * N0 u) /
          (|W u| * Real.sqrt |W u|)) := by
    simpa [s, PseudoEuclidean.coordPartialScalar_def] using
      inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_ne_zero (hW 0) hN0 (by simpa using hWne)
  have h1 : (Real.sqrt |W u|)⁻¹ *
      deriv (fun t ↦ s * (N1 (Function.update u 1 t) /
        Real.sqrt |W (Function.update u 1 t)|)) (u 1) =
      (Real.sqrt |W u|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 1 N1 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 1 W u * N1 u) /
          (|W u| * Real.sqrt |W u|)) := by
    simpa [s, PseudoEuclidean.coordPartialScalar_def] using
      inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_ne_zero (hW 1) hN1 (by simpa using hWne)
  have h2 : (Real.sqrt |W u|)⁻¹ *
      deriv (fun t ↦ s * (N2 (Function.update u 2 t) /
        Real.sqrt |W (Function.update u 2 t)|)) (u 2) =
      (Real.sqrt |W u|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 2 N2 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 2 W u * N2 u) /
          (|W u| * Real.sqrt |W u|)) := by
    simpa [s, PseudoEuclidean.coordPartialScalar_def] using
      inv_sqrt_abs_mul_deriv_div_sqrt_abs_of_ne_zero (hW 2) hN2 (by simpa using hWne)
  rw [hd0, hd1, hd2, mul_add, mul_add, h0, h1, h2, ← mul_add, ← mul_add]

private lemma hasDerivAt_curve_coord {γ : ℝ → Fin 4 → ℝ} (coord : Fin 4) {t₀ : ℝ}
    (hγ : DifferentiableAt ℝ γ t₀) :
    HasDerivAt (fun t ↦ γ t coord) (deriv γ t₀ coord) t₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) coord).hasFDerivAt.comp_hasDerivAt
    t₀ hγ.hasDerivAt

private lemma coordPartialScalar_twoRuledMap_coord (α β γ : ℝ → Fin 4 → ℝ) (coord : Fin 4)
    (j : Fin 3) (v : Fin 3 → ℝ)
    (hα : DifferentiableAt ℝ α (v 0)) (hβ : DifferentiableAt ℝ β (v 0))
    (hγ : DifferentiableAt ℝ γ (v 0)) :
    PseudoEuclidean.coordPartialScalar j (fun w ↦ twoRuledMap α β γ w coord) v =
      PseudoEuclidean.coordPartial j (twoRuledMap α β γ) v coord := by
  have hd : HasDerivAt (fun t ↦ twoRuledMap α β γ (Function.update v j t) coord)
      (PseudoEuclidean.coordPartial j (twoRuledMap α β γ) v coord) (v j) := by
    fin_cases j <;> dsimp
    · rw [coordPartial_zero_twoRuledMap hα hβ hγ]
      have hfun : (fun t ↦ twoRuledMap α β γ (Function.update v 0 t) coord) =
          fun t ↦ α t coord + v 1 * β t coord + v 2 * γ t coord := by ext t; simp
      rw [hfun]
      exact ((hasDerivAt_curve_coord coord hα).fun_add
        ((hasDerivAt_curve_coord coord hβ).const_mul (v 1))).fun_add
        ((hasDerivAt_curve_coord coord hγ).const_mul (v 2))
    · rw [coordPartial_one_twoRuledMap]
      have hfun : (fun t ↦ twoRuledMap α β γ (Function.update v 1 t) coord) =
          fun t ↦ α (v 0) coord + t * β (v 0) coord + v 2 * γ (v 0) coord := by ext t; simp
      rw [hfun]
      simpa using ((hasDerivAt_const (v 1) (α (v 0) coord)).fun_add
        ((hasDerivAt_id (v 1)).mul_const (β (v 0) coord))).fun_add
        (hasDerivAt_const (v 1) (v 2 * γ (v 0) coord))
    · rw [coordPartial_two_twoRuledMap]
      have hfun : (fun t ↦ twoRuledMap α β γ (Function.update v 2 t) coord) =
          fun t ↦ α (v 0) coord + v 1 * β (v 0) coord + t * γ (v 0) coord := by ext t; simp
      rw [hfun]
      simpa using ((hasDerivAt_const (v 2) (α (v 0) coord)).fun_add
        (hasDerivAt_const (v 2) (v 1 * β (v 0) coord))).fun_add
        ((hasDerivAt_id (v 2)).mul_const (γ (v 0) coord))
  exact hd.coordPartialScalar_eq

private lemma sum_inv_row_coordPartialScalar_twoRuledMap (coord : Fin 4)
    {α β γ : ℝ → Fin 4 → ℝ} {v : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (v 0)) (hβ : DifferentiableAt ℝ β (v 0))
    (hγ : DifferentiableAt ℝ γ (v 0)) (M : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    ∑ j : Fin 3, M k j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ twoRuledMap α β γ w coord) v =
      M k 0 * (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
        M k 1 * β (v 0) coord + M k 2 * γ (v 0) coord := by
  rw [Fin.sum_univ_three,
    coordPartialScalar_twoRuledMap_coord α β γ coord 0 v hα hβ hγ,
    coordPartialScalar_twoRuledMap_coord α β γ coord 1 v hα hβ hγ,
    coordPartialScalar_twoRuledMap_coord α β γ coord 2 v hα hβ hγ,
    coordPartial_zero_twoRuledMap hα hβ hγ,
    coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap]
  simp [add_assoc]

private lemma differentiableAt_deriv_of_contDiffAt3 {g : ℝ → Fin 4 → ℝ} {t₀ : ℝ}
    (hg : ContDiffAt ℝ 3 g t₀) : DifferentiableAt ℝ (deriv g) t₀ :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma differentiableAt_comp_fst {g : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g (u 0)) (k : Fin 4) :
    DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ g (v 0) k) u :=
  differentiableAt_pi.mp (hg.comp u (by fun_prop)) k

private lemma differentiableAt_v1_coord {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 3 α (u 0)) (hβ : ContDiffAt ℝ 3 β (u 0))
    (hγ : ContDiffAt ℝ 3 γ (u 0)) (k : Fin 4) :
    DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦
      deriv α (v 0) k + v 1 * deriv β (v 0) k + v 2 * deriv γ (v 0) k) u := by
  have hdα := differentiableAt_comp_fst (differentiableAt_deriv_of_contDiffAt3 hα) k
  have hdβ := differentiableAt_comp_fst (differentiableAt_deriv_of_contDiffAt3 hβ) k
  have hdγ := differentiableAt_comp_fst (differentiableAt_deriv_of_contDiffAt3 hγ) k
  fun_prop

private lemma differentiableAt_twoRuledMap_coord {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 3 α (u 0)) (hβ : ContDiffAt ℝ 3 β (u 0))
    (hγ : ContDiffAt ℝ 3 γ (u 0)) (k : Fin 4) :
    DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ twoRuledMap α β γ v k) u := by
  have hα' := differentiableAt_comp_fst (hα.differentiableAt (by decide)) k
  have hβ' := differentiableAt_comp_fst (hβ.differentiableAt (by decide)) k
  have hγ' := differentiableAt_comp_fst (hγ.differentiableAt (by decide)) k
  have h1 : DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ v 1) u := differentiableAt_apply 1 u
  have h2 : DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ v 2) u := differentiableAt_apply 2 u
  simp only [twoRuledMap_apply]
  exact (hα'.add (h1.mul hβ')).add (h2.mul hγ')

private lemma differentiableAt_ruledCoeff {f : ℝ → ℝ → ℝ} {α β γ : ℝ → Fin 4 → ℝ}
    {u : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (twoRuledMap α β γ u 2, twoRuledMap α β γ u 3))
    (hα : ContDiffAt ℝ 3 α (u 0)) (hβ : ContDiffAt ℝ 3 β (u 0))
    (hγ : ContDiffAt ℝ 3 γ (u 0)) :
    DifferentiableAt ℝ (ruledA f α β γ) u ∧ DifferentiableAt ℝ (ruledB f α β γ) u ∧
      DifferentiableAt ℝ (ruledC f α β γ) u ∧ DifferentiableAt ℝ (ruledEInner f α β γ) u := by
  have hβ' : ∀ i : Fin 4, DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ β (v 0) i) u :=
    differentiableAt_comp_fst (hβ.differentiableAt (by decide))
  have hγ' : ∀ i : Fin 4, DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ γ (v 0) i) u :=
    differentiableAt_comp_fst (hγ.differentiableAt (by decide))
  have h2 := differentiableAt_twoRuledMap_coord hα hβ hγ 2
  have h3 := differentiableAt_twoRuledMap_coord hα hβ hγ 3
  have hfcomp : DifferentiableAt ℝ
      (fun v : Fin 3 → ℝ ↦ f (twoRuledMap α β γ v 2) (twoRuledMap α β γ v 3)) u := by
    change DifferentiableAt ℝ
      (Function.uncurry f ∘ fun v : Fin 3 → ℝ ↦ (twoRuledMap α β γ v 2, twoRuledMap α β γ v 3)) u
    exact hf.comp u (h2.prodMk h3)
  have hv := differentiableAt_v1_coord hα hβ hγ
  have hF (i j : Fin 4) : DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ ruledF α β γ v i j) u := by
    simp only [ruledF_def]
    exact (hβ' i).mul (hv j)
  have hE (i j : Fin 4) : DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦ ruledE α β γ v i j) u := by
    simp only [ruledE_def]
    exact (hγ' i).mul (hv j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun v ↦ ruledA f α β γ v) u
    simp only [ruledA_def]; fun_prop
  · change DifferentiableAt ℝ (fun v ↦ ruledB f α β γ v) u
    simp only [ruledB_def]
    exact (hfcomp.mul ((hF 2 3).add (hF 3 2))).add
      (((hF 0 2).add (hF 2 0)).add ((hF 1 3).add (hF 3 1)))
  · change DifferentiableAt ℝ (fun v ↦ ruledC f α β γ v) u
    simp only [ruledC_def]
    exact (hfcomp.mul ((hE 2 3).add (hE 3 2))).add
      (((hE 0 2).add (hE 2 0)).add ((hE 1 3).add (hE 3 1)))
  · change DifferentiableAt ℝ (fun v ↦ ruledEInner f α β γ v) u
    simp only [ruledEInner_def]
    exact (hfcomp.mul (((hβ' 2).mul (hγ' 3)).add ((hβ' 3).mul (hγ' 2)))).add
      ((((hβ' 0).mul (hγ' 2)).add ((hβ' 2).mul (hγ' 0))).add
        (((hβ' 1).mul (hγ' 3)).add ((hβ' 3).mul (hγ' 1))))

private lemma differentiableAt_ruled_combo {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (coord : Fin 4) (hα : ContDiffAt ℝ 3 α (u 0)) (hβ : ContDiffAt ℝ 3 β (u 0))
    (hγ : ContDiffAt ℝ 3 γ (u 0)) {c0 c1 c2 : (Fin 3 → ℝ) → ℝ}
    (hc0 : DifferentiableAt ℝ c0 u) (hc1 : DifferentiableAt ℝ c1 u)
    (hc2 : DifferentiableAt ℝ c2 u) :
    DifferentiableAt ℝ (fun v : Fin 3 → ℝ ↦
      c0 v * (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
        c1 v * β (v 0) coord + c2 v * γ (v 0) coord) u := by
  have hβ' := differentiableAt_comp_fst (hβ.differentiableAt (by decide)) coord
  have hγ' := differentiableAt_comp_fst (hγ.differentiableAt (by decide)) coord
  have hv := differentiableAt_v1_coord hα hβ hγ coord
  exact ((hc0.mul hv).add (hc1.mul hβ')).add (hc2.mul hγ')

private lemma differentiable_update_coord (u : Fin 3 → ℝ) (i : Fin 3) :
    Differentiable ℝ (fun t : ℝ ↦ Function.update u i t) :=
  differentiable_pi.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, differentiable_const]

private lemma differentiableAt_update_comp {G : (Fin 3 → ℝ) → ℝ} {u : Fin 3 → ℝ}
    (hG : DifferentiableAt ℝ G u) (k : Fin 3) :
    DifferentiableAt ℝ (fun t ↦ G (Function.update u k t)) (u k) := by
  have hG' : DifferentiableAt ℝ G (Function.update u k (u k)) := by
    simpa [Function.update_eq_self] using hG
  exact hG'.comp (u k) (differentiable_update_coord u k).differentiableAt

private lemma eventually_update_mem {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (k : Fin 3) :
    ∀ᶠ t in nhds (u k), Function.update u k t ∈ U :=
  (differentiable_update_coord u k).continuous.continuousAt.eventually
    (hU.mem_nhds (by simpa using hu))

private lemma laplaceBeltrami_of_differentiable_and_inv (f : ℝ → ℝ → ℝ)
    (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (coord : Fin 4) {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {W N0 N1 N2 : (Fin 3 → ℝ) → ℝ} {u : Fin 3 → ℝ} (hu : u ∈ U)
    (hWne : W u ≠ 0) (hWdiff : DifferentiableAt ℝ W u)
    (hN0diff : DifferentiableAt ℝ N0 u) (hN1diff : DifferentiableAt ℝ N1 u)
    (hN2diff : DifferentiableAt ℝ N2 u)
    (honU : ∀ v ∈ U, (walkerFirstFundForm f φ v).det = W v)
    (hinv_row : ∀ k : Fin 3, ∀ᶠ t in nhds (u k),
      ∑ j : Fin 3, (walkerFirstFundForm f φ (Function.update u k t))⁻¹ k j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ φ w coord) (Function.update u k t) =
      (W (Function.update u k t))⁻¹ *
        (match k with | 0 => N0 | 1 => N1 | 2 => N2) (Function.update u k t)) :
    walkerLaplaceBeltrami f φ (fun w ↦ φ w coord) u =
      (Real.sqrt |W u|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 0 N0 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 0 W u * N0 u) /
            (|W u| * Real.sqrt |W u|) +
          (PseudoEuclidean.coordPartialScalar 1 N1 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 1 W u * N1 u) /
            (|W u| * Real.sqrt |W u|) +
          (PseudoEuclidean.coordPartialScalar 2 N2 u * W u -
            (1 / 2 : ℝ) * PseudoEuclidean.coordPartialScalar 2 W u * N2 u) /
            (|W u| * Real.sqrt |W u|)) :=
  laplaceBeltrami_of_eventually_det_and_inv f φ coord hWne
    (fun i ↦ differentiableAt_update_comp hWdiff i)
    (differentiableAt_update_comp hN0diff 0)
    (differentiableAt_update_comp hN1diff 1)
    (differentiableAt_update_comp hN2diff 2)
    (fun i ↦ (eventually_update_mem hU hu i).mono fun _ htU ↦ honU _ htU)
    (hinv_row 0) (hinv_row 1) (hinv_row 2)

variable (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ) (coord : Fin 4)

/-- Component `Δφ_{coord}` of the Laplace-Beltrami operator for a `2`-ruled hypersurface of
**type-1** with orthogonal directors (`e = 0`, `\label{eq3.23}`). -/
def ruledLaplaceType1OrthComp : ℝ :=
  let W : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledA f α β γ v - ruledB f α β γ v ^ 2 - ruledC f α β γ v ^ 2
  let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
    (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
      ruledB f α β γ v * β (v 0) coord - ruledC f α β γ v * γ (v 0) coord
  let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
    -ruledB f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      (ruledA f α β γ v - ruledC f α β γ v ^ 2) * β (v 0) coord +
      ruledB f α β γ v * ruledC f α β γ v * γ (v 0) coord
  let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
    -ruledC f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledB f α β γ v * ruledC f α β γ v * β (v 0) coord +
      (ruledA f α β γ v - ruledB f α β γ v ^ 2) * γ (v 0) coord
  let Wu := W u
  let V1 := PseudoEuclidean.coordPartialScalar 0 W u
  let V2 := PseudoEuclidean.coordPartialScalar 1 W u
  let V3 := PseudoEuclidean.coordPartialScalar 2 W u
  (Real.sqrt |Wu|)⁻¹ *
    ((PseudoEuclidean.coordPartialScalar 0 N1 u * Wu - (1 / 2 : ℝ) * V1 * N1 u) /
        (|Wu| * Real.sqrt |Wu|) +
      (PseudoEuclidean.coordPartialScalar 1 N2 u * Wu - (1 / 2 : ℝ) * V2 * N2 u) /
        (|Wu| * Real.sqrt |Wu|) +
      (PseudoEuclidean.coordPartialScalar 2 N3 u * Wu - (1 / 2 : ℝ) * V3 * N3 u) /
        (|Wu| * Real.sqrt |Wu|))

/-- Definitional unfolding of `ruledLaplaceType1OrthComp`. -/
theorem ruledLaplaceType1OrthComp_def :
    ruledLaplaceType1OrthComp f α β γ u coord =
      let W : (Fin 3 → ℝ) → ℝ := fun v ↦
        ruledA f α β γ v - ruledB f α β γ v ^ 2 - ruledC f α β γ v ^ 2
      let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
          ruledB f α β γ v * β (v 0) coord - ruledC f α β γ v * γ (v 0) coord
      let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
        -ruledB f α β γ v *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          (ruledA f α β γ v - ruledC f α β γ v ^ 2) * β (v 0) coord +
          ruledB f α β γ v * ruledC f α β γ v * γ (v 0) coord
      let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
        -ruledC f α β γ v *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          ruledB f α β γ v * ruledC f α β γ v * β (v 0) coord +
          (ruledA f α β γ v - ruledB f α β γ v ^ 2) * γ (v 0) coord
      let Wu := W u
      let V1 := PseudoEuclidean.coordPartialScalar 0 W u
      let V2 := PseudoEuclidean.coordPartialScalar 1 W u
      let V3 := PseudoEuclidean.coordPartialScalar 2 W u
      (Real.sqrt |Wu|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 0 N1 u * Wu - (1 / 2 : ℝ) * V1 * N1 u) /
            (|Wu| * Real.sqrt |Wu|) +
          (PseudoEuclidean.coordPartialScalar 1 N2 u * Wu - (1 / 2 : ℝ) * V2 * N2 u) /
            (|Wu| * Real.sqrt |Wu|) +
          (PseudoEuclidean.coordPartialScalar 2 N3 u * Wu - (1 / 2 : ℝ) * V3 * N3 u) /
            (|Wu| * Real.sqrt |Wu|)) := rfl

/-- Component `Δφ_{coord}` of the Laplace-Beltrami operator for a `2`-ruled hypersurface of
**type-2** with orthogonal directors (`e = 0`, `\label{eq4.9}`). -/
def ruledLaplaceType2OrthComp : ℝ :=
  let T : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledA f α β γ v + ruledB f α β γ v ^ 2 + ruledC f α β γ v ^ 2
  let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
    (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledB f α β γ v * β (v 0) coord + ruledC f α β γ v * γ (v 0) coord
  let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledB f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      (-ruledA f α β γ v - ruledC f α β γ v ^ 2) * β (v 0) coord +
      ruledB f α β γ v * ruledC f α β γ v * γ (v 0) coord
  let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledC f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledB f α β γ v * ruledC f α β γ v * β (v 0) coord +
      (-ruledA f α β γ v - ruledB f α β γ v ^ 2) * γ (v 0) coord
  let Tu := T u
  let R1 := PseudoEuclidean.coordPartialScalar 0 T u
  let R2 := PseudoEuclidean.coordPartialScalar 1 T u
  let R3 := PseudoEuclidean.coordPartialScalar 2 T u
  (Real.sqrt |Tu|)⁻¹ *
    ((PseudoEuclidean.coordPartialScalar 0 N1 u * Tu - (1 / 2 : ℝ) * R1 * N1 u) /
        (|Tu| * Real.sqrt |Tu|) +
      (PseudoEuclidean.coordPartialScalar 1 N2 u * Tu - (1 / 2 : ℝ) * R2 * N2 u) /
        (|Tu| * Real.sqrt |Tu|) +
      (PseudoEuclidean.coordPartialScalar 2 N3 u * Tu - (1 / 2 : ℝ) * R3 * N3 u) /
        (|Tu| * Real.sqrt |Tu|))

/-- Definitional unfolding of `ruledLaplaceType2OrthComp`. -/
theorem ruledLaplaceType2OrthComp_def :
    ruledLaplaceType2OrthComp f α β γ u coord =
      let T : (Fin 3 → ℝ) → ℝ := fun v ↦
        ruledA f α β γ v + ruledB f α β γ v ^ 2 + ruledC f α β γ v ^ 2
      let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          ruledB f α β γ v * β (v 0) coord + ruledC f α β γ v * γ (v 0) coord
      let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
        ruledB f α β γ v *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          (-ruledA f α β γ v - ruledC f α β γ v ^ 2) * β (v 0) coord +
          ruledB f α β γ v * ruledC f α β γ v * γ (v 0) coord
      let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
        ruledC f α β γ v *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          ruledB f α β γ v * ruledC f α β γ v * β (v 0) coord +
          (-ruledA f α β γ v - ruledB f α β γ v ^ 2) * γ (v 0) coord
      let Tu := T u
      let R1 := PseudoEuclidean.coordPartialScalar 0 T u
      let R2 := PseudoEuclidean.coordPartialScalar 1 T u
      let R3 := PseudoEuclidean.coordPartialScalar 2 T u
      (Real.sqrt |Tu|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 0 N1 u * Tu - (1 / 2 : ℝ) * R1 * N1 u) /
            (|Tu| * Real.sqrt |Tu|) +
          (PseudoEuclidean.coordPartialScalar 1 N2 u * Tu - (1 / 2 : ℝ) * R2 * N2 u) /
            (|Tu| * Real.sqrt |Tu|) +
          (PseudoEuclidean.coordPartialScalar 2 N3 u * Tu - (1 / 2 : ℝ) * R3 * N3 u) /
            (|Tu| * Real.sqrt |Tu|)) := rfl

/-- Component `Δφ_{coord}` of the Laplace-Beltrami operator for a non-degenerate `2`-ruled
hypersurface of **type-3** (`L = 2 b c e - a e² ≠ 0`, `\label{eq5.9}`). -/
def ruledLaplaceType3Comp : ℝ :=
  let L : (Fin 3 → ℝ) → ℝ := fun v ↦ ruledDetType3 f α β γ v
  let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
    -(ruledEInner f α β γ v ^ 2) *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledC f α β γ v * ruledEInner f α β γ v * β (v 0) coord +
      ruledB f α β γ v * ruledEInner f α β γ v * γ (v 0) coord
  let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledC f α β γ v * ruledEInner f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
      ruledC f α β γ v ^ 2 * β (v 0) coord +
      (ruledB f α β γ v * ruledC f α β γ v - ruledA f α β γ v * ruledEInner f α β γ v) *
        γ (v 0) coord
  let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledB f α β γ v * ruledEInner f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      (ruledB f α β γ v * ruledC f α β γ v - ruledA f α β γ v * ruledEInner f α β γ v) *
        β (v 0) coord -
      ruledB f α β γ v ^ 2 * γ (v 0) coord
  let Lu := L u
  let J1 := PseudoEuclidean.coordPartialScalar 0 L u
  let J2 := PseudoEuclidean.coordPartialScalar 1 L u
  let J3 := PseudoEuclidean.coordPartialScalar 2 L u
  (Real.sqrt |Lu|)⁻¹ *
    ((PseudoEuclidean.coordPartialScalar 0 N1 u * Lu - (1 / 2 : ℝ) * J1 * N1 u) /
        (|Lu| * Real.sqrt |Lu|) +
      (PseudoEuclidean.coordPartialScalar 1 N2 u * Lu - (1 / 2 : ℝ) * J2 * N2 u) /
        (|Lu| * Real.sqrt |Lu|) +
      (PseudoEuclidean.coordPartialScalar 2 N3 u * Lu - (1 / 2 : ℝ) * J3 * N3 u) /
        (|Lu| * Real.sqrt |Lu|))

/-- Definitional unfolding of `ruledLaplaceType3Comp`. -/
theorem ruledLaplaceType3Comp_def :
    ruledLaplaceType3Comp f α β γ u coord =
      let L : (Fin 3 → ℝ) → ℝ := fun v ↦ ruledDetType3 f α β γ v
      let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
        -(ruledEInner f α β γ v ^ 2) *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          ruledC f α β γ v * ruledEInner f α β γ v * β (v 0) coord +
          ruledB f α β γ v * ruledEInner f α β γ v * γ (v 0) coord
      let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
        ruledC f α β γ v * ruledEInner f α β γ v *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
          ruledC f α β γ v ^ 2 * β (v 0) coord +
          (ruledB f α β γ v * ruledC f α β γ v - ruledA f α β γ v * ruledEInner f α β γ v) *
            γ (v 0) coord
      let N3 : (Fin 3 → ℝ) → ℝ := fun v ↦
        ruledB f α β γ v * ruledEInner f α β γ v *
            (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
          (ruledB f α β γ v * ruledC f α β γ v - ruledA f α β γ v * ruledEInner f α β γ v) *
            β (v 0) coord -
          ruledB f α β γ v ^ 2 * γ (v 0) coord
      let Lu := L u
      let J1 := PseudoEuclidean.coordPartialScalar 0 L u
      let J2 := PseudoEuclidean.coordPartialScalar 1 L u
      let J3 := PseudoEuclidean.coordPartialScalar 2 L u
      (Real.sqrt |Lu|)⁻¹ *
        ((PseudoEuclidean.coordPartialScalar 0 N1 u * Lu - (1 / 2 : ℝ) * J1 * N1 u) /
            (|Lu| * Real.sqrt |Lu|) +
          (PseudoEuclidean.coordPartialScalar 1 N2 u * Lu - (1 / 2 : ℝ) * J2 * N2 u) /
            (|Lu| * Real.sqrt |Lu|) +
          (PseudoEuclidean.coordPartialScalar 2 N3 u * Lu - (1 / 2 : ℝ) * J3 * N3 u) /
            (|Lu| * Real.sqrt |Lu|)) := rfl

/-- **Theorem 3.6 (`\label{eq3.23}`)**: explicit component formula `Δφ_{coord}` for the
Laplace-Beltrami operator of a non-degenerate `2`-ruled hypersurface of **type-1** with
orthogonal directors (`e = 0`) on an open domain `U`. -/
theorem walkerLaplaceBeltrami_type1_orth {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (ht1 : IsTwoRuledType1 f α β γ U) (horth : IsOrthogonalDirectors f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hne : ruledDetType1 f α β γ u ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (twoRuledMap α β γ u 2, twoRuledMap α β γ u 3)) :
    walkerLaplaceBeltrami f (twoRuledMap α β γ) (fun w ↦ twoRuledMap α β γ w coord) u =
      ruledLaplaceType1OrthComp f α β γ u coord := by
  rcases ht1 with ⟨hα, hβ, hγ, hdir⟩
  obtain ⟨ha, hb, hc, _⟩ := differentiableAt_ruledCoeff hf (hα u hu) (hβ u hu) (hγ u hu)
  have he : ∀ v ∈ U, ruledEInner f α β γ v = 0 := fun v hvU ↦ by
    have h := horth v hvU; rw [walkerBilin_eq] at h; rw [ruledEInner_def]; dsimp only
    linear_combination h
  let W : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledA f α β γ v - ruledB f α β γ v ^ 2 - ruledC f α β γ v ^ 2
  let N0 : (Fin 3 → ℝ) → ℝ := fun v ↦
    (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
      ruledB f α β γ v * β (v 0) coord - ruledC f α β γ v * γ (v 0) coord
  let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
    -ruledB f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      (ruledA f α β γ v - ruledC f α β γ v ^ 2) * β (v 0) coord +
      ruledB f α β γ v * ruledC f α β γ v * γ (v 0) coord
  let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
    -ruledC f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledB f α β γ v * ruledC f α β γ v * β (v 0) coord +
      (ruledA f α β γ v - ruledB f α β γ v ^ 2) * γ (v 0) coord
  have hWdiff : DifferentiableAt ℝ W u := by dsimp [W]; fun_prop
  have hN0diff : DifferentiableAt ℝ N0 u := by
    simpa [N0, sub_eq_add_neg, neg_mul] using
      differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
        (differentiableAt_const 1) hb.neg hc.neg
  have hN1diff : DifferentiableAt ℝ N1 u :=
    differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
      hb.neg (by fun_prop) (by fun_prop)
  have hN2diff : DifferentiableAt ℝ N2 u :=
    differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
      hc.neg (by fun_prop) (by fun_prop)
  have hWne : W u ≠ 0 := by
    dsimp [W]; rw [ruledDetType1_def, he u hu] at hne
    intro h; apply hne; linarith
  have honU : ∀ v ∈ U, (walkerFirstFundForm f (twoRuledMap α β γ) v).det = W v := fun v hvU ↦ by
    rw [det_walkerFirstFundForm_type1 f α β γ ⟨hα, hβ, hγ, hdir⟩ hvU]
    simp [W, ruledDetType1_def, he v hvU]; ring
  have hinv_row (k : Fin 3) : ∀ᶠ t in nhds (u k),
      ∑ j : Fin 3, (walkerFirstFundForm f (twoRuledMap α β γ) (Function.update u k t))⁻¹ k j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ twoRuledMap α β γ w coord)
          (Function.update u k t) =
      (W (Function.update u k t))⁻¹ *
        (match k with | 0 => N0 | 1 => N1 | 2 => N2) (Function.update u k t) := by
    have hne_nhds : ∀ᶠ t in nhds (u k), W (Function.update u k t) ≠ 0 :=
      (differentiableAt_update_comp hWdiff k).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa using hWne))
    filter_upwards [eventually_update_mem hU hu k, hne_nhds] with t htU htn
    set v := Function.update u k t
    have hdetv : ruledDetType1 f α β γ v ≠ 0 := by
      have : ruledDetType1 f α β γ v = W v := by simp [W, ruledDetType1_def, he v htU]; ring
      rw [this]; exact htn
    rw [sum_inv_row_coordPartialScalar_twoRuledMap coord
        ((hα v htU).differentiableAt (by decide)) ((hβ v htU).differentiableAt (by decide))
        ((hγ v htU).differentiableAt (by decide)),
      inv_walkerFirstFundForm_type1 f α β γ ⟨hα, hβ, hγ, hdir⟩ htU hdetv]
    have hWv : (ruledDetType1 f α β γ v)⁻¹ = (W v)⁻¹ := by
      congr 1; simp [W, ruledDetType1_def, he v htU]; ring
    rw [hWv]
    fin_cases k <;>
      simp [Matrix.smul_apply, Matrix.of_apply, he v htU, N0, N1, N2] <;> ring
  exact laplaceBeltrami_of_differentiable_and_inv f (twoRuledMap α β γ) coord hU hu
    hWne hWdiff hN0diff hN1diff hN2diff honU hinv_row

/-- **Theorem 3.11 (`\label{eq4.9}`)**: explicit component formula `Δφ_{coord}` for the
Laplace-Beltrami operator of a non-degenerate `2`-ruled hypersurface of **type-2** with
orthogonal directors (`e = 0`) on an open domain `U`. -/
theorem walkerLaplaceBeltrami_type2_orth {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (ht2 : IsTwoRuledType2 f α β γ U) (horth : IsOrthogonalDirectors f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hne : ruledDetType2 f α β γ u ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (twoRuledMap α β γ u 2, twoRuledMap α β γ u 3)) :
    walkerLaplaceBeltrami f (twoRuledMap α β γ) (fun w ↦ twoRuledMap α β γ w coord) u =
      ruledLaplaceType2OrthComp f α β γ u coord := by
  rcases ht2 with ⟨hα, hβ, hγ, hdir⟩
  obtain ⟨ha, hb, hc, _⟩ := differentiableAt_ruledCoeff hf (hα u hu) (hβ u hu) (hγ u hu)
  have he : ∀ v ∈ U, ruledEInner f α β γ v = 0 := fun v hvU ↦ by
    have h := horth v hvU; rw [walkerBilin_eq] at h; rw [ruledEInner_def]; dsimp only
    linear_combination h
  let T : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledA f α β γ v + ruledB f α β γ v ^ 2 + ruledC f α β γ v ^ 2
  let N0 : (Fin 3 → ℝ) → ℝ := fun v ↦
    (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledB f α β γ v * β (v 0) coord + ruledC f α β γ v * γ (v 0) coord
  let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledB f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      (-ruledA f α β γ v - ruledC f α β γ v ^ 2) * β (v 0) coord +
      ruledB f α β γ v * ruledC f α β γ v * γ (v 0) coord
  let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledC f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledB f α β γ v * ruledC f α β γ v * β (v 0) coord +
      (-ruledA f α β γ v - ruledB f α β γ v ^ 2) * γ (v 0) coord
  have hTdiff : DifferentiableAt ℝ T u := by dsimp [T]; fun_prop
  have hN0diff : DifferentiableAt ℝ N0 u := by
    simpa [N0] using differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
      (differentiableAt_const 1) hb hc
  have hN1diff : DifferentiableAt ℝ N1 u :=
    differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
      hb (by fun_prop) (by fun_prop)
  have hN2diff : DifferentiableAt ℝ N2 u :=
    differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
      hc (by fun_prop) (by fun_prop)
  have hTne : T u ≠ 0 := by
    dsimp [T]; rw [ruledDetType2_def, he u hu] at hne
    intro h; apply hne; linarith
  have honU : ∀ v ∈ U, (walkerFirstFundForm f (twoRuledMap α β γ) v).det = T v := fun v hvU ↦ by
    rw [det_walkerFirstFundForm_type2 f α β γ ⟨hα, hβ, hγ, hdir⟩ hvU]
    simp [T, ruledDetType2_def, he v hvU]; ring
  have hinv_row (k : Fin 3) : ∀ᶠ t in nhds (u k),
      ∑ j : Fin 3, (walkerFirstFundForm f (twoRuledMap α β γ) (Function.update u k t))⁻¹ k j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ twoRuledMap α β γ w coord)
          (Function.update u k t) =
      (T (Function.update u k t))⁻¹ *
        (match k with | 0 => N0 | 1 => N1 | 2 => N2) (Function.update u k t) := by
    have hne_nhds : ∀ᶠ t in nhds (u k), T (Function.update u k t) ≠ 0 :=
      (differentiableAt_update_comp hTdiff k).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa using hTne))
    filter_upwards [eventually_update_mem hU hu k, hne_nhds] with t htU htn
    set v := Function.update u k t
    have hdetv : ruledDetType2 f α β γ v ≠ 0 := by
      have : ruledDetType2 f α β γ v = T v := by simp [T, ruledDetType2_def, he v htU]; ring
      rw [this]; exact htn
    rw [sum_inv_row_coordPartialScalar_twoRuledMap coord
        ((hα v htU).differentiableAt (by decide)) ((hβ v htU).differentiableAt (by decide))
        ((hγ v htU).differentiableAt (by decide)),
      inv_walkerFirstFundForm_type2 f α β γ ⟨hα, hβ, hγ, hdir⟩ htU hdetv]
    have hTv : (ruledDetType2 f α β γ v)⁻¹ = (T v)⁻¹ := by
      congr 1; simp [T, ruledDetType2_def, he v htU]; ring
    rw [hTv]
    fin_cases k <;>
      simp [Matrix.smul_apply, Matrix.of_apply, he v htU, N0, N1, N2] <;> ring
  exact laplaceBeltrami_of_differentiable_and_inv f (twoRuledMap α β γ) coord hU hu
    hTne hTdiff hN0diff hN1diff hN2diff honU hinv_row

/-- **Theorem 3.16 (`\label{eq5.9}`)**: explicit component formula `Δφ_{coord}` for the
Laplace-Beltrami operator of a non-degenerate `2`-ruled hypersurface of **type-3** on an open
domain `U`. -/
theorem walkerLaplaceBeltrami_type3 {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hne : ruledDetType3 f α β γ u ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (twoRuledMap α β γ u 2, twoRuledMap α β γ u 3)) :
    walkerLaplaceBeltrami f (twoRuledMap α β γ) (fun w ↦ twoRuledMap α β γ w coord) u =
      ruledLaplaceType3Comp f α β γ u coord := by
  rcases ht3 with ⟨hα, hβ, hγ, hdir⟩
  obtain ⟨ha, hb, hc, he⟩ := differentiableAt_ruledCoeff hf (hα u hu) (hβ u hu) (hγ u hu)
  let L : (Fin 3 → ℝ) → ℝ := fun v ↦ ruledDetType3 f α β γ v
  let N0 : (Fin 3 → ℝ) → ℝ := fun v ↦
    -(ruledEInner f α β γ v ^ 2) *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      ruledC f α β γ v * ruledEInner f α β γ v * β (v 0) coord +
      ruledB f α β γ v * ruledEInner f α β γ v * γ (v 0) coord
  let N1 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledC f α β γ v * ruledEInner f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) -
      ruledC f α β γ v ^ 2 * β (v 0) coord +
      (ruledB f α β γ v * ruledC f α β γ v - ruledA f α β γ v * ruledEInner f α β γ v) *
        γ (v 0) coord
  let N2 : (Fin 3 → ℝ) → ℝ := fun v ↦
    ruledB f α β γ v * ruledEInner f α β γ v *
        (deriv α (v 0) coord + v 1 * deriv β (v 0) coord + v 2 * deriv γ (v 0) coord) +
      (ruledB f α β γ v * ruledC f α β γ v - ruledA f α β γ v * ruledEInner f α β γ v) *
        β (v 0) coord -
      ruledB f α β γ v ^ 2 * γ (v 0) coord
  have hLdiff : DifferentiableAt ℝ L u := by
    change DifferentiableAt ℝ (fun v ↦ ruledDetType3 f α β γ v) u
    simp only [ruledDetType3_def]; fun_prop
  have hN0diff : DifferentiableAt ℝ N0 u :=
    differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
      (he.pow 2).neg (hc.mul he) (hb.mul he)
  have hN1diff : DifferentiableAt ℝ N1 u := by
    simpa [N1, sub_eq_add_neg, neg_mul] using
      differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
        (hc.mul he) (hc.pow 2).neg ((hb.mul hc).sub (ha.mul he))
  have hN2diff : DifferentiableAt ℝ N2 u := by
    simpa [N2, sub_eq_add_neg, neg_mul] using
      differentiableAt_ruled_combo coord (hα u hu) (hβ u hu) (hγ u hu)
        (hb.mul he) ((hb.mul hc).sub (ha.mul he)) (hb.pow 2).neg
  have honU : ∀ v ∈ U, (walkerFirstFundForm f (twoRuledMap α β γ) v).det = L v := fun v hvU ↦
    det_walkerFirstFundForm_type3 f α β γ ⟨hα, hβ, hγ, hdir⟩ hvU
  have hinv_row (k : Fin 3) : ∀ᶠ t in nhds (u k),
      ∑ j : Fin 3, (walkerFirstFundForm f (twoRuledMap α β γ) (Function.update u k t))⁻¹ k j *
        PseudoEuclidean.coordPartialScalar j (fun w ↦ twoRuledMap α β γ w coord)
          (Function.update u k t) =
      (L (Function.update u k t))⁻¹ *
        (match k with | 0 => N0 | 1 => N1 | 2 => N2) (Function.update u k t) := by
    have hne_nhds : ∀ᶠ t in nhds (u k), L (Function.update u k t) ≠ 0 :=
      (differentiableAt_update_comp hLdiff k).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa [L] using hne))
    filter_upwards [eventually_update_mem hU hu k, hne_nhds] with t htU htn
    set v := Function.update u k t
    rw [sum_inv_row_coordPartialScalar_twoRuledMap coord
        ((hα v htU).differentiableAt (by decide)) ((hβ v htU).differentiableAt (by decide))
        ((hγ v htU).differentiableAt (by decide)),
      inv_walkerFirstFundForm_type3 f α β γ ⟨hα, hβ, hγ, hdir⟩ htU htn]
    fin_cases k <;>
      simp [Matrix.smul_apply, Matrix.of_apply, L, N0, N1, N2] <;> ring
  exact laplaceBeltrami_of_differentiable_and_inv f (twoRuledMap α β γ) coord hU hu
    hne hLdiff hN0diff hN1diff hN2diff honU hinv_row

end LaplaceBeltrami

end Papers.arxiv_2212_02121
