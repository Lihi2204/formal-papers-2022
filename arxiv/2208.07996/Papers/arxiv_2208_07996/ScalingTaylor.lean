module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.TaylorBounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Scaling Auxiliary Tensor and Quadratic-Form Taylor Expansion

This module formalizes the third-order scaling derivative tensor $B_{abc}(\mathbf{x})$ and proves
the uniform near-field and far-field Taylor remainder bound for the quadratic form of the
auxiliary scaling matrix $A(\mathbf{y}) = \nabla^2 F(\mathbf{y}) +
\frac{2 \nabla F(\mathbf{y}) \nabla F(\mathbf{y})^T}{F(\mathbf{y})}$ around $\mathbf{x}$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scalingTensorB`, `Papers.arxiv_2208_07996.scalingTensorB_def`,
  `Papers.arxiv_2208_07996.scalingTensorB_apply`:
  third-order derivative tensor $B_{abc}(\mathbf{x})$ governing the first-order expansion of
  $A(\mathbf{y}) - A(\mathbf{x})$.
- `Papers.arxiv_2208_07996.taylor_quadForm_scalingMatrixA_bound`:
  quadratic-form Taylor remainder bound
  $|\|\mathbf{v}\|_{A(\mathbf{y})}^2 - \|\mathbf{v}\|_{A(\mathbf{x})}^2 -
  B_{abc}(\mathbf{x}) v^a v^b (y - x)^c| \le C \|\mathbf{v}\|^2
  (\|\mathbf{y} - \mathbf{x}\|^2 + \|\mathbf{y} - \mathbf{x}\|^4)$
  under `HasBoundedFourthDeriv` and `HasPositiveLowerBound`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:taylor_A}` (§7.2.5): `scalingTensorB`, `scalingTensorB_def`,
  `scalingTensorB_apply`, `taylor_quadForm_scalingMatrixA_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-- The third-order derivative tensor $B_{abc}(\mathbf{x})$ governing the first-order Taylor
expansion of the auxiliary scaling matrix $A(\mathbf{y}) - A(\mathbf{x})$ around $\mathbf{x}$. -/
noncomputable def scalingTensorB {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin d → Fin d → ℝ :=
  fun a b c ↦
    thirdDerivTensor F x a b c +
      (2 * hessianMatrix F x a c * gradVec F x b +
        2 * gradVec F x a * hessianMatrix F x b c) / F x -
      (2 * gradVec F x a * gradVec F x b * gradVec F x c) / (F x) ^ 2

/-- Defining formula for `scalingTensorB`. -/
lemma scalingTensorB_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scalingTensorB F x = fun a b c ↦
      thirdDerivTensor F x a b c +
        (2 * hessianMatrix F x a c * gradVec F x b +
          2 * gradVec F x a * hessianMatrix F x b c) / F x -
        (2 * gradVec F x a * gradVec F x b * gradVec F x c) / (F x) ^ 2 :=
  by rfl

/-- Entry evaluation of `scalingTensorB`. -/
@[simp, grind =]
theorem scalingTensorB_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (a b c : Fin d) :
    scalingTensorB F x a b c =
      thirdDerivTensor F x a b c +
        (2 * hessianMatrix F x a c * gradVec F x b +
          2 * gradVec F x a * hessianMatrix F x b c) / F x -
        (2 * gradVec F x a * gradVec F x b * gradVec F x c) / (F x) ^ 2 :=
  by rfl

private lemma quadForm_scalingMatrixA_eq {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    quadForm (scalingMatrixA F x) v =
      quadForm (hessianMatrix F x) v + 2 * ⟪gradVec F x, v⟫_ℝ ^ 2 / F x := by
  have hinner : ⟪gradVec F x, v⟫_ℝ = ∑ a : Fin d, v a * gradVec F x a := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ rfl
  rw [hinner, quadForm_def, quadForm_def, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [scalingMatrixA_apply]
  ring

private lemma thirdForm_scalingTensorB_eq {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    thirdForm (scalingTensorB F x) v v w =
      thirdForm (thirdDerivTensor F x) v v w +
        4 * (⟪gradVec F x, v⟫_ℝ * iteratedFDeriv ℝ 2 F x ![v, w]) / F x -
        2 * (⟪gradVec F x, v⟫_ℝ ^ 2 * ⟪gradVec F x, w⟫_ℝ) / (F x) ^ 2 := by
  have hinner_v : ⟪gradVec F x, v⟫_ℝ = ∑ a : Fin d, v a * gradVec F x a := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ rfl
  have hinner_w : ⟪gradVec F x, w⟫_ℝ = ∑ c : Fin d, w c * gradVec F x c := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ rfl
  have hhess1 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      hessianMatrix F x a c * gradVec F x b * v a * v b * w c) =
      ⟪gradVec F x, v⟫_ℝ * iteratedFDeriv ℝ 2 F x ![v, w] := by
    rw [hinner_v, ← sum_hessianMatrix_eq_iteratedFDeriv, Finset.sum_mul]
    calc (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          hessianMatrix F x a c * gradVec F x b * v a * v b * w c)
        = ∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d,
          hessianMatrix F x a c * gradVec F x b * v a * v b * w c := Finset.sum_comm
      _ = ∑ b : Fin d, (v b * gradVec F x b) *
          ∑ a : Fin d, ∑ c : Fin d, v a * hessianMatrix F x a c * w c := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hhess2 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      gradVec F x a * hessianMatrix F x b c * v a * v b * w c) =
      ⟪gradVec F x, v⟫_ℝ * iteratedFDeriv ℝ 2 F x ![v, w] := by
    rw [hinner_v, ← sum_hessianMatrix_eq_iteratedFDeriv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hgrad3 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      gradVec F x a * gradVec F x b * gradVec F x c * v a * v b * w c) =
      ⟪gradVec F x, v⟫_ℝ ^ 2 * ⟪gradVec F x, w⟫_ℝ := by
    calc (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          gradVec F x a * gradVec F x b * gradVec F x c * v a * v b * w c)
        = ∑ a : Fin d, (v a * gradVec F x a) *
          ∑ b : Fin d, (v b * gradVec F x b) *
          ∑ c : Fin d, (w c * gradVec F x c) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ a : Fin d, v a * gradVec F x a) *
          ((∑ b : Fin d, v b * gradVec F x b) *
            ∑ c : Fin d, w c * gradVec F x c) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = ⟪gradVec F x, v⟫_ℝ ^ 2 * ⟪gradVec F x, w⟫_ℝ := by
          rw [← hinner_v, ← hinner_w]
          ring
  have hcomb : 4 * (⟪gradVec F x, v⟫_ℝ * iteratedFDeriv ℝ 2 F x ![v, w]) =
      2 * (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        hessianMatrix F x a c * gradVec F x b * v a * v b * w c) +
      2 * (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        gradVec F x a * hessianMatrix F x b c * v a * v b * w c) := by
    rw [hhess1, hhess2]
    ring
  have hsplit_sum :
      thirdForm (scalingTensorB F x) v v w =
        thirdForm (thirdDerivTensor F x) v v w +
        (2 * (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          hessianMatrix F x a c * gradVec F x b * v a * v b * w c) +
         2 * (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          gradVec F x a * hessianMatrix F x b c * v a * v b * w c)) / F x -
        2 * (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          gradVec F x a * gradVec F x b * gradVec F x c * v a * v b * w c) / (F x) ^ 2 := by
    rw [thirdForm_def, thirdForm_def]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [scalingTensorB_apply]
    ring
  rw [hsplit_sum, ← hcomb, hgrad3]

private lemma norm_iteratedFDeriv_two_apply_le {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    |iteratedFDeriv ℝ 2 F x ![u, v]| ≤ ‖iteratedFDeriv ℝ 2 F x‖ * ‖u‖ * ‖v‖ := by
  have hop := (iteratedFDeriv ℝ 2 F x).le_opNorm ![u, v]
  have hprod : (∏ i : Fin 2, ‖![u, v] i‖) = ‖u‖ * ‖v‖ := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod, Real.norm_eq_abs] at hop
  linarith

private lemma norm_iteratedFDeriv_three_apply_le {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v w : EuclideanSpace ℝ (Fin d)) :
    |iteratedFDeriv ℝ 3 F x ![u, v, w]| ≤ ‖iteratedFDeriv ℝ 3 F x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hop := (iteratedFDeriv ℝ 3 F x).le_opNorm ![u, v, w]
  have hprod : (∏ i : Fin 3, ‖![u, v, w] i‖) = ‖u‖ * ‖v‖ * ‖w‖ := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hprod, Real.norm_eq_abs] at hop
  linarith

private lemma thirdForm_smul_12 {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (s : ℝ) (u w : EuclideanSpace ℝ (Fin d)) :
    thirdForm T (s • u) (s • u) w = s ^ 2 * thirdForm T u u w := by
  simp only [thirdForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

private lemma iteratedFDeriv_two_smul_both {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (y u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    iteratedFDeriv ℝ 2 F y ![s • u, s • u] = s ^ 2 * iteratedFDeriv ℝ 2 F y ![u, u] := by
  rw [← quadForm_hessianMatrix_eq_iteratedFDeriv, quadForm_smul,
    quadForm_hessianMatrix_eq_iteratedFDeriv]

private lemma iteratedFDeriv_three_smul_all {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (y u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    iteratedFDeriv ℝ 3 F y ![s • u, s • u, s • u] =
      s ^ 3 * iteratedFDeriv ℝ 3 F y ![u, u, u] := by
  rw [← thirdForm_thirdDerivTensor_eq_iteratedFDeriv,
    ← thirdForm_thirdDerivTensor_eq_iteratedFDeriv]
  simp only [thirdForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

private lemma ratio_grad_bound_near_real
    {B G₁ G₂ G₃ M r Fx Fy gx gy hxy lxy h3u h2yx h3yx : ℝ}
    (hB0 : 0 < B) (hG₁0 : 0 ≤ G₁) (hG₂0 : 0 ≤ G₂) (hG₃0 : 0 ≤ G₃) (hM0 : 0 ≤ M)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hFx_B : B ≤ Fx) (hFy_B : B ≤ Fy)
    (hgx : |gx| ≤ G₁) (hlxy : |lxy| ≤ G₁ * r) (hhxy : |hxy| ≤ G₂ * r)
    (h3u_le : |h3u| ≤ G₃ * r ^ 2)
    (h2yx_le : |h2yx| ≤ G₂ * r ^ 2)
    (h3yx_le : |h3yx| ≤ G₃ * r ^ 3)
    (hgrad_rem : |gy - (gx + hxy + (1 / 2 : ℝ) * h3u)| ≤ M * r ^ 3)
    (hF_rem : |Fy - (Fx + lxy + (1 / 2 : ℝ) * h2yx + (1 / 6 : ℝ) * h3yx)| ≤ M * r ^ 4) :
    |gy ^ 2 / Fy - gx ^ 2 / Fx - 2 * (gx * hxy) / Fx + (gx ^ 2 * lxy) / Fx ^ 2| ≤
      (2 * G₁ * ((1 / 2 : ℝ) * G₃ + M) / B +
        G₁ ^ 2 * ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B ^ 2 +
        (G₂ + (1 / 2 : ℝ) * G₃ + M +
          G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 / B) * r ^ 2 := by
  have hFx_pos : 0 < Fx := hB0.trans_le hFx_B
  have hFy_pos : 0 < Fy := hB0.trans_le hFy_B
  have hFx_ne : Fx ≠ 0 := hFx_pos.ne'
  have hFy_ne : Fy ≠ 0 := hFy_pos.ne'
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_le : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
  have hr3_le2 : r ^ 3 ≤ r ^ 2 := by nlinarith only [hr0, hr1, hr2_0]
  have hr4_le2 : r ^ 4 ≤ r ^ 2 := by nlinarith only [hr0, hr1, hr2_0, hr3_le2]
  have hgx2 : |gx| ^ 2 ≤ G₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hgx 2
  have hFx2 : B ^ 2 ≤ Fx ^ 2 := pow_le_pow_left₀ hB0.le hFx_B 2
  have hdgrad1 : |gy - gx - hxy| ≤ ((1 / 2 : ℝ) * G₃ + M) * r ^ 2 := by
    have heq : gy - gx - hxy =
        (gy - (gx + hxy + (1 / 2 : ℝ) * h3u)) + (1 / 2 : ℝ) * h3u := by ring
    have htri := abs_add_le (gy - (gx + hxy + (1 / 2 : ℝ) * h3u)) ((1 / 2 : ℝ) * h3u)
    rw [← heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
    nlinarith only [htri, hgrad_rem, h3u_le, hM0, hr3_le2]
  have hdF1 : |Fy - Fx - lxy| ≤ ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) * r ^ 2 := by
    have heq : Fy - Fx - lxy =
        (Fy - (Fx + lxy + (1 / 2 : ℝ) * h2yx + (1 / 6 : ℝ) * h3yx)) +
        ((1 / 2 : ℝ) * h2yx + (1 / 6 : ℝ) * h3yx) := by ring
    have htri1 := abs_add_le (Fy - (Fx + lxy + (1 / 2 : ℝ) * h2yx + (1 / 6 : ℝ) * h3yx))
      ((1 / 2 : ℝ) * h2yx + (1 / 6 : ℝ) * h3yx)
    have htri2 := abs_add_le ((1 / 2 : ℝ) * h2yx) ((1 / 6 : ℝ) * h3yx)
    rw [← heq] at htri1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)] at htri2
    nlinarith only [htri1, htri2, hF_rem, h2yx_le, h3yx_le, hM0, hG₃0, hr3_le2, hr4_le2]
  have hdg0 : |gy - gx| ≤ (G₂ + (1 / 2 : ℝ) * G₃ + M) * r := by
    have heq : gy - gx = hxy + (gy - gx - hxy) := by ring
    have htri := abs_add_le hxy (gy - gx - hxy)
    rw [← heq] at htri
    nlinarith only [htri, hhxy, hdgrad1, hr2_le, hG₃0, hM0]
  have hdF0 : |Fy - Fx| ≤ (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) * r := by
    have heq : Fy - Fx = lxy + (Fy - Fx - lxy) := by ring
    have htri := abs_add_le lxy (Fy - Fx - lxy)
    rw [← heq] at htri
    nlinarith only [htri, hlxy, hdF1, hr2_le, hG₂0, hG₃0, hM0]
  have hid : gy ^ 2 / Fy - gx ^ 2 / Fx - 2 * (gx * hxy) / Fx + (gx ^ 2 * lxy) / Fx ^ 2 =
      2 * gx * (gy - gx - hxy) / Fx - gx ^ 2 * (Fy - Fx - lxy) / Fx ^ 2 +
      (gy - gx - gx * (Fy - Fx) / Fx) ^ 2 / Fy := by
    field_simp [hFx_ne, hFy_ne]
    ring
  have ht1 : |2 * gx * (gy - gx - hxy) / Fx| ≤
      (2 * G₁ * ((1 / 2 : ℝ) * G₃ + M) / B) * r ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hFx_pos]
    have hnum : 2 * |gx| * |gy - gx - hxy| ≤ 2 * G₁ * (((1 / 2 : ℝ) * G₃ + M) * r ^ 2) := by
      have hm := mul_le_mul hgx hdgrad1 (abs_nonneg _) hG₁0
      linarith only [hm]
    calc 2 * |gx| * |gy - gx - hxy| / Fx
        ≤ (2 * G₁ * (((1 / 2 : ℝ) * G₃ + M) * r ^ 2)) / B :=
          div_le_div₀ (by positivity) hnum hB0 hFx_B
      _ = (2 * G₁ * ((1 / 2 : ℝ) * G₃ + M) / B) * r ^ 2 := by ring
  have ht2 : |gx ^ 2 * (Fy - Fx - lxy) / Fx ^ 2| ≤
      (G₁ ^ 2 * ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B ^ 2) * r ^ 2 := by
    rw [abs_div, abs_mul, abs_sq, abs_sq, ← sq_abs]
    have hnum : |gx| ^ 2 * |Fy - Fx - lxy| ≤
        G₁ ^ 2 * (((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) * r ^ 2) :=
      mul_le_mul hgx2 hdF1 (abs_nonneg _) (by positivity)
    calc |gx| ^ 2 * |Fy - Fx - lxy| / Fx ^ 2
        ≤ (G₁ ^ 2 * (((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) * r ^ 2)) / B ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hB0) hFx2
      _ = (G₁ ^ 2 * ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B ^ 2) * r ^ 2 := by ring
  have ht3 : |(gy - gx - gx * (Fy - Fx) / Fx) ^ 2 / Fy| ≤
      ((G₂ + (1 / 2 : ℝ) * G₃ + M +
        G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 / B) * r ^ 2 := by
    rw [abs_div, abs_sq, abs_of_pos hFy_pos, ← sq_abs]
    have hbase : |gy - gx - gx * (Fy - Fx) / Fx| ≤
        (G₂ + (1 / 2 : ℝ) * G₃ + M +
          G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) * r := by
      have htri := abs_sub (gy - gx) (gx * (Fy - Fx) / Fx)
      rw [abs_div, abs_mul, abs_of_pos hFx_pos] at htri
      have hquot : |gx| * |Fy - Fx| / Fx ≤
          (G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) * r := by
        have hnum : |gx| * |Fy - Fx| ≤
            G₁ * ((G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) * r) :=
          mul_le_mul hgx hdF0 (abs_nonneg _) hG₁0
        calc |gx| * |Fy - Fx| / Fx
            ≤ (G₁ * ((G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) * r)) / B :=
              div_le_div₀ (by positivity) hnum hB0 hFx_B
          _ = (G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) * r := by ring
      linarith only [htri, hdg0, hquot]
    have hsq : |gy - gx - gx * (Fy - Fx) / Fx| ^ 2 ≤
        (G₂ + (1 / 2 : ℝ) * G₃ + M +
          G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 * r ^ 2 := by
      calc |gy - gx - gx * (Fy - Fx) / Fx| ^ 2
          ≤ ((G₂ + (1 / 2 : ℝ) * G₃ + M +
              G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) * r) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbase 2
        _ = (G₂ + (1 / 2 : ℝ) * G₃ + M +
              G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 * r ^ 2 := by ring
    calc |gy - gx - gx * (Fy - Fx) / Fx| ^ 2 / Fy
        ≤ ((G₂ + (1 / 2 : ℝ) * G₃ + M +
            G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 * r ^ 2) / B :=
          div_le_div₀ (by positivity) hsq hB0 hFy_B
      _ = ((G₂ + (1 / 2 : ℝ) * G₃ + M +
            G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 / B) * r ^ 2 := by
          ring
  rw [hid]
  calc |2 * gx * (gy - gx - hxy) / Fx - gx ^ 2 * (Fy - Fx - lxy) / Fx ^ 2 +
        (gy - gx - gx * (Fy - Fx) / Fx) ^ 2 / Fy|
      ≤ |2 * gx * (gy - gx - hxy) / Fx| + |gx ^ 2 * (Fy - Fx - lxy) / Fx ^ 2| +
          |(gy - gx - gx * (Fy - Fx) / Fx) ^ 2 / Fy| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (2 * G₁ * ((1 / 2 : ℝ) * G₃ + M) / B) * r ^ 2 +
          (G₁ ^ 2 * ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B ^ 2) * r ^ 2 +
          ((G₂ + (1 / 2 : ℝ) * G₃ + M +
            G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 / B) * r ^ 2 :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = (2 * G₁ * ((1 / 2 : ℝ) * G₃ + M) / B +
          G₁ ^ 2 * ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B ^ 2 +
          (G₂ + (1 / 2 : ℝ) * G₃ + M +
            G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 / B) * r ^ 2 := by
        ring

private lemma ratio_grad_bound_far_real
    {B G₁ G₂ G₃ M r Fx Fy gx gy hxy lxy h3u : ℝ}
    (hB0 : 0 < B) (hG₁0 : 0 ≤ G₁) (hG₂0 : 0 ≤ G₂) (hG₃0 : 0 ≤ G₃) (hM0 : 0 ≤ M)
    (hr_ge1 : 1 ≤ r) (hFx_B : B ≤ Fx) (hFy_B : B ≤ Fy)
    (hgx : |gx| ≤ G₁) (hlxy : |lxy| ≤ G₁ * r) (hhxy : |hxy| ≤ G₂ * r)
    (h3u_le : |h3u| ≤ G₃ * r ^ 2)
    (hgrad_rem : |gy - (gx + hxy + (1 / 2 : ℝ) * h3u)| ≤ M * r ^ 3)
    (hgy_step : r⁻¹ * |gy| ≤
      (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * Fy) :
    |gy ^ 2 / Fy - gx ^ 2 / Fx - 2 * (gx * hxy) / Fx + (gx ^ 2 * lxy) / Fx ^ 2| ≤
      ((G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) *
          (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) +
        G₁ ^ 2 / B + 2 * G₁ * G₂ / B + G₁ ^ 3 / B ^ 2) * r ^ 4 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hr0 : 0 ≤ r := hr_pos.le
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr_le3 : r ≤ r ^ 3 := by nlinarith only [hr_ge1, hr2_0]
  have hr2_le3 : r ^ 2 ≤ r ^ 3 := by nlinarith only [hr_ge1, hr2_0]
  have hr_le4 : r ≤ r ^ 4 := by nlinarith only [hr_ge1, hr2_0, hr_le3]
  have hr3_ge1 : 1 ≤ r ^ 3 := hr_ge1.trans hr_le3
  have hr4_ge1 : 1 ≤ r ^ 4 := hr_ge1.trans hr_le4
  have hFx_pos : 0 < Fx := hB0.trans_le hFx_B
  have hFy_pos : 0 < Fy := hB0.trans_le hFy_B
  have hgx2 : |gx| ^ 2 ≤ G₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hgx 2
  have hFx2 : B ^ 2 ≤ Fx ^ 2 := pow_le_pow_left₀ hB0.le hFx_B 2
  have hgy_far : |gy| ≤ (G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) * r ^ 3 := by
    have heq : gy = (gx + hxy + (1 / 2 : ℝ) * h3u) +
        (gy - (gx + hxy + (1 / 2 : ℝ) * h3u)) := by ring
    have htri1 := abs_add_le (gx + hxy + (1 / 2 : ℝ) * h3u)
      (gy - (gx + hxy + (1 / 2 : ℝ) * h3u))
    have htri2 := abs_add_le (gx + hxy) ((1 / 2 : ℝ) * h3u)
    have htri3 := abs_add_le gx hxy
    rw [← heq] at htri1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri2
    nlinarith only [htri1, htri2, htri3, hgx, hhxy, h3u_le, hgrad_rem,
      hG₁0, hG₂0, hG₃0, hr3_ge1, hr_le3, hr2_le3]
  have hgy_sq_Fy : gy ^ 2 / Fy ≤
      (G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) *
        (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * r ^ 4 := by
    have hgy_div : |gy| / Fy ≤
        (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * r := by
      rw [div_le_iff₀ hFy_pos]
      have hm := mul_le_mul_of_nonneg_left hgy_step hr0
      calc |gy| = (r * r⁻¹) * |gy| := by rw [mul_inv_cancel₀ hr_ne, one_mul]
        _ = r * (r⁻¹ * |gy|) := by ring
        _ ≤ r * ((1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * Fy) := hm
        _ = (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * r * Fy := by
          ring
    rw [← sq_abs, sq, mul_div_assoc]
    calc |gy| * (|gy| / Fy)
        ≤ ((G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) * r ^ 3) *
            ((1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * r) :=
          mul_le_mul hgy_far hgy_div (by positivity) (by positivity)
      _ = (G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) *
            (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * r ^ 4 := by
          ring
  have hfar1 : |gx ^ 2 / Fx| ≤ (G₁ ^ 2 / B) * r ^ 4 := by
    rw [abs_div, abs_sq, abs_of_pos hFx_pos, ← sq_abs]
    have h1 : |gx| ^ 2 / Fx ≤ G₁ ^ 2 / B :=
      div_le_div₀ (by positivity) hgx2 hB0 hFx_B
    have h2 : 0 ≤ G₁ ^ 2 / B := by positivity
    nlinarith only [h1, hr4_ge1, h2]
  have hfar2 : |2 * (gx * hxy) / Fx| ≤ (2 * G₁ * G₂ / B) * r ^ 4 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hFx_pos]
    have hnum : 2 * (|gx| * |hxy|) ≤ 2 * G₁ * G₂ * r ^ 4 := by
      have hm := mul_le_mul hgx hhxy (abs_nonneg _) hG₁0
      have h2 : 0 ≤ G₁ * G₂ := by positivity
      nlinarith only [hm, hr_le4, h2]
    calc 2 * (|gx| * |hxy|) / Fx
        ≤ (2 * G₁ * G₂ * r ^ 4) / B :=
          div_le_div₀ (by positivity) hnum hB0 hFx_B
      _ = (2 * G₁ * G₂ / B) * r ^ 4 := by ring
  have hfar3 : |(gx ^ 2 * lxy) / Fx ^ 2| ≤ (G₁ ^ 3 / B ^ 2) * r ^ 4 := by
    rw [abs_div, abs_mul, abs_sq, abs_sq, ← sq_abs]
    have hnum : |gx| ^ 2 * |lxy| ≤ G₁ ^ 3 * r ^ 4 := by
      have hm := mul_le_mul hgx2 hlxy (abs_nonneg _) (by positivity)
      have h2 : 0 ≤ G₁ ^ 3 := by positivity
      nlinarith only [hm, hr_le4, h2]
    calc |gx| ^ 2 * |lxy| / Fx ^ 2
        ≤ (G₁ ^ 3 * r ^ 4) / B ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hB0) hFx2
      _ = (G₁ ^ 3 / B ^ 2) * r ^ 4 := by ring
  have htri_far : |gy ^ 2 / Fy - gx ^ 2 / Fx - 2 * (gx * hxy) / Fx + (gx ^ 2 * lxy) / Fx ^ 2| ≤
      gy ^ 2 / Fy + |gx ^ 2 / Fx| + |2 * (gx * hxy) / Fx| + |(gx ^ 2 * lxy) / Fx ^ 2| := by
    have h1 := abs_add_le
      (gy ^ 2 / Fy - gx ^ 2 / Fx - 2 * (gx * hxy) / Fx)
      ((gx ^ 2 * lxy) / Fx ^ 2)
    have h2 := abs_sub (gy ^ 2 / Fy - gx ^ 2 / Fx) (2 * (gx * hxy) / Fx)
    have h3 := abs_sub (gy ^ 2 / Fy) (gx ^ 2 / Fx)
    have h4 : |gy ^ 2 / Fy| = gy ^ 2 / Fy :=
      abs_of_nonneg (div_nonneg (sq_nonneg _) hFy_pos.le)
    linarith only [h1, h2, h3, h4]
  calc |gy ^ 2 / Fy - gx ^ 2 / Fx - 2 * (gx * hxy) / Fx + (gx ^ 2 * lxy) / Fx ^ 2|
      ≤ gy ^ 2 / Fy + |gx ^ 2 / Fx| + |2 * (gx * hxy) / Fx| + |(gx ^ 2 * lxy) / Fx ^ 2| :=
        htri_far
    _ ≤ ((G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) *
          (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * r ^ 4) +
        (G₁ ^ 2 / B) * r ^ 4 + (2 * G₁ * G₂ / B) * r ^ 4 + (G₁ ^ 3 / B ^ 2) * r ^ 4 :=
        add_le_add (add_le_add (add_le_add hgy_sq_Fy hfar1) hfar2) hfar3
    _ = ((G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) *
          (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) +
        G₁ ^ 2 / B + 2 * G₁ * G₂ / B + G₁ ^ 3 / B ^ 2) * r ^ 4 := by ring

private lemma step_bound_far_real
    {B G₂ G₃ M r Fy gy h2x h3x_yx h2y h3x_u h3y : ℝ}
    (hB0 : 0 < B) (hG₂0 : 0 ≤ G₂) (hG₃0 : 0 ≤ G₃) (hM0 : 0 ≤ M)
    (hr_ge1 : 1 ≤ r) (hFy_B : B ≤ Fy)
    (h2x_le : |h2x| ≤ G₂) (h3x_yx_le : |h3x_yx| ≤ G₃ * r)
    (h2_rem : |h2y - (h2x + h3x_yx)| ≤ M * r ^ 2)
    (h3x_u_le : |h3x_u| ≤ G₃) (h3_rem : |h3y - h3x_u| ≤ M * r)
    (hstep_pos : -(r⁻¹ * gy + (1 / 2 : ℝ) * (r⁻¹ ^ 2 * h2y) +
      (1 / 6 : ℝ) * (r⁻¹ ^ 3 * h3y)) ≤ Fy + M * r⁻¹ ^ 4)
    (hstep_neg : -((-r⁻¹) * gy + (1 / 2 : ℝ) * ((-r⁻¹) ^ 2 * h2y) +
      (1 / 6 : ℝ) * ((-r⁻¹) ^ 3 * h3y)) ≤ Fy + M * r⁻¹ ^ 4) :
    r⁻¹ * |gy| ≤
      (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * Fy := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr_le2 : r ≤ r ^ 2 := by nlinarith only [hr_ge1]
  have hr_le3 : r ≤ r ^ 3 := by nlinarith only [hr_ge1, hr2_0]
  have hr2_ge1 : 1 ≤ r ^ 2 := hr_ge1.trans hr_le2
  have hr3_ge1 : 1 ≤ r ^ 3 := hr_ge1.trans hr_le3
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
  have hhess_y : |h2y| ≤ (G₂ + G₃ + M) * r ^ 2 := by
    have heq : h2y = (h2x + h3x_yx) + (h2y - (h2x + h3x_yx)) := by ring
    have htri1 := abs_add_le (h2x + h3x_yx) (h2y - (h2x + h3x_yx))
    have htri2 := abs_add_le h2x h3x_yx
    rw [← heq] at htri1
    nlinarith only [htri1, htri2, h2x_le, h3x_yx_le, h2_rem, hG₂0, hG₃0, hr2_ge1, hr_le2]
  have hthird_y : |h3y| ≤ (G₃ + M) * r ^ 3 := by
    have heq : h3y = h3x_u + (h3y - h3x_u) := by ring
    have htri := abs_add_le h3x_u (h3y - h3x_u)
    rw [← heq] at htri
    nlinarith only [htri, h3x_u_le, h3_rem, hG₃0, hM0, hr3_ge1, hr_le3]
  have hquad_bound : |(1 / 2 : ℝ) * (r⁻¹ ^ 2 * h2y)| ≤ (1 / 2 : ℝ) * (G₂ + G₃ + M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg r⁻¹), inv_pow, ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_left hhess_y
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (r ^ 2)⁻¹)
    calc (1 / 2 : ℝ) * (r ^ 2)⁻¹ * |h2y|
        ≤ (1 / 2 : ℝ) * (r ^ 2)⁻¹ * ((G₂ + G₃ + M) * r ^ 2) := hm
      _ = (1 / 2 : ℝ) * (G₂ + G₃ + M) * ((r ^ 2)⁻¹ * r ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (G₂ + G₃ + M) := by rw [inv_mul_cancel₀ hr2_ne, mul_one]
  have hcub_bound : |(1 / 6 : ℝ) * (r⁻¹ ^ 3 * h3y)| ≤ (1 / 6 : ℝ) * (G₃ + M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
      abs_pow, abs_of_pos (inv_pos.mpr hr_pos), inv_pow, ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_left hthird_y
      (by positivity : 0 ≤ (1 / 6 : ℝ) * (r ^ 3)⁻¹)
    calc (1 / 6 : ℝ) * (r ^ 3)⁻¹ * |h3y|
        ≤ (1 / 6 : ℝ) * (r ^ 3)⁻¹ * ((G₃ + M) * r ^ 3) := hm
      _ = (1 / 6 : ℝ) * (G₃ + M) * ((r ^ 3)⁻¹ * r ^ 3) := by ring
      _ = (1 / 6 : ℝ) * (G₃ + M) := by rw [inv_mul_cancel₀ hr3_ne, mul_one]
  have hrem_s : M * r⁻¹ ^ 4 ≤ M := by
    have hinv_le1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge1
    have hinv4_le1 : r⁻¹ ^ 4 ≤ 1 := by
      calc r⁻¹ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (by positivity) hinv_le1 4
        _ = 1 := one_pow 4
    nlinarith only [hM0, hinv4_le1]
  have hp := hstep_pos
  have hn := hstep_neg
  have hneg_sq : (-r⁻¹) ^ 2 = r⁻¹ ^ 2 := neg_sq r⁻¹
  have hneg_cub : (-r⁻¹) ^ 3 * h3y = -(r⁻¹ ^ 3 * h3y) := by ring
  rw [hneg_sq, hneg_cub] at hn
  have hq2 := (abs_le.mp hquad_bound).2
  have hc1 := (abs_le.mp hcub_bound).1
  have hc2 := (abs_le.mp hcub_bound).2
  have habs_gy : r⁻¹ * |gy| ≤
      Fy + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) := by
    rcases le_total 0 gy with hgy0 | hgy0
    · rw [abs_of_nonneg hgy0]
      linarith only [hn, hq2, hc1, hrem_s]
    · rw [abs_of_nonpos hgy0]
      linarith only [hp, hq2, hc2, hrem_s]
  have hKstep_Fy : ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) ≤
      (((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) * Fy := by
    have hm := mul_le_mul_of_nonneg_left hFy_B
      (by positivity : 0 ≤ ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B)
    rwa [div_mul_cancel₀ _ hB0.ne'] at hm
  linarith only [habs_gy, hKstep_Fy]

/-- First-order Taylor expansion bound for the quadratic form of the auxiliary scaling matrix
$A(\mathbf{y}) = \nabla^2 F(\mathbf{y}) +
\frac{2 \nabla F(\mathbf{y}) \nabla F(\mathbf{y})^T}{F(\mathbf{y})}$ around $\mathbf{x}$ under
`HasBoundedFourthDeriv F` and `HasPositiveLowerBound F`. -/
theorem taylor_quadForm_scalingMatrixA_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (hpos : HasPositiveLowerBound F)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y v : EuclideanSpace ℝ (Fin d),
      |quadForm (scalingMatrixA F y) v -
        quadForm (scalingMatrixA F x) v -
        thirdForm (scalingTensorB F x) v v (y - x)| ≤
        C * ‖v‖ ^ 2 * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB0, hB⟩
  rcases (hasBoundedFourthDeriv_iff F).mp hF with ⟨hFcont, M, hM0, hM⟩
  obtain ⟨G₁, hG₁0, hG₁_def⟩ : ∃ G₁ : ℝ, 0 ≤ G₁ ∧ G₁ = ‖gradVec F x‖ :=
    ⟨‖gradVec F x‖, norm_nonneg _, rfl⟩
  obtain ⟨G₂, hG₂0, hG₂_def⟩ : ∃ G₂ : ℝ, 0 ≤ G₂ ∧ G₂ = ‖iteratedFDeriv ℝ 2 F x‖ :=
    ⟨‖iteratedFDeriv ℝ 2 F x‖, norm_nonneg _, rfl⟩
  obtain ⟨G₃, hG₃0, hG₃_def⟩ : ∃ G₃ : ℝ, 0 ≤ G₃ ∧ G₃ = ‖iteratedFDeriv ℝ 3 F x‖ :=
    ⟨‖iteratedFDeriv ℝ 3 F x‖, norm_nonneg _, rfl⟩
  obtain ⟨C_near, hC_near0, hC_near_def⟩ :
      ∃ K : ℝ, 0 ≤ K ∧ K = 2 * G₁ * ((1 / 2 : ℝ) * G₃ + M) / B +
        G₁ ^ 2 * ((1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B ^ 2 +
        (G₂ + (1 / 2 : ℝ) * G₃ + M +
          G₁ * (G₁ + (1 / 2 : ℝ) * G₂ + (1 / 6 : ℝ) * G₃ + M) / B) ^ 2 / B :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_far, hC_far0, hC_far_def⟩ :
      ∃ K : ℝ, 0 ≤ K ∧ K = (G₁ + G₂ + (1 / 2 : ℝ) * G₃ + M) *
          (1 + ((1 / 2 : ℝ) * (G₂ + G₃ + M) + (1 / 6 : ℝ) * (G₃ + M) + M) / B) +
        G₁ ^ 2 / B + 2 * G₁ * G₂ / B + G₁ ^ 3 / B ^ 2 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨M + 2 * (C_near + C_far), by positivity, fun y v ↦ ?_⟩
  by_cases hv0 : ‖v‖ = 0
  · have hv : v = 0 := norm_eq_zero.mp hv0
    simp [hv, quadForm_zero, thirdForm_def]
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  obtain ⟨u, hu_norm, hv_eq⟩ : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ v = ‖v‖ • u := by
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv0]
    · rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]
  rw [hv_eq, quadForm_smul, quadForm_smul, thirdForm_smul_12]
  have hfactor : ‖v‖ ^ 2 * quadForm (scalingMatrixA F y) u -
      ‖v‖ ^ 2 * quadForm (scalingMatrixA F x) u -
      ‖v‖ ^ 2 * thirdForm (scalingTensorB F x) u u (y - x) =
      ‖v‖ ^ 2 * (quadForm (scalingMatrixA F y) u -
        quadForm (scalingMatrixA F x) u -
        thirdForm (scalingTensorB F x) u u (y - x)) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), ← hv_eq]
  suffices hunit : |quadForm (scalingMatrixA F y) u -
      quadForm (scalingMatrixA F x) u -
      thirdForm (scalingTensorB F x) u u (y - x)| ≤
      (M + 2 * (C_near + C_far)) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) by
    calc ‖v‖ ^ 2 * |quadForm (scalingMatrixA F y) u -
          quadForm (scalingMatrixA F x) u -
          thirdForm (scalingTensorB F x) u u (y - x)|
        ≤ ‖v‖ ^ 2 * ((M + 2 * (C_near + C_far)) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖v‖)
      _ = (M + 2 * (C_near + C_far)) * ‖v‖ ^ 2 * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) := by ring
  have hsplit : quadForm (scalingMatrixA F y) u -
      quadForm (scalingMatrixA F x) u -
      thirdForm (scalingTensorB F x) u u (y - x) =
      (quadForm (hessianMatrix F y) u -
        quadForm (hessianMatrix F x) u -
        thirdForm (thirdDerivTensor F x) u u (y - x)) +
      2 * (⟪gradVec F y, u⟫_ℝ ^ 2 / F y - ⟪gradVec F x, u⟫_ℝ ^ 2 / F x -
        2 * (⟪gradVec F x, u⟫_ℝ * iteratedFDeriv ℝ 2 F x ![u, y - x]) / F x +
        (⟪gradVec F x, u⟫_ℝ ^ 2 * ⟪gradVec F x, y - x⟫_ℝ) / (F x) ^ 2) := by
    rw [quadForm_scalingMatrixA_eq, quadForm_scalingMatrixA_eq, thirdForm_scalingTensorB_eq]
    ring
  have hD_hess : |quadForm (hessianMatrix F y) u -
      quadForm (hessianMatrix F x) u -
      thirdForm (thirdDerivTensor F x) u u (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
    have h := taylor_step_two_line hFcont hM x y u u (right_mem_Icc.mpr zero_le_one)
    have hsymm : iteratedFDeriv ℝ 3 F x ![y - x, u, u] =
        iteratedFDeriv ℝ 3 F x ![u, u, y - x] := by
      rw [iteratedFDeriv_three_symm_12 hF, iteratedFDeriv_three_symm_23 hF]
    rw [one_smul, add_sub_cancel, one_mul, hsymm,
      ← quadForm_hessianMatrix_eq_iteratedFDeriv,
      ← quadForm_hessianMatrix_eq_iteratedFDeriv,
      ← thirdForm_thirdDerivTensor_eq_iteratedFDeriv,
      ← sub_sub, hu_norm, mul_one, mul_one, Real.norm_eq_abs] at h
    exact h
  have hgx_le : |⟪gradVec F x, u⟫_ℝ| ≤ G₁ := by
    simpa [hG₁_def, hu_norm] using abs_real_inner_le_norm (gradVec F x) u
  have hlxy_le : |⟪gradVec F x, y - x⟫_ℝ| ≤ G₁ * ‖y - x‖ := by
    simpa [hG₁_def] using abs_real_inner_le_norm (gradVec F x) (y - x)
  have hhxy_le : |iteratedFDeriv ℝ 2 F x ![u, y - x]| ≤ G₂ * ‖y - x‖ := by
    have h := norm_iteratedFDeriv_two_apply_le F x u (y - x)
    simpa [hG₂_def, hu_norm] using h
  have h3_u : |iteratedFDeriv ℝ 3 F x ![y - x, y - x, u]| ≤ G₃ * ‖y - x‖ ^ 2 := by
    have h := norm_iteratedFDeriv_three_apply_le F x (y - x) (y - x) u
    rw [hu_norm, mul_one, ← hG₃_def] at h
    calc |iteratedFDeriv ℝ 3 F x ![y - x, y - x, u]|
        ≤ G₃ * ‖y - x‖ * ‖y - x‖ := h
      _ = G₃ * ‖y - x‖ ^ 2 := by ring
  have hgrad_rem : |⟪gradVec F y, u⟫_ℝ - (⟪gradVec F x, u⟫_ℝ +
      iteratedFDeriv ℝ 2 F x ![u, y - x] +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, u])| ≤ M * ‖y - x‖ ^ 3 := by
    have h1 := taylor_step_one_line hFcont hM x y u (right_mem_Icc.mpr zero_le_one)
    have hsymm2 := iteratedFDeriv_two_symm hF x (y - x) u
    rw [one_smul, add_sub_cancel, one_mul, one_pow,
      iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      ← inner_gradVec_eq_fderiv, ← inner_gradVec_eq_fderiv,
      hsymm2, hu_norm, mul_one, Real.norm_eq_abs] at h1
    exact h1
  have hr2_0 : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg ‖y - x‖
  have hr4_0 : 0 ≤ ‖y - x‖ ^ 4 := by positivity
  have hD_grad : |⟪gradVec F y, u⟫_ℝ ^ 2 / F y - ⟪gradVec F x, u⟫_ℝ ^ 2 / F x -
      2 * (⟪gradVec F x, u⟫_ℝ * iteratedFDeriv ℝ 2 F x ![u, y - x]) / F x +
      (⟪gradVec F x, u⟫_ℝ ^ 2 * ⟪gradVec F x, y - x⟫_ℝ) / (F x) ^ 2| ≤
      (C_near + C_far) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) := by
    by_cases hr1 : ‖y - x‖ ≤ 1
    · have h2_yx : |iteratedFDeriv ℝ 2 F x ![y - x, y - x]| ≤ G₂ * ‖y - x‖ ^ 2 := by
        have h := norm_iteratedFDeriv_two_apply_le F x (y - x) (y - x)
        rw [← hG₂_def] at h
        calc |iteratedFDeriv ℝ 2 F x ![y - x, y - x]|
            ≤ G₂ * ‖y - x‖ * ‖y - x‖ := h
          _ = G₂ * ‖y - x‖ ^ 2 := by ring
      have h3_yx : |iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x]| ≤ G₃ * ‖y - x‖ ^ 3 := by
        have h := norm_iteratedFDeriv_three_apply_le F x (y - x) (y - x) (y - x)
        rw [← hG₃_def] at h
        calc |iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x]|
            ≤ G₃ * ‖y - x‖ * ‖y - x‖ * ‖y - x‖ := h
          _ = G₃ * ‖y - x‖ ^ 3 := by ring
      have hF_rem : |F y - (F x + ⟪gradVec F x, y - x⟫_ℝ +
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 F x ![y - x, y - x] +
          (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 F x ![y - x, y - x, y - x])| ≤ M * ‖y - x‖ ^ 4 := by
        have h0 := taylor_step_zero_line hFcont hM x y
        rw [iteratedFDeriv_one_apply, ← inner_gradVec_eq_fderiv, Real.norm_eq_abs] at h0
        exact h0
      have hnear := ratio_grad_bound_near_real hB0 hG₁0 hG₂0 hG₃0 hM0 (norm_nonneg _) hr1
        (hB x) (hB y) hgx_le hlxy_le hhxy_le h3_u h2_yx h3_yx hgrad_rem hF_rem
      rw [← hC_near_def] at hnear
      nlinarith only [hnear, hC_near0, hC_far0, hr2_0, hr4_0]
    · push Not at hr1
      have hr_ge1 : 1 ≤ ‖y - x‖ := hr1.le
      have hr_pos : 0 < ‖y - x‖ := zero_lt_one.trans hr1
      have h2x : |iteratedFDeriv ℝ 2 F x ![u, u]| ≤ G₂ := by
        have h := norm_iteratedFDeriv_two_apply_le F x u u
        simpa [hG₂_def, hu_norm] using h
      have h3x_yx : |iteratedFDeriv ℝ 3 F x ![y - x, u, u]| ≤ G₃ * ‖y - x‖ := by
        have h := norm_iteratedFDeriv_three_apply_le F x (y - x) u u
        simpa [hG₃_def, hu_norm] using h
      have h2_rem := taylor_step_two_line hFcont hM x y u u (right_mem_Icc.mpr zero_le_one)
      rw [one_smul, add_sub_cancel, one_mul, hu_norm, mul_one, mul_one,
        Real.norm_eq_abs] at h2_rem
      have h3x_u : |iteratedFDeriv ℝ 3 F x ![u, u, u]| ≤ G₃ := by
        have h := norm_iteratedFDeriv_three_apply_le F x u u u
        simpa [hG₃_def, hu_norm] using h
      have h3_rem := taylor_step_three_line hFcont hM x y u u u (right_mem_Icc.mpr zero_le_one)
      rw [one_smul, add_sub_cancel, hu_norm, mul_one, mul_one, mul_one,
        Real.norm_eq_abs] at h3_rem
      have hstep_s : ∀ s : ℝ, |s| = ‖y - x‖⁻¹ →
          -(s * ⟪gradVec F y, u⟫_ℝ +
            (1 / 2 : ℝ) * (s ^ 2 * iteratedFDeriv ℝ 2 F y ![u, u]) +
            (1 / 6 : ℝ) * (s ^ 3 * iteratedFDeriv ℝ 3 F y ![u, u, u])) ≤
            F y + M * ‖y - x‖⁻¹ ^ 4 := by
        intro s hs_abs
        have h0 := taylor_step_zero_line hFcont hM y (y + s • u)
        rw [add_sub_cancel_left, iteratedFDeriv_one_apply, ← inner_gradVec_eq_fderiv,
          Matrix.cons_val_zero, real_inner_smul_right, iteratedFDeriv_two_smul_both,
          iteratedFDeriv_three_smul_all, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, hu_norm, mul_one, hs_abs] at h0
        have hFz : 0 ≤ F (y + s • u) := hB0.le.trans (hB (y + s • u))
        have h0_high := (abs_le.mp h0).2
        linarith only [h0_high, hFz]
      have hstep_pos := hstep_s ‖y - x‖⁻¹ (abs_of_pos (inv_pos.mpr hr_pos))
      have hstep_neg := hstep_s (-‖y - x‖⁻¹)
        (by rw [abs_neg, abs_of_pos (inv_pos.mpr hr_pos)])
      have hgy_step := step_bound_far_real hB0 hG₂0 hG₃0 hM0 hr_ge1 (hB y)
        h2x h3x_yx h2_rem h3x_u h3_rem hstep_pos hstep_neg
      have hfar := ratio_grad_bound_far_real hB0 hG₁0 hG₂0 hG₃0 hM0 hr_ge1
        (hB x) (hB y) hgx_le hlxy_le hhxy_le h3_u hgrad_rem hgy_step
      rw [← hC_far_def] at hfar
      nlinarith only [hfar, hC_near0, hC_far0, hr2_0, hr4_0]
  rw [hsplit]
  have htri := abs_add_le
    (quadForm (hessianMatrix F y) u -
      quadForm (hessianMatrix F x) u -
      thirdForm (thirdDerivTensor F x) u u (y - x))
    (2 * (⟪gradVec F y, u⟫_ℝ ^ 2 / F y - ⟪gradVec F x, u⟫_ℝ ^ 2 / F x -
      2 * (⟪gradVec F x, u⟫_ℝ * iteratedFDeriv ℝ 2 F x ![u, y - x]) / F x +
      (⟪gradVec F x, u⟫_ℝ ^ 2 * ⟪gradVec F x, y - x⟫_ℝ) / (F x) ^ 2))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  nlinarith only [htri, hD_hess, hD_grad, hM0, hr2_0, hr4_0]

end Papers.arxiv_2208_07996
