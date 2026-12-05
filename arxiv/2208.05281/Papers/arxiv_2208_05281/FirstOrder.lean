module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05281.Defs

import Papers.arxiv_2208_05281.WeakL2Compactness
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# First-Order Controlled Swarm Sphere Model: Well-Posedness and Optimal Control

Global Carathéodory well-posedness, unit-sphere invariance, and existence of an optimal control
for the controlled first-order swarm sphere (generalized Kuramoto) model from Hui Huang and
Hansol Park, *Optimal consensus control models on the sphere* (`arXiv:2208.05281`, Section 2.2).

## Main declarations

* `Papers.arxiv_2208_05281.firstOrder_existsUnique_global`: global existence, pathwise
  uniqueness, and sphere invariance `‖x_i(t)‖ = 1` for `(2.10)` with `L²` controls.
* `Papers.arxiv_2208_05281.firstOrder_exists_optimal_control`: existence of an optimal
  control-trajectory pair `(u*, x*)` minimizing `(2.11)` over `L²([0, T]; ℝ^d)^N`.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Section 2.2):
  - Eq. `(2.10)`, Eq. `(2.11)`: `firstOrderRHS`,
    `IsFirstOrderSol`, `firstOrderCost`.
  - Theorem 2.3: `firstOrder_existsUnique_global`.
  - Theorem 2.4 (unlabelled theorem following `\label{thmexistence1st}`):
    `firstOrder_exists_optimal_control`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Radial truncation and $L^1$-Carathéodory-Lipschitz estimates -/

section TruncatedFirstOrder

/-- Radial projection onto the closed ball of radius `R`. -/
private noncomputable def truncRad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (v : E) : E :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

private lemma truncRad_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {v : E} (hv : ‖v‖ ≤ R) : truncRad R v = v :=
  ite_eq_left_iff.mpr fun h ↦ absurd hv h

private lemma truncRad_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : truncRad R (0 : E) = 0 :=
  truncRad_of_norm_le (by simpa using hR)

private lemma norm_truncRad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : E) : ‖truncRad R v‖ ≤ R := by
  dsimp only [truncRad]
  split_ifs with hv
  · exact hv
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hR (not_le.mp hv)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']

private lemma norm_truncRad_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x y : E) : ‖truncRad R x - truncRad R y‖ ≤ 2 * ‖x - y‖ := by
  have h1 : ∀ {a b : E}, ‖a‖ ≤ R → R < ‖b‖ → ‖a - (R / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
    have hcoeff : 0 ≤ 1 - R / ‖b‖ := sub_nonneg.mpr ((div_le_one hb_pos).mpr hb.le)
    have hde : a - (R / ‖b‖) • b = (a - b) + (1 - R / ‖b‖) • b := by
      rw [sub_smul, one_smul]; abel
    have hnb : ‖b‖ - R ≤ ‖a - b‖ := by
      calc ‖b‖ - R ≤ ‖b‖ - ‖a‖ := sub_le_sub_left ha ‖b‖
        _ ≤ ‖b - a‖ := norm_sub_norm_le b a
        _ = ‖a - b‖ := norm_sub_rev b a
    calc ‖a - (R / ‖b‖) • b‖
      _ ≤ ‖a - b‖ + ‖(1 - R / ‖b‖) • b‖ := by rw [hde]; exact norm_add_le _ _
      _ = ‖a - b‖ + (1 - R / ‖b‖) * ‖b‖ := by
          rw [norm_smul, Real.norm_of_nonneg hcoeff]
      _ = ‖a - b‖ + (‖b‖ - R) := by
          have : (1 - R / ‖b‖) * ‖b‖ = ‖b‖ - R := by
            rw [sub_mul, one_mul, div_mul_cancel₀ R hb_pos.ne']
          rw [this]
      _ ≤ 2 * ‖a - b‖ := by linarith
  dsimp only [truncRad]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · exact h1 hx (not_le.mp hy)
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact h1 hy (not_le.mp hx)
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp hx)
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR (not_le.mp hy)
    have hde : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by
      have hsc : R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
        field_simp [hx_pos.ne', hy_pos.ne']
      calc (R / ‖x‖) • x - (R / ‖y‖) • y
        _ = (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
            rw [smul_sub, sub_smul]; abel
        _ = (R / ‖x‖) • (x - y) + (R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by rw [hsc]
    have hrx : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (not_le.mp hx).le
    have hcancel_y : |R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)| * ‖y‖ =
        (R / ‖x‖) * |‖y‖ - ‖x‖| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hR, abs_of_pos hx_pos, abs_of_pos hy_pos]
      field_simp [hx_pos.ne', hy_pos.ne']
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ := by
          rw [hde]; exact norm_add_le _ _
      _ = (R / ‖x‖) * ‖x - y‖ + |R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)| * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
            norm_smul, Real.norm_eq_abs]
      _ = (R / ‖x‖) * ‖x - y‖ + (R / ‖x‖) * |‖y‖ - ‖x‖| := by rw [hcancel_y]
      _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ := by
          gcongr
          calc |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
            _ = ‖x - y‖ := norm_sub_rev y x
      _ = 2 * ‖x - y‖ := by ring

/-- Radially truncated first-order right-hand side with truncation radius `2`. -/
private noncomputable def firstOrderTruncRHS {N d : ℕ} (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  let y : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ truncRad 2 (x j)
  (κ / N) • ∑ k : Fin N, (y k - ⟪y i, y k⟫_ℝ • y i) + (u i t - ⟪u i t, y i⟫_ℝ • y i)

private lemma firstOrderTruncRHS_eq_of_norm_le_two {N d : ℕ} (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ‖x i‖ ≤ 2) :
    firstOrderTruncRHS κ u t x = firstOrderRHS κ u t x := by
  ext1 i
  dsimp only [firstOrderTruncRHS]
  rw [firstOrderRHS_apply]
  have hy : ∀ j : Fin N, truncRad 2 (x j) = x j := fun j ↦ truncRad_of_norm_le (hx j)
  simp only [hy]

private lemma norm_firstOrderTruncRHS_sub_le {N d : ℕ} (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x x' : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖firstOrderTruncRHS κ u t x - firstOrderTruncRHS κ u t x'‖ ≤
      (26 * |κ| + 8 * ∑ j : Fin N, ‖u j t‖) * ‖x - x'‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let y : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ truncRad 2 (x j)
  let y' : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ truncRad 2 (x' j)
  have hy_bdd : ∀ j : Fin N, ‖y j‖ ≤ 2 := fun j ↦ norm_truncRad_le (by norm_num) (x j)
  have hy'_bdd : ∀ j : Fin N, ‖y' j‖ ≤ 2 := fun j ↦ norm_truncRad_le (by norm_num) (x' j)
  have hy_diff : ∀ j : Fin N, ‖y j - y' j‖ ≤ 2 * ‖x - x'‖ := fun j ↦
    calc ‖y j - y' j‖ ≤ 2 * ‖x j - x' j‖ := norm_truncRad_sub_le (by norm_num) (x j) (x' j)
      _ ≤ 2 * ‖x - x'‖ := by gcongr; exact norm_le_pi_norm (x - x') j
  have hproj_diff : ∀ (w : EuclideanSpace ℝ (Fin d)) (j : Fin N),
      ‖⟪w, y j⟫_ℝ • y j - ⟪w, y' j⟫_ℝ • y' j‖ ≤ 8 * ‖w‖ * ‖x - x'‖ := by
    intro w j
    have hde : ⟪w, y j⟫_ℝ • y j - ⟪w, y' j⟫_ℝ • y' j =
        ⟪w, y j - y' j⟫_ℝ • y j + ⟪w, y' j⟫_ℝ • (y j - y' j) := by
      rw [inner_sub_right, sub_smul, smul_sub]; abel
    calc ‖⟪w, y j⟫_ℝ • y j - ⟪w, y' j⟫_ℝ • y' j‖
      _ ≤ ‖⟪w, y j - y' j⟫_ℝ • y j‖ + ‖⟪w, y' j⟫_ℝ • (y j - y' j)‖ := by
          rw [hde]; exact norm_add_le _ _
      _ = |⟪w, y j - y' j⟫_ℝ| * ‖y j‖ + |⟪w, y' j⟫_ℝ| * ‖y j - y' j‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖w‖ * ‖y j - y' j‖) * 2 + (‖w‖ * 2) * ‖y j - y' j‖ := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact hy_bdd j
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hy'_bdd j) (norm_nonneg w))
      _ = 4 * ‖w‖ * ‖y j - y' j‖ := by ring
      _ ≤ 4 * ‖w‖ * (2 * ‖x - x'‖) := by gcongr; exact hy_diff j
      _ = 8 * ‖w‖ * ‖x - x'‖ := by ring
  have hpair_diff : ∀ k : Fin N,
      ‖⟪y i, y k⟫_ℝ • y i - ⟪y' i, y' k⟫_ℝ • y' i‖ ≤ 24 * ‖x - x'‖ := by
    intro k
    have hde : ⟪y i, y k⟫_ℝ • y i - ⟪y' i, y' k⟫_ℝ • y' i =
        ⟪y i - y' i, y k⟫_ℝ • y i + ⟪y' i, y k - y' k⟫_ℝ • y i +
          ⟪y' i, y' k⟫_ℝ • (y i - y' i) := by
      rw [inner_sub_left, inner_sub_right, sub_smul, sub_smul, smul_sub]; abel
    have h1 : ‖⟪y i - y' i, y k⟫_ℝ • y i‖ ≤ 8 * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪y i - y' i, y k⟫_ℝ| * ‖y i‖
        _ ≤ (‖y i - y' i‖ * ‖y k‖) * ‖y i‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ((2 * ‖x - x'‖) * 2) * 2 := by
            gcongr
            · exact hy_diff i
            · exact hy_bdd k
            · exact hy_bdd i
        _ = 8 * ‖x - x'‖ := by ring
    have h2 : ‖⟪y' i, y k - y' k⟫_ℝ • y i‖ ≤ 8 * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪y' i, y k - y' k⟫_ℝ| * ‖y i‖
        _ ≤ (‖y' i‖ * ‖y k - y' k‖) * ‖y i‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ (2 * (2 * ‖x - x'‖)) * 2 := by
            gcongr
            · exact hy'_bdd i
            · exact hy_diff k
            · exact hy_bdd i
        _ = 8 * ‖x - x'‖ := by ring
    have h3 : ‖⟪y' i, y' k⟫_ℝ • (y i - y' i)‖ ≤ 8 * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪y' i, y' k⟫_ℝ| * ‖y i - y' i‖
        _ ≤ (‖y' i‖ * ‖y' k‖) * ‖y i - y' i‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ (2 * 2) * (2 * ‖x - x'‖) := by
            gcongr
            · exact hy'_bdd i
            · exact hy'_bdd k
            · exact hy_diff i
        _ = 8 * ‖x - x'‖ := by ring
    calc ‖⟪y i, y k⟫_ℝ • y i - ⟪y' i, y' k⟫_ℝ • y' i‖
      _ ≤ ‖⟪y i - y' i, y k⟫_ℝ • y i + ⟪y' i, y k - y' k⟫_ℝ • y i‖ +
            ‖⟪y' i, y' k⟫_ℝ • (y i - y' i)‖ := by rw [hde]; exact norm_add_le _ _
      _ ≤ ‖⟪y i - y' i, y k⟫_ℝ • y i‖ + ‖⟪y' i, y k - y' k⟫_ℝ • y i‖ +
            ‖⟪y' i, y' k⟫_ℝ • (y i - y' i)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 8 * ‖x - x'‖ + 8 * ‖x - x'‖ + 8 * ‖x - x'‖ := add_le_add (add_le_add h1 h2) h3
      _ = 24 * ‖x - x'‖ := by ring
  have hsum_term : ∀ k : Fin N,
      ‖(y k - ⟪y i, y k⟫_ℝ • y i) - (y' k - ⟪y' i, y' k⟫_ℝ • y' i)‖ ≤ 26 * ‖x - x'‖ := by
    intro k
    have hde : (y k - ⟪y i, y k⟫_ℝ • y i) - (y' k - ⟪y' i, y' k⟫_ℝ • y' i) =
        (y k - y' k) - (⟪y i, y k⟫_ℝ • y i - ⟪y' i, y' k⟫_ℝ • y' i) := by abel
    calc ‖(y k - ⟪y i, y k⟫_ℝ • y i) - (y' k - ⟪y' i, y' k⟫_ℝ • y' i)‖
      _ ≤ ‖y k - y' k‖ + ‖⟪y i, y k⟫_ℝ • y i - ⟪y' i, y' k⟫_ℝ • y' i‖ := by
          rw [hde]; exact norm_sub_le _ _
      _ ≤ 2 * ‖x - x'‖ + 24 * ‖x - x'‖ := add_le_add (hy_diff k) (hpair_diff k)
      _ = 26 * ‖x - x'‖ := by ring
  have hN_mul : |κ / (N : ℝ)| * (N : ℝ) ≤ |κ| := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [abs_div, Nat.abs_cast, div_mul_cancel₀ _ hNpos.ne']
  have hpart1 :
      ‖(κ / N) • ∑ k : Fin N, (y k - ⟪y i, y k⟫_ℝ • y i) -
        (κ / N) • ∑ k : Fin N, (y' k - ⟪y' i, y' k⟫_ℝ • y' i)‖ ≤
      26 * |κ| * ‖x - x'‖ := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs]
    calc |κ / (N : ℝ)| * ‖∑ k : Fin N, ((y k - ⟪y i, y k⟫_ℝ • y i) -
            (y' k - ⟪y' i, y' k⟫_ℝ • y' i))‖
      _ ≤ |κ / (N : ℝ)| * ∑ k : Fin N,
            ‖(y k - ⟪y i, y k⟫_ℝ • y i) - (y' k - ⟪y' i, y' k⟫_ℝ • y' i)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |κ / (N : ℝ)| * ∑ _k : Fin N, (26 * ‖x - x'‖) := by
          gcongr with k _; exact hsum_term k
      _ = (|κ / (N : ℝ)| * (N : ℝ)) * (26 * ‖x - x'‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ |κ| * (26 * ‖x - x'‖) := by gcongr
      _ = 26 * |κ| * ‖x - x'‖ := by ring
  have hpart2 :
      ‖(u i t - ⟪u i t, y i⟫_ℝ • y i) - (u i t - ⟪u i t, y' i⟫_ℝ • y' i)‖ ≤
        8 * (∑ j : Fin N, ‖u j t‖) * ‖x - x'‖ := by
    have hde : (u i t - ⟪u i t, y i⟫_ℝ • y i) - (u i t - ⟪u i t, y' i⟫_ℝ • y' i) =
        -(⟪u i t, y i⟫_ℝ • y i - ⟪u i t, y' i⟫_ℝ • y' i) := by abel
    calc ‖(u i t - ⟪u i t, y i⟫_ℝ • y i) - (u i t - ⟪u i t, y' i⟫_ℝ • y' i)‖
      _ = ‖⟪u i t, y i⟫_ℝ • y i - ⟪u i t, y' i⟫_ℝ • y' i‖ := by rw [hde, norm_neg]
      _ ≤ 8 * ‖u i t‖ * ‖x - x'‖ := hproj_diff (u i t) i
      _ ≤ 8 * (∑ j : Fin N, ‖u j t‖) * ‖x - x'‖ := by
          gcongr
          exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j t)) (Finset.mem_univ i)
  have htot : firstOrderTruncRHS κ u t x i - firstOrderTruncRHS κ u t x' i =
      ((κ / N) • ∑ k : Fin N, (y k - ⟪y i, y k⟫_ℝ • y i) -
        (κ / N) • ∑ k : Fin N, (y' k - ⟪y' i, y' k⟫_ℝ • y' i)) +
      ((u i t - ⟪u i t, y i⟫_ℝ • y i) - (u i t - ⟪u i t, y' i⟫_ℝ • y' i)) := by
    dsimp only [firstOrderTruncRHS]; abel
  calc ‖firstOrderTruncRHS κ u t x i - firstOrderTruncRHS κ u t x' i‖
    _ ≤ ‖(κ / N) • ∑ k : Fin N, (y k - ⟪y i, y k⟫_ℝ • y i) -
          (κ / N) • ∑ k : Fin N, (y' k - ⟪y' i, y' k⟫_ℝ • y' i)‖ +
        ‖(u i t - ⟪u i t, y i⟫_ℝ • y i) - (u i t - ⟪u i t, y' i⟫_ℝ • y' i)‖ := by
          rw [htot]; exact norm_add_le _ _
    _ ≤ 26 * |κ| * ‖x - x'‖ + 8 * (∑ j : Fin N, ‖u j t‖) * ‖x - x'‖ :=
        add_le_add hpart1 hpart2
    _ = (26 * |κ| + 8 * ∑ j : Fin N, ‖u j t‖) * ‖x - x'‖ := by ring

private lemma pi_eq_sum_single {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Fin N → E) :
    f = fun t ↦ ∑ i : Fin N,
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i) := by
  ext t j
  have hsum : (∑ i : Fin N,
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i)) j =
      ∑ i : Fin N,
        ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i)) j := by
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) j)
      (∑ i : Fin N,
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  have hterm : ∀ i : Fin N,
      ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i)) j =
        if j = i then f t i else 0 := fun i ↦ by
    simp [Pi.single_apply]
  simp_rw [hterm]
  simp

private lemma integrableOn_pi_of_components {N d : ℕ} {s : Set ℝ}
    {g : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, IntegrableOn (fun t ↦ g t i) s) :
    IntegrableOn g s := by
  rw [pi_eq_sum_single g]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).integrable_comp (hg i)

private lemma aestronglyMeasurable_pi_of_components {N d : ℕ} {μ : Measure ℝ}
    {g : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, AEStronglyMeasurable (fun t ↦ g t i) μ) :
    AEStronglyMeasurable g μ := by
  rw [pi_eq_sum_single g]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous.comp_aestronglyMeasurable
      (hg i)

private lemma isCaratheodoryLipschitzOn_firstOrderTruncRHS {N d : ℕ} (κ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) :
    ODE.IsCaratheodoryLipschitzOn (firstOrderTruncRHS κ u) 0 T
      (fun t ↦ 26 * |κ| + 8 * ∑ j : Fin N, ‖u j t‖) := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_of_memLp_two hT (hu' j))
  have hk_int : IntegrableOn (fun t ↦ 26 * |κ| + 8 * ∑ j : Fin N, ‖u j t‖) (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul 8)
  refine ⟨hT, hk_int, Eventually.of_forall fun _ ↦ by positivity, fun x ↦ ?_, ?_,
    Eventually.of_forall fun t x x' ↦ norm_firstOrderTruncRHS_sub_le κ u t x x'⟩
  · refine aestronglyMeasurable_pi_of_components fun i ↦ ?_
    let y : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ truncRad 2 (x j)
    let c : EuclideanSpace ℝ (Fin d) := (κ / N) • ∑ k : Fin N, (y k - ⟪y i, y k⟫_ℝ • y i)
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (innerSL ℝ (y i)).smulRight (y i)
    have heq : (fun t ↦ firstOrderTruncRHS κ u t x i) = fun t ↦ c + L (u i t) := by
      funext t
      dsimp [firstOrderTruncRHS, L, c, y]
      simp [sub_apply, ContinuousLinearMap.smulRight_apply, real_inner_comm]
    rw [heq]
    exact aestronglyMeasurable_const.add
      (L.continuous.comp_aestronglyMeasurable (hu' i).aestronglyMeasurable)
  · have hzero : (fun t ↦ firstOrderTruncRHS κ u t 0) = fun t i ↦ u i t := by
      ext t i
      dsimp only [firstOrderTruncRHS]
      simp [truncRad_zero (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hzero]
    exact integrableOn_pi_of_components hu_int

end TruncatedFirstOrder

/-! ### Unit-sphere invariance and Theorem 2.3 (global well-posedness) -/

section GlobalWellPosedness

/-- Any AC curve satisfying `(2.10)` a.e. on `[0, b]` with initial unit norms `‖x 0 i‖ = 1`
and a priori bound `‖x t i‖ ≤ 2` on `[0, b]` preserves unit norms `‖x t i‖ = 1` on `[0, b]`. -/
private lemma sphere_invariance_of_bound_two {N d : ℕ} {κ b : ℝ} (hb : 0 ≤ b)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsOnSphereConfig x₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_int : ∀ i : Fin N, IntegrableOn (u i) (Icc 0 b))
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 b) (hx0 : x 0 = x₀)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt x (firstOrderRHS κ u t (x t)) t)
    (hx_bdd : ∀ t ∈ Icc 0 b, ∀ i : Fin N, ‖x t i‖ ≤ 2) :
    ∀ t ∈ Icc 0 b, ∀ i : Fin N, ‖x t i‖ = 1 := by
  intro t ht i
  let xi : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x s i
  have hxi_ac : AbsolutelyContinuousOnInterval xi 0 b :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
      i).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  let φ : ℝ → ℝ := fun s ↦ ‖xi s‖ ^ 2 - 1
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 b :=
    (AbsolutelyContinuousOnInterval.comp_of_contDiffAt hxi_ac
      (φ := fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
      fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt).sub
      ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
  let g : ℝ → ℝ := fun s ↦
    2 * (1 - ‖x s i‖ ^ 2) * ((κ / N) * ∑ k : Fin N, ⟪x s i, x s k⟫_ℝ + ⟪u i s, x s i⟫_ℝ)
  let k : ℝ → ℝ := fun s ↦ 2 * (4 * |κ| + 2 * ‖u i s‖)
  have hk_int : IntegrableOn k (Icc 0 b) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((hu_int i).norm.const_mul 2)).const_mul 2
  have hg_bound : ∀ s ∈ Icc 0 b, |g s| ≤ k s * |φ s| := by
    intro s hs
    have hxi_le : ‖x s i‖ ≤ 2 := hx_bdd s hs i
    have hsum_le : |∑ k : Fin N, ⟪x s i, x s k⟫_ℝ| ≤ 4 * (N : ℝ) := by
      calc |∑ k : Fin N, ⟪x s i, x s k⟫_ℝ|
        _ ≤ ∑ k : Fin N, |⟪x s i, x s k⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, (4 : ℝ) := by
            gcongr with j _
            calc |⟪x s i, x s j⟫_ℝ| ≤ ‖x s i‖ * ‖x s j‖ := abs_real_inner_le_norm _ _
              _ ≤ 2 * 2 := mul_le_mul hxi_le (hx_bdd s hs j) (norm_nonneg _) (by norm_num)
              _ = 4 := by norm_num
        _ = 4 * (N : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN_mul : |κ / (N : ℝ)| * (N : ℝ) ≤ |κ| := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [abs_div, Nat.abs_cast, div_mul_cancel₀ _ hNpos.ne']
    have hinner_u : |⟪u i s, x s i⟫_ℝ| ≤ 2 * ‖u i s‖ := by
      calc |⟪u i s, x s i⟫_ℝ| ≤ ‖u i s‖ * ‖x s i‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u i s‖ * 2 := mul_le_mul_of_nonneg_left hxi_le (norm_nonneg _)
        _ = 2 * ‖u i s‖ := by ring
    have hfac : |(κ / N) * ∑ k : Fin N, ⟪x s i, x s k⟫_ℝ + ⟪u i s, x s i⟫_ℝ| ≤
        4 * |κ| + 2 * ‖u i s‖ := by
      calc |(κ / N) * ∑ k : Fin N, ⟪x s i, x s k⟫_ℝ + ⟪u i s, x s i⟫_ℝ|
        _ ≤ |(κ / N) * ∑ k : Fin N, ⟪x s i, x s k⟫_ℝ| + |⟪u i s, x s i⟫_ℝ| := abs_add_le _ _
        _ = |κ / (N : ℝ)| * |∑ k : Fin N, ⟪x s i, x s k⟫_ℝ| + |⟪u i s, x s i⟫_ℝ| := by
            rw [abs_mul]
        _ ≤ |κ / (N : ℝ)| * (4 * (N : ℝ)) + 2 * ‖u i s‖ := add_le_add
            (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) hinner_u
        _ = 4 * (|κ / (N : ℝ)| * (N : ℝ)) + 2 * ‖u i s‖ := by ring
        _ ≤ 4 * |κ| + 2 * ‖u i s‖ := by gcongr
    have h1sub : |1 - ‖x s i‖ ^ 2| = |φ s| := by
      dsimp only [φ, xi]; rw [← abs_neg]; ring_nf
    dsimp only [g, k]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h1sub]
    calc 2 * |φ s| * |(κ / N) * ∑ k : Fin N, ⟪x s i, x s k⟫_ℝ + ⟪u i s, x s i⟫_ℝ|
      _ ≤ 2 * |φ s| * (4 * |κ| + 2 * ‖u i s‖) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 2 * (4 * |κ| + 2 * ‖u i s‖) * |φ s| := by ring
  have hd_ae : ∀ᵐ s ∂volume.restrict (Icc 0 b), HasDerivAt φ (g s) s := by
    filter_upwards [hx_deriv] with s hs
    have hxi_d : HasDerivAt xi (firstOrderRHS κ u s (x s) i) s := (hasDerivAt_pi.mp hs) i
    have hφ_d : HasDerivAt φ (2 * ⟪x s i, firstOrderRHS κ u s (x s) i⟫_ℝ) s := by
      simpa only [φ, xi] using hxi_d.norm_sq.sub_const (1 : ℝ)
    have halg : 2 * ⟪x s i, firstOrderRHS κ u s (x s) i⟫_ℝ = g s := by
      rw [firstOrderRHS_apply]
      simp only [g, inner_add_right, inner_smul_right, inner_sum, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm (x s i) (u i s)]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rwa [halg] at hφ_d
  have hφ_zero_init : φ 0 = 0 := by
    dsimp only [φ, xi]
    rw [hx0, (isOnSphereConfig_iff x₀).mp hinit i]
    norm_num
  have hle_gronwall : ∀ r ∈ Icc 0 b, |φ r| ≤ 0 + ∫ s in (0 : ℝ)..r, k s * |φ s| := by
    intro r hr
    have hr_sub : Icc 0 r ⊆ Icc 0 b := Icc_subset_Icc_right hr.2
    have hφ_sub : AbsolutelyContinuousOnInterval φ 0 r :=
      hφ_ac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le hb]; exact hr_sub)
    have hcongr : ∀ᵐ s, s ∈ uIoc 0 r → deriv φ s = g s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd_ae] with s hs hsr
      rw [uIoc_of_le hr.1] at hsr
      exact (hs (hr_sub ⟨hsr.1.le, hsr.2⟩)).deriv
    have hφ_eq : φ r = ∫ s in (0 : ℝ)..r, g s := by
      have h1 := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hφ_sub
      rw [hφ_zero_init, sub_zero, intervalIntegral.integral_congr_ae hcongr] at h1
      exact h1.symm
    have hφ_sub_cont : ContinuousOn (fun s ↦ |φ s|) (Icc 0 r) := by
      have h := (AbsolutelyContinuousOnInterval.continuousOn' hφ_sub).norm
      rw [uIcc_of_le hr.1] at h
      simpa only [Real.norm_eq_abs] using h
    have hdom_int : IntervalIntegrable (fun s ↦ k s * |φ s|) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hk_int.mono_set hr_sub).mul_continuousOn hφ_sub_cont isCompact_Icc)
    rw [zero_add, hφ_eq, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hdom_int
    exact Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hg_bound s (hr_sub ⟨hs.1.le, hs.2⟩)
  have hφ_abs_cont : ContinuousOn (fun s ↦ |φ s|) (Icc 0 b) := by
    have h := (AbsolutelyContinuousOnInterval.continuousOn' hφ_ac).norm
    rw [uIcc_of_le hb] at h
    simpa only [Real.norm_eq_abs] using h
  have hφ_le_zero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ |φ s|) (k := k) (a := 0) (b := b) (C := 0)
    hφ_abs_cont hk_int (Eventually.of_forall fun _ ↦ by positivity) hle_gronwall t ht
  simp only [zero_mul, abs_nonpos_iff] at hφ_le_zero
  have hsq : ‖x t i‖ ^ 2 = 1 := sub_eq_zero.mp hφ_le_zero
  nlinarith [norm_nonneg (x t i)]

/-- **Theorem 2.3**: For any `T > 0`, initial sphere configuration
`x₀ ∈ (S^{d-1})^N`, and admissible control `u ∈ L²([0, T]; ℝ^d)^N`, there exists a pathwise
unique global Carathéodory solution `x` to `(2.10)` on `[0, T]`, and `‖x_i(t)‖ = 1` for all
`t ∈ [0, T]` and `i ∈ [N]`. -/
theorem firstOrder_existsUnique_global {N d : ℕ} {κ T : ℝ} (hT : 0 < T)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hinit : IsOnSphereConfig x₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) :
    ∃ x : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsFirstOrderSol κ T x₀ u x ∧
      (∀ t ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x t)) ∧
      ∀ x' : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
        IsFirstOrderSol κ T x₀ u x' →
        EqOn x' x (Icc (0 : ℝ) T) := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hu_int : ∀ i : Fin N, IntegrableOn (u i) (Icc 0 T) := fun i ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hu' i))
  have hf := isCaratheodoryLipschitzOn_firstOrderTruncRHS κ hT.le hu
  let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := hf.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hf.continuousOn_forwardSol x₀
  have hx0 : x 0 = x₀ := hf.forwardSol_initial x₀
  have hx_bdd_all : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖x t i‖ ≤ 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hnot
    let xExt : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := IccExtend hT.le (fun t : Icc 0 T ↦ x t.1)
    have hxExt_cont : Continuous xExt :=
      Continuous.Icc_extend' (hx_cont.comp_continuous continuous_subtype_val Subtype.prop)
    have hxExt_eq : ∀ s ∈ Icc 0 T, xExt s = x s := fun s hs ↦ IccExtend_of_mem hT.le _ hs
    let S : Set ℝ := {t ∈ Icc 0 T | ∃ i : Fin N, 2 ≤ ‖x t i‖}
    have hS_closed : IsClosed S := by
      have heq : S = ⋃ i : Fin N, (Icc 0 T ∩ (fun t ↦ ‖x t i‖) ⁻¹' Ici 2) := by
        ext t; simp [S]
      rw [heq]
      refine isClosed_iUnion_of_finite fun i ↦ ?_
      have hcont_i : ContinuousOn (fun t ↦ ‖x t i‖) (Icc 0 T) :=
        ((continuous_apply i).comp_continuousOn hx_cont).norm
      exact hcont_i.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, i₁, hi₁.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ_le : ∀ t ∈ Icc 0 τ, ∀ i : Fin N, ‖x t i‖ ≤ 2 := by
      intro t ht i
      by_contra hgt
      push Not at hgt
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.trans hτ_mem.1.2⟩, i, hgt.le⟩
      have hle : τ ≤ t := csInf_le hS_bdd htS
      have hteq : t = τ := le_antisymm ht.2 hle
      subst hteq
      rcases eq_or_lt_of_le hτ_mem.1.1 with h0 | hτ_pos
      · rw [← h0, hx0, (isOnSphereConfig_iff x₀).mp hinit i] at hgt
        linarith
      · have hgt_ext : 2 < ‖xExt τ i‖ := by rwa [hxExt_eq τ hτ_mem.1]
        have hopen : ∀ᶠ s in 𝓝 τ, 2 < ‖xExt s i‖ :=
          (continuous_norm.comp ((continuous_apply i).comp hxExt_cont)).continuousAt.eventually
            (Ioi_mem_nhds hgt_ext)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hopen
        set s₀ : ℝ := max 0 (τ - δ / 2)
        have hs₀_lt : s₀ < τ := max_lt hτ_pos (by linarith)
        have hs₀_mem : s₀ ∈ Icc 0 T := ⟨le_max_left _ _, hs₀_lt.le.trans hτ_mem.1.2⟩
        have hs₀_gt : 2 < ‖x s₀ i‖ := by
          have h : 2 < ‖xExt s₀ i‖ := hδ (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt)]
            have : τ - δ / 2 ≤ s₀ := le_max_right _ _
            linarith)
          rwa [hxExt_eq s₀ hs₀_mem] at h
        have hs₀_S : s₀ ∈ S := ⟨hs₀_mem, i, hs₀_gt.le⟩
        linarith [csInf_le hS_bdd hs₀_S]
    have hτ_sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ_mem.1.2
    have hderiv_τ :
        ∀ᵐ t ∂volume.restrict (Icc 0 τ), HasDerivAt x (firstOrderRHS κ u t (x t)) t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hτ_sub (hf.ae_hasDerivAt_forwardSol x₀),
        ae_restrict_mem measurableSet_Icc] with t hd ht
      rwa [firstOrderTruncRHS_eq_of_norm_le_two κ u t (hτ_le t ht)] at hd
    have hsphere_τ := sphere_invariance_of_bound_two hτ_mem.1.1 hinit
      (fun i ↦ (hu_int i).mono_set hτ_sub)
      (hf.absolutelyContinuousOnInterval_forwardSol x₀ |>.mono
        (by rw [uIcc_of_le hτ_mem.1.1, uIcc_of_le hT.le]; exact hτ_sub))
      hx0 hderiv_τ hτ_le
    obtain ⟨i₀, hi₀⟩ := hτ_mem.2
    have h1 := hsphere_τ τ (right_mem_Icc.mpr hτ_mem.1.1) i₀
    linarith
  have hderiv_all :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (firstOrderRHS κ u t (x t)) t := by
    filter_upwards [hf.ae_hasDerivAt_forwardSol x₀, ae_restrict_mem measurableSet_Icc] with t hd ht
    rwa [firstOrderTruncRHS_eq_of_norm_le_two κ u t (hx_bdd_all t ht)] at hd
  have hsphere_all : ∀ t ∈ Icc 0 T, IsOnSphereConfig (x t) := fun t ht ↦
    (isOnSphereConfig_iff (x t)).mpr
      (sphere_invariance_of_bound_two hT.le hinit hu_int
        (hf.absolutelyContinuousOnInterval_forwardSol x₀) hx0 hderiv_all hx_bdd_all t ht)
  refine ⟨x, (isFirstOrderSol_iff κ T x₀ u x).mpr
    ⟨hf.absolutelyContinuousOnInterval_forwardSol x₀, hx0, hderiv_all⟩,
    hsphere_all, fun x' hx' ↦ ?_⟩
  obtain ⟨hx'_ac, hx'0, hx'_deriv⟩ := (isFirstOrderSol_iff κ T x₀ u x').mp hx'
  have hx'_cont : ContinuousOn x' (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hx'_ac
    rwa [uIcc_of_le hT.le] at h
  have hx'_bdd : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖x' t i‖ ≤ 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hnot
    let x'Ext : ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
      IccExtend hT.le (fun t : Icc 0 T ↦ x' t.1)
    have hx'Ext_cont : Continuous x'Ext :=
      Continuous.Icc_extend' (hx'_cont.comp_continuous continuous_subtype_val Subtype.prop)
    have hx'Ext_eq : ∀ s ∈ Icc 0 T, x'Ext s = x' s := fun s hs ↦ IccExtend_of_mem hT.le _ hs
    let S : Set ℝ := {t ∈ Icc 0 T | ∃ i : Fin N, 2 ≤ ‖x' t i‖}
    have hS_closed : IsClosed S := by
      have heq : S = ⋃ i : Fin N, (Icc 0 T ∩ (fun t ↦ ‖x' t i‖) ⁻¹' Ici 2) := by
        ext t; simp [S]
      rw [heq]
      refine isClosed_iUnion_of_finite fun i ↦ ?_
      have hcont_i : ContinuousOn (fun t ↦ ‖x' t i‖) (Icc 0 T) :=
        ((continuous_apply i).comp_continuousOn hx'_cont).norm
      exact hcont_i.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, i₁, hi₁.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ_le : ∀ t ∈ Icc 0 τ, ∀ i : Fin N, ‖x' t i‖ ≤ 2 := by
      intro t ht i
      by_contra hgt
      push Not at hgt
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.trans hτ_mem.1.2⟩, i, hgt.le⟩
      have hteq : t = τ := le_antisymm ht.2 (csInf_le hS_bdd htS)
      subst hteq
      rcases eq_or_lt_of_le hτ_mem.1.1 with h0 | hτ_pos
      · rw [← h0, hx'0, (isOnSphereConfig_iff x₀).mp hinit i] at hgt
        linarith
      · have hgt_ext : 2 < ‖x'Ext τ i‖ := by rwa [hx'Ext_eq τ hτ_mem.1]
        have hopen : ∀ᶠ s in 𝓝 τ, 2 < ‖x'Ext s i‖ :=
          (continuous_norm.comp ((continuous_apply i).comp hx'Ext_cont)).continuousAt.eventually
            (Ioi_mem_nhds hgt_ext)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hopen
        set s₀ : ℝ := max 0 (τ - δ / 2)
        have hs₀_lt : s₀ < τ := max_lt hτ_pos (by linarith)
        have hs₀_mem : s₀ ∈ Icc 0 T := ⟨le_max_left _ _, hs₀_lt.le.trans hτ_mem.1.2⟩
        have hs₀_gt : 2 < ‖x' s₀ i‖ := by
          have h : 2 < ‖x'Ext s₀ i‖ := hδ (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt)]
            have : τ - δ / 2 ≤ s₀ := le_max_right _ _
            linarith)
          rwa [hx'Ext_eq s₀ hs₀_mem] at h
        have hs₀_S : s₀ ∈ S := ⟨hs₀_mem, i, hs₀_gt.le⟩
        linarith [csInf_le hS_bdd hs₀_S]
    have hτ_sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ_mem.1.2
    have hsphere_τ := sphere_invariance_of_bound_two hτ_mem.1.1 hinit
      (fun i ↦ (hu_int i).mono_set hτ_sub)
      (hx'_ac.mono (by rw [uIcc_of_le hτ_mem.1.1, uIcc_of_le hT.le]; exact hτ_sub))
      hx'0 (ae_restrict_of_ae_restrict_of_subset hτ_sub hx'_deriv) hτ_le
    obtain ⟨i₀, hi₀⟩ := hτ_mem.2
    linarith [hsphere_τ τ (right_mem_Icc.mpr hτ_mem.1.1) i₀]
  have hderiv'_trunc : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x' (firstOrderTruncRHS κ u t (x' t)) t := by
    filter_upwards [hx'_deriv, ae_restrict_mem measurableSet_Icc] with t hd ht
    rwa [firstOrderTruncRHS_eq_of_norm_le_two κ u t (hx'_bdd t ht)]
  have hsol'_int :
      ∀ t ∈ Icc 0 T, x' t = x₀ + ∫ s in (0 : ℝ)..t, firstOrderTruncRHS κ u s (x' s) := by
    intro t ht
    rw [← hx'0]
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le (hf.integrableOn_comp hx'_cont)).mp ⟨hx'_ac, hderiv'_trunc⟩) t ht
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx'_cont hsol'_int

end GlobalWellPosedness

/-! ### Theorem 2.4: Existence of an optimal control for the first-order model -/

section OptimalControl

private lemma norm_firstOrderRHS_le_of_sphere {N d : ℕ} (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : IsOnSphereConfig x) :
    ‖firstOrderRHS κ u t x‖ ≤ 2 * |κ| + 2 * ∑ j : Fin N, ‖u j t‖ := by
  have hx' := (isOnSphereConfig_iff x).mp hx
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [firstOrderRHS_apply]
  have hN_mul : |κ / (N : ℝ)| * (N : ℝ) ≤ |κ| := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [abs_div, Nat.abs_cast, div_mul_cancel₀ _ hNpos.ne']
  have h1 : ‖(κ / N) • ∑ k : Fin N, (x k - ⟪x i, x k⟫_ℝ • x i)‖ ≤ 2 * |κ| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ / (N : ℝ)| * ‖∑ k : Fin N, (x k - ⟪x i, x k⟫_ℝ • x i)‖
      _ ≤ |κ / (N : ℝ)| * ∑ k : Fin N, ‖x k - ⟪x i, x k⟫_ℝ • x i‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |κ / (N : ℝ)| * ∑ _k : Fin N, (2 : ℝ) := by
          gcongr with k _
          calc ‖x k - ⟪x i, x k⟫_ℝ • x i‖
            _ ≤ ‖x k‖ + ‖⟪x i, x k⟫_ℝ • x i‖ := norm_sub_le _ _
            _ = 1 + |⟪x i, x k⟫_ℝ| * 1 := by
                rw [hx' k, norm_smul, Real.norm_eq_abs, hx' i]
            _ ≤ 1 + (1 * 1) * 1 := by
                gcongr
                calc |⟪x i, x k⟫_ℝ| ≤ ‖x i‖ * ‖x k‖ := abs_real_inner_le_norm _ _
                  _ = 1 * 1 := by rw [hx' i, hx' k]
            _ = 2 := by norm_num
      _ = (|κ / (N : ℝ)| * (N : ℝ)) * 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ |κ| * 2 := by gcongr
      _ = 2 * |κ| := by ring
  have h2 : ‖u i t - ⟪u i t, x i⟫_ℝ • x i‖ ≤ 2 * ∑ j : Fin N, ‖u j t‖ := by
    calc ‖u i t - ⟪u i t, x i⟫_ℝ • x i‖
      _ ≤ ‖u i t‖ + ‖⟪u i t, x i⟫_ℝ • x i‖ := norm_sub_le _ _
      _ = ‖u i t‖ + |⟪u i t, x i⟫_ℝ| * 1 := by
          rw [norm_smul, Real.norm_eq_abs, hx' i]
      _ ≤ ‖u i t‖ + (‖u i t‖ * 1) * 1 := by
          gcongr
          calc |⟪u i t, x i⟫_ℝ| ≤ ‖u i t‖ * ‖x i‖ := abs_real_inner_le_norm _ _
            _ = ‖u i t‖ * 1 := by rw [hx' i]
      _ = 2 * ‖u i t‖ := by ring
      _ ≤ 2 * ∑ j : Fin N, ‖u j t‖ := by
          gcongr
          exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j t)) (Finset.mem_univ i)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma memLp_sphereProjTerm_aux {N d : ℕ} {T : ℝ} (i : Fin N)
    {z : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : ContinuousOn z (Icc 0 T)) (hw : IsAdmissibleControl T w) :
    MemLp (fun s ↦ w i s - ⟪w i s, z s i⟫_ℝ • z s i) 2 (volume.restrict (Icc 0 T)) := by
  have hwi : MemLp (w i) 2 (volume.restrict (Icc 0 T)) := (isAdmissibleControl_iff T w).mp hw i
  obtain ⟨Rz, hRz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  set Mz : ℝ := max Rz 0
  have hz_bdd : ∀ s ∈ Icc 0 T, ‖z s i‖ ≤ Mz := fun s hs ↦
    (norm_le_pi_norm (z s) i).trans ((hRz s hs).trans (le_max_left _ _))
  have hzm : AEStronglyMeasurable (fun s ↦ z s i) (volume.restrict (Icc 0 T)) :=
    ((continuous_apply i).comp_continuousOn hz).aestronglyMeasurable measurableSet_Icc
  have hproj_meas : AEStronglyMeasurable (fun s ↦ ⟪w i s, z s i⟫_ℝ • z s i)
      (volume.restrict (Icc 0 T)) :=
    (hwi.aestronglyMeasurable.inner (𝕜 := ℝ) hzm).smul hzm
  have hsub_memLp : MemLp (fun s ↦ ⟪w i s, z s i⟫_ℝ • z s i) 2
      (volume.restrict (Icc 0 T)) := by
    refine MemLp.mono' (hwi.norm.const_mul (Mz * Mz)) hproj_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪w i s, z s i⟫_ℝ| * ‖z s i‖
      _ ≤ (‖w i s‖ * ‖z s i‖) * ‖z s i‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (‖w i s‖ * Mz) * Mz := by
          gcongr
          · exact hz_bdd s hs
          · exact hz_bdd s hs
      _ = Mz * Mz * ‖w i s‖ := by ring
  exact hwi.sub hsub_memLp

private lemma tendsto_finset_sum_nhds {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {a : ι → E} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {μ : Measure ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) μ a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by
    funext t; exact Finset.sum_apply t s f
  rwa [heq] at h

private lemma eval_intervalIntegral_fin {N d : ℕ} {t : ℝ}
    {g : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hii : IntervalIntegrable g volume 0 t) (i : Fin N) :
    (∫ s in (0 : ℝ)..t, g s) i = ∫ s in (0 : ℝ)..t, g s i :=
  ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).intervalIntegral_comp_comm hii).symm

private lemma tendsto_intervalIntegral_pair_of_unif {N d : ℕ} {T t : ℝ}
    (i k : Fin N) (ht0 : 0 ≤ t) (htT : t ≤ T)
    {x_seq : ℕ → ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {x_lim : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ r, ContinuousOn (x_seq r) (Icc 0 T))
    (hx_lim_cont : ContinuousOn x_lim (Icc 0 T))
    (hx_unif : TendstoUniformlyOn x_seq x_lim atTop (Icc 0 T)) :
    Tendsto
      (fun r ↦ ∫ s in (0 : ℝ)..t,
        (x_seq r s k - ⟪x_seq r s i, x_seq r s k⟫_ℝ • x_seq r s i)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t,
        (x_lim s k - ⟪x_lim s i, x_lim s k⟫_ℝ • x_lim s i))) := by
  let G (y : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    y k - ⟪y i, y k⟫_ℝ • y i
  have hG_cont : Continuous G :=
    (continuous_apply k).sub
      (((continuous_apply i).inner (𝕜 := ℝ) (continuous_apply k)).smul (continuous_apply i))
  have hG_unif : TendstoUniformlyOn (fun r s ↦ G (x_seq r s)) (fun s ↦ G (x_lim s)) atTop
      (Icc 0 T) := by
    obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_lim_cont
    set K : Set (Fin N → EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max Rx 0 + 1)
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hG_uc : UniformContinuousOn G K :=
      hK_comp.uniformContinuousOn_of_continuous hG_cont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hG_uc ε hε
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hx_unif (min 1 δ) (lt_min zero_lt_one hδ_pos))
    refine eventually_atTop.mpr ⟨M₁, fun r hr s hs ↦ ?_⟩
    have hx_dist := hM₁ r hr s hs
    have h_lim_K : x_lim s ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRx s hs).trans (by linarith [le_max_left Rx 0])
    have h_r_K : x_seq r s ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_le : ‖x_seq r s - x_lim s‖ ≤ 1 := by
        rw [dist_eq_norm, norm_sub_rev] at hx_dist
        exact hx_dist.le.trans (min_le_left _ _)
      calc ‖x_seq r s‖ ≤ ‖x_lim s‖ + ‖x_seq r s - x_lim s‖ := by
            simpa only [add_sub_cancel] using norm_add_le (x_lim s) (x_seq r s - x_lim s)
        _ ≤ max Rx 0 + 1 := add_le_add ((hRx s hs).trans (le_max_left Rx 0)) hx_le
    exact hδ (x_lim s) h_lim_K (x_seq r s) h_r_K (hx_dist.trans_le (min_le_right _ _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hG_unif (ε / (t + 1)) (div_pos hε (by positivity)))
  refine ⟨M₀, fun r hr ↦ ?_⟩
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hii_r : IntervalIntegrable (fun s ↦ G (x_seq r s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      ((hG_cont.comp_continuousOn (hx_cont r)).mono hsub_t).integrableOn_Icc
  have hii_lim : IntervalIntegrable (fun s ↦ G (x_lim s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      ((hG_cont.comp_continuousOn hx_lim_cont).mono hsub_t).integrableOn_Icc
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hii_r hii_lim]
  have hle : ‖∫ s in (0 : ℝ)..t, (G (x_seq r s) - G (x_lim s))‖ ≤
      ∫ _ in (0 : ℝ)..t, (ε / (t + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht0 ?_ intervalIntegrable_const
    refine Eventually.of_forall fun s hs ↦ ?_
    have hd := hM₀ r hr s (hsub_t ⟨hs.1.le, hs.2⟩)
    rw [dist_eq_norm, norm_sub_rev] at hd
    exact hd.le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
  calc ‖∫ s in (0 : ℝ)..t, (G (x_seq r s) - G (x_lim s))‖
    _ ≤ (ε / (t + 1)) * t := hle
    _ < (ε / (t + 1)) * (t + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma firstOrderCost_eq_split {N d : ℕ} {T lam : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx_cont : ContinuousOn x (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    firstOrderCost T lam x u =
      (∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x t j - meanPos (x t)‖ ^ 2) +
        lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u i t‖ ^ 2) := by
  rw [firstOrderCost_def, intervalIntegral.integral_const_mul]
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hmean_cont : Continuous (meanPos (N := N) (d := d)) := by
    rw [show (meanPos (N := N) (d := d)) = fun y ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, y j by
      ext y; rw [meanPos_def]]
    have hsum_vec : Continuous (fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin N, y j) :=
      continuous_iff_continuousAt.mpr fun y ↦ tendsto_finset_sum_nhds Finset.univ fun j _ ↦
        (continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j).continuousAt
    exact (continuous_const (y := (N : ℝ)⁻¹)).smul hsum_vec
  have hii_x : IntervalIntegrable
      (fun t ↦ ∑ i : Fin N, ‖x t i - meanPos (x t)‖ ^ 2) volume 0 T := by
    have hsum_cont : Continuous (fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin N, ‖y i - meanPos y‖ ^ 2) :=
      continuous_iff_continuousAt.mpr fun y ↦ tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        ((((continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) i).sub
          hmean_cont).norm).pow 2).continuousAt
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hsum_cont.comp_continuousOn hx_cont).integrableOn_Icc
  have hii_u : IntervalIntegrable
      (fun t ↦ lam * ∑ i : Fin N, ‖u i t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_finset_sum_fun fun i _ ↦
      intervalIntegrable_norm_sq_of_memLp_two hT (hu' i)).const_mul lam
  have hsum_eq : (fun t ↦ ∑ i : Fin N,
        (‖x t i - meanPos (x t)‖ ^ 2 + lam * ‖u i t‖ ^ 2)) =
      fun t ↦ (∑ i : Fin N, ‖x t i - meanPos (x t)‖ ^ 2) +
        lam * ∑ i : Fin N, ‖u i t‖ ^ 2 := by
    ext t; rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum_eq, intervalIntegral.integral_add hii_x hii_u,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_norm_sq_of_memLp_two hT (hu' i)]
  ring

/-- **Theorem 2.4**: For `T > 0`, `λ > 0`, and initial sphere configuration `x₀ ∈ (S^{d-1})^N`,
there exists an admissible control `u* ∈ L²([0, T]; ℝ^d)^N` and corresponding trajectory `x*`
solving `(2.10)` that minimizes the first-order cost `(2.11)`. -/
theorem firstOrder_exists_optimal_control {N d : ℕ} {κ T lam : ℝ}
    (hT : 0 < T) (hlam : 0 < lam)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hinit : IsOnSphereConfig x₀) :
    ∃ (u_star : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (x_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleControl T u_star ∧
      IsFirstOrderSol κ T x₀ u_star x_star ∧
      ∀ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
        (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsAdmissibleControl T u →
        IsFirstOrderSol κ T x₀ u x →
        firstOrderCost T lam x_star u_star ≤ firstOrderCost T lam x u := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · let u₀ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin d) := fun i ↦ Fin.elim0 i
    have hu₀ : IsAdmissibleControl T u₀ := (isAdmissibleControl_iff T u₀).mpr fun i ↦ Fin.elim0 i
    obtain ⟨x₀_sol, hx₀_sol, _, _⟩ := firstOrder_existsUnique_global (κ := κ) hT hinit hu₀
    refine ⟨u₀, x₀_sol, hu₀, hx₀_sol, fun u x _ _ ↦ ?_⟩
    simp [firstOrderCost_def]
  · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let u₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    have hu₀ : IsAdmissibleControl T u₀ := (isAdmissibleControl_iff T u₀).mpr fun _ ↦ MemLp.zero
    obtain ⟨x₀_sol, hx₀_sol, _, _⟩ := firstOrder_existsUnique_global (κ := κ) hT hinit hu₀
    let costs : Set ℝ :=
      {c : ℝ | ∃ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
        (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsAdmissibleControl T u ∧ IsFirstOrderSol κ T x₀ u x ∧ c = firstOrderCost T lam x u}
    have hcosts_ne : costs.Nonempty :=
      ⟨firstOrderCost T lam x₀_sol u₀, u₀, x₀_sol, hu₀, hx₀_sol, rfl⟩
    have hcosts_bdd : BddBelow costs := ⟨0, by
      rintro _ ⟨u, x, _, _, rfl⟩
      exact firstOrderCost_nonneg hT.le hlam.le x u⟩
    let J_star : ℝ := sInf costs
    have hJ_le : ∀ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
        (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsAdmissibleControl T u → IsFirstOrderSol κ T x₀ u x →
        J_star ≤ firstOrderCost T lam x u := fun u x hu hx ↦
      csInf_le hcosts_bdd ⟨u, x, hu, hx, rfl⟩
    have hmin_seq : ∀ k : ℕ, ∃ (uk : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
        (xk : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsAdmissibleControl T uk ∧ IsFirstOrderSol κ T x₀ uk xk ∧
        firstOrderCost T lam xk uk < J_star + 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨c, ⟨uk, xk, huk, hxk, rfl⟩, hc_lt⟩ :=
        exists_lt_of_csInf_lt hcosts_ne
          (lt_add_of_pos_right J_star (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨uk, xk, huk, hxk, hc_lt⟩
    choose u_seq x_seq hu_adm hx_sol hcost_lt using hmin_seq
    have hx_sphere : ∀ k : ℕ, ∀ t ∈ Icc 0 T, IsOnSphereConfig (x_seq k t) := by
      intro k
      obtain ⟨x_uniq, _, hsp, huniq⟩ := firstOrder_existsUnique_global (κ := κ) hT hinit (hu_adm k)
      intro t ht
      rw [huniq (x_seq k) (hx_sol k) ht]
      exact hsp t ht
    let B : ℝ := (N : ℝ) / lam * (J_star + 1)
    have hu_bdd : ∀ k : ℕ, ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤ B := by
      intro k
      have hcost_k : firstOrderCost T lam (x_seq k) (u_seq k) ≤ J_star + 1 := by
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith [hcost_lt k]
      have hx_cont_k : ContinuousOn (x_seq k) (Icc 0 T) := by
        have h := AbsolutelyContinuousOnInterval.continuousOn'
          ((isFirstOrderSol_iff κ T x₀ (u_seq k) (x_seq k)).mp (hx_sol k)).1
        rwa [uIcc_of_le hT.le] at h
      have hcost_eq := firstOrderCost_eq_split (lam := lam) hT.le hx_cont_k (hu_adm k)
      have hx_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_seq k t j - meanPos (x_seq k t)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun t _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hmul : lam * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤
          (N : ℝ) * (J_star + 1) := by
        have h1 : (N : ℝ)⁻¹ * (lam * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2) ≤
            J_star + 1 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hN.le
        rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h2
      dsimp only [B]
      rw [div_mul_eq_mul_div, le_div_iff₀' hlam]
      exact hmul
    have hu_bdd_i : ∀ k : ℕ, ∀ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤ max B 0 := by
      intro k i
      have hsingle : ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤
          ∑ j : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k j t‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin N ↦ ∫ t in (0 : ℝ)..T, ‖u_seq k j t‖ ^ 2)
          (fun j _ ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
      exact (hsingle.trans (hu_bdd k)).trans (le_max_left B 0)
    have hx_sol_int : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
        x_seq k t = x₀ + ∫ s in (0 : ℝ)..t, firstOrderRHS κ (u_seq k) s (x_seq k s) := by
      intro k t ht
      obtain ⟨hx_ac, hx0, hx_d⟩ := (isFirstOrderSol_iff κ T x₀ (u_seq k) (x_seq k)).mp (hx_sol k)
      have hx_cont_k : ContinuousOn (x_seq k) (Icc 0 T) := by
        have h := AbsolutelyContinuousOnInterval.continuousOn' hx_ac
        rwa [uIcc_of_le hT.le] at h
      rw [← hx0]
      have hf := isCaratheodoryLipschitzOn_firstOrderTruncRHS κ hT.le (hu_adm k)
      have hcongr : IntegrableOn (fun s ↦ firstOrderRHS κ (u_seq k) s (x_seq k s)) (Icc 0 T) := by
        refine (hf.integrableOn_comp hx_cont_k).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
        exact firstOrderTruncRHS_eq_of_norm_le_two κ (u_seq k) s fun i ↦ by
          rw [(isOnSphereConfig_iff _).mp (hx_sphere k s hs) i]; norm_num
      exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le hcongr).mp ⟨hx_ac, hx_d⟩) t ht
    let M_u : ℝ := (N : ℝ) * Real.sqrt (max B 0)
    let ω : ℝ → ℝ := fun r ↦ 2 * |κ| * r + 2 * M_u * Real.sqrt r
    have hω_cont : ContinuousAt ω 0 :=
      ((continuous_const.mul continuous_id).add
        (continuous_const.mul Real.continuous_sqrt)).continuousAt
    have hω_zero : ω 0 = 0 := by simp [ω]
    have hx_bdd_R : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖x_seq k t‖ ≤ 1 := by
      intro k t ht
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [(isOnSphereConfig_iff _).mp (hx_sphere k t ht) i]
    have hx_mod : ∀ k : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖x_seq k t - x_seq k s‖ ≤ ω |t - s| := by
      have hle_ordered : ∀ k : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
          ‖x_seq k t - x_seq k s‖ ≤ ω (t - s) := by
        intro k s hs t ht hst
        have hu_k := (isAdmissibleControl_iff T (u_seq k)).mp (hu_adm k)
        have hf := isCaratheodoryLipschitzOn_firstOrderTruncRHS κ hT.le (hu_adm k)
        have hx_cont_k : ContinuousOn (x_seq k) (Icc 0 T) := by
          have h := AbsolutelyContinuousOnInterval.continuousOn'
            ((isFirstOrderSol_iff κ T x₀ (u_seq k) (x_seq k)).mp (hx_sol k)).1
          rwa [uIcc_of_le hT.le] at h
        have hrhs_int :
            IntegrableOn (fun τ ↦ firstOrderRHS κ (u_seq k) τ (x_seq k τ)) (Icc 0 T) := by
          refine (hf.integrableOn_comp hx_cont_k).congr_fun (fun τ hτ ↦ ?_) measurableSet_Icc
          exact firstOrderTruncRHS_eq_of_norm_le_two κ (u_seq k) τ fun i ↦ by
            rw [(isOnSphereConfig_iff _).mp (hx_sphere k τ hτ) i]; norm_num
        have hsplit : (∫ τ in (0 : ℝ)..s, firstOrderRHS κ (u_seq k) τ (x_seq k τ)) +
            (∫ τ in s..t, firstOrderRHS κ (u_seq k) τ (x_seq k τ)) =
            ∫ τ in (0 : ℝ)..t, firstOrderRHS κ (u_seq k) τ (x_seq k τ) :=
          intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              (hrhs_int.mono_set (Icc_subset_Icc_right hs.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
              (hrhs_int.mono_set (Icc_subset_Icc hs.1 ht.2)))
        have hdiff_eq : x_seq k t - x_seq k s =
            ∫ τ in s..t, firstOrderRHS κ (u_seq k) τ (x_seq k τ) := by
          rw [hx_sol_int k t ht, hx_sol_int k s hs, ← hsplit]; abel
        have hu_st : ∀ j : Fin N, IntervalIntegrable (fun τ ↦ ‖u_seq k j τ‖) volume s t :=
          fun j ↦ ((intervalIntegrable_of_memLp_two hT.le (hu_k j)).mono_set
            (by rw [uIcc_of_le hT.le, uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2)).norm
        have hdom_int : IntervalIntegrable
            (fun τ ↦ 2 * |κ| + 2 * ∑ j : Fin N, ‖u_seq k j τ‖) volume s t :=
          intervalIntegrable_const.add
            ((intervalIntegrable_finset_sum_fun fun j _ ↦ hu_st j).const_mul 2)
        have hsum_cs : (∫ τ in s..t, ∑ j : Fin N, ‖u_seq k j τ‖) ≤
            M_u * Real.sqrt (t - s) := by
          rw [intervalIntegral.integral_finsetSum fun j _ ↦ hu_st j]
          calc ∑ j : Fin N, ∫ τ in s..t, ‖u_seq k j τ‖
            _ ≤ ∑ _j : Fin N, (Real.sqrt (t - s) * Real.sqrt (max B 0)) := by
                gcongr with j _
                calc ∫ τ in s..t, ‖u_seq k j τ‖
                  _ ≤ Real.sqrt (t - s) * Real.sqrt (∫ τ in (0 : ℝ)..T, ‖u_seq k j τ‖ ^ 2) :=
                      intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq hs.1 hst ht.2 (hu_k j)
                  _ ≤ Real.sqrt (t - s) * Real.sqrt (max B 0) :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu_bdd_i k j))
                        (Real.sqrt_nonneg _)
            _ = M_u * Real.sqrt (t - s) := by
                simp only [M_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                ring
        rw [hdiff_eq]
        calc ‖∫ τ in s..t, firstOrderRHS κ (u_seq k) τ (x_seq k τ)‖
          _ ≤ ∫ τ in s..t, (2 * |κ| + 2 * ∑ j : Fin N, ‖u_seq k j τ‖) :=
              intervalIntegral.norm_integral_le_of_norm_le hst
                (Eventually.of_forall fun τ hτ ↦
                  norm_firstOrderRHS_le_of_sphere κ (u_seq k) τ
                    (hx_sphere k τ (Icc_subset_Icc hs.1 ht.2 ⟨hτ.1.le, hτ.2⟩)))
                hdom_int
          _ = (∫ _ in s..t, (2 * |κ|)) + 2 * ∫ τ in s..t, ∑ j : Fin N, ‖u_seq k j τ‖ := by
              rw [intervalIntegral.integral_add intervalIntegrable_const
                ((intervalIntegrable_finset_sum_fun fun j _ ↦ hu_st j).const_mul 2),
                intervalIntegral.integral_const_mul (2 : ℝ)
                  (fun τ ↦ ∑ j : Fin N, ‖u_seq k j τ‖)]
          _ ≤ 2 * |κ| * (t - s) + 2 * (M_u * Real.sqrt (t - s)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)]
              gcongr
          _ = ω (t - s) := by dsimp only [ω]; ring
      intro k s hs t ht
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hle_ordered k s hs t ht hst
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
        exact hle_ordered k t ht s hs hts
    obtain ⟨φ, u_star, hφ_mono, hu_star_adm, hweak, hlsc⟩ :=
      exists_subseq_weak_tendsto_L2 hT.le hu_adm hu_bdd
    obtain ⟨ψ, x_star, hψ_mono, hx_star_cont, hx_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_of_equicontinuous hT hω_cont hω_zero
        (fun r ↦ by
          have h := AbsolutelyContinuousOnInterval.continuousOn'
            ((isFirstOrderSol_iff κ T x₀ (u_seq (φ r)) (x_seq (φ r))).mp (hx_sol (φ r))).1
          rwa [uIcc_of_le hT.le] at h)
        (fun r t ht ↦ hx_bdd_R (φ r) t ht)
        (fun r s hs t ht ↦ hx_mod (φ r) s hs t ht)
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ_mono : StrictMono χ := hφ_mono.comp hψ_mono
    have hx_star_sphere : ∀ t ∈ Icc 0 T, IsOnSphereConfig (x_star t) := by
      intro t ht
      rw [isOnSphereConfig_iff]
      intro i
      have hlim_i : Tendsto (fun r ↦ x_seq (χ r) t i) atTop (𝓝 (x_star t i)) :=
        ((continuous_apply i).tendsto (x_star t)).comp (hx_unif.tendsto_at ht)
      have hnorm_lim : Tendsto (fun r ↦ ‖x_seq (χ r) t i‖) atTop (𝓝 ‖x_star t i‖) :=
        hlim_i.norm
      have hconst : (fun r ↦ ‖x_seq (χ r) t i‖) = fun _ ↦ (1 : ℝ) := by
        ext r; exact (isOnSphereConfig_iff _).mp (hx_sphere (χ r) t ht) i
      rw [hconst] at hnorm_lim
      exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
    have hx_star_int : ∀ t ∈ Icc 0 T,
        x_star t = x₀ + ∫ s in (0 : ℝ)..t, firstOrderRHS κ u_star s (x_star s) := by
      intro t ht
      have hlim_lhs : Tendsto (fun r ↦ x_seq (χ r) t) atTop (𝓝 (x_star t)) :=
        hx_unif.tendsto_at ht
      have hlim_rhs : Tendsto
          (fun r ↦ x₀ + ∫ s in (0 : ℝ)..t, firstOrderRHS κ (u_seq (χ r)) s (x_seq (χ r) s))
          atTop
          (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, firstOrderRHS κ u_star s (x_star s))) := by
        refine tendsto_const_nhds.add (tendsto_pi_nhds.mpr fun i ↦ ?_)
        have hrew_r : ∀ r : ℕ,
            (∫ s in (0 : ℝ)..t, firstOrderRHS κ (u_seq (χ r)) s (x_seq (χ r) s)) i =
            ((κ / N) • ∑ k : Fin N, ∫ s in (0 : ℝ)..t,
              (x_seq (χ r) s k - ⟪x_seq (χ r) s i, x_seq (χ r) s k⟫_ℝ • x_seq (χ r) s i)) +
            ∫ s in (0 : ℝ)..t,
              (u_seq (χ r) i s - ⟪u_seq (χ r) i s, x_seq (χ r) s i⟫_ℝ • x_seq (χ r) s i) := by
          intro r
          have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
          have hcont_r : ContinuousOn (x_seq (χ r)) (Icc 0 T) := by
            have h := AbsolutelyContinuousOnInterval.continuousOn'
              ((isFirstOrderSol_iff κ T x₀ (u_seq (χ r)) (x_seq (χ r))).mp (hx_sol (χ r))).1
            rwa [uIcc_of_le hT.le] at h
          have hii_pair : ∀ k : Fin N, IntervalIntegrable
              (fun s ↦ x_seq (χ r) s k - ⟪x_seq (χ r) s i, x_seq (χ r) s k⟫_ℝ • x_seq (χ r) s i)
              volume 0 t := fun k ↦
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((((continuous_apply k).comp_continuousOn hcont_r).sub
                ((ContinuousOn.inner (𝕜 := ℝ)
                  ((continuous_apply i).comp_continuousOn hcont_r)
                  ((continuous_apply k).comp_continuousOn hcont_r)).smul
                  ((continuous_apply i).comp_continuousOn hcont_r))).mono hsub_t).integrableOn_Icc
          have hii_ctrl : IntervalIntegrable
              (fun s ↦ u_seq (χ r) i s - ⟪u_seq (χ r) i s, x_seq (χ r) s i⟫_ℝ • x_seq (χ r) s i)
              volume 0 t :=
            (intervalIntegrable_of_memLp_two hT.le
              (memLp_sphereProjTerm_aux i hcont_r (hu_adm (χ r)))).mono_set
              (by rw [uIcc_of_le hT.le, uIcc_of_le ht.1]; exact hsub_t)
          have hsum_ii : IntervalIntegrable
              (fun s ↦ (κ / N) • ∑ k : Fin N,
                (x_seq (χ r) s k - ⟪x_seq (χ r) s i, x_seq (χ r) s k⟫_ℝ • x_seq (χ r) s i))
              volume 0 t :=
            (intervalIntegrable_finset_sum_fun fun k _ ↦ hii_pair k).smul (κ / N)
          have hfn_eq : (fun s ↦ firstOrderRHS κ (u_seq (χ r)) s (x_seq (χ r) s) i) =
              fun s ↦ ((κ / N) • ∑ k : Fin N,
                (x_seq (χ r) s k - ⟪x_seq (χ r) s i, x_seq (χ r) s k⟫_ℝ • x_seq (χ r) s i)) +
              (u_seq (χ r) i s - ⟪u_seq (χ r) i s, x_seq (χ r) s i⟫_ℝ • x_seq (χ r) s i) := by
            funext s; exact firstOrderRHS_apply _ _ _ _ _
          have hf_r := isCaratheodoryLipschitzOn_firstOrderTruncRHS κ hT.le (hu_adm (χ r))
          have hii_vec : IntervalIntegrable
              (fun s ↦ firstOrderRHS κ (u_seq (χ r)) s (x_seq (χ r) s)) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (((hf_r.integrableOn_comp hcont_r).congr_fun (fun s hs ↦
                firstOrderTruncRHS_eq_of_norm_le_two κ (u_seq (χ r)) s fun j ↦ by
                  rw [(isOnSphereConfig_iff _).mp (hx_sphere (χ r) s hs) j]; norm_num)
                measurableSet_Icc).mono_set hsub_t)
          rw [eval_intervalIntegral_fin hii_vec i, hfn_eq,
            intervalIntegral.integral_add hsum_ii hii_ctrl,
            intervalIntegral.integral_smul,
            intervalIntegral.integral_finsetSum fun k _ ↦ hii_pair k]
        have hrew_lim :
            (∫ s in (0 : ℝ)..t, firstOrderRHS κ u_star s (x_star s)) i =
            ((κ / N) • ∑ k : Fin N, ∫ s in (0 : ℝ)..t,
              (x_star s k - ⟪x_star s i, x_star s k⟫_ℝ • x_star s i)) +
            ∫ s in (0 : ℝ)..t,
              (u_star i s - ⟪u_star i s, x_star s i⟫_ℝ • x_star s i) := by
          have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
          have hii_pair : ∀ k : Fin N, IntervalIntegrable
              (fun s ↦ x_star s k - ⟪x_star s i, x_star s k⟫_ℝ • x_star s i) volume 0 t := fun k ↦
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((((continuous_apply k).comp_continuousOn hx_star_cont).sub
                ((ContinuousOn.inner (𝕜 := ℝ)
                  ((continuous_apply i).comp_continuousOn hx_star_cont)
                  ((continuous_apply k).comp_continuousOn hx_star_cont)).smul
                  ((continuous_apply i).comp_continuousOn hx_star_cont))).mono
                hsub_t).integrableOn_Icc
          have hii_ctrl : IntervalIntegrable
              (fun s ↦ u_star i s - ⟪u_star i s, x_star s i⟫_ℝ • x_star s i) volume 0 t :=
            (intervalIntegrable_of_memLp_two hT.le
              (memLp_sphereProjTerm_aux i hx_star_cont hu_star_adm)).mono_set
              (by rw [uIcc_of_le hT.le, uIcc_of_le ht.1]; exact hsub_t)
          have hsum_ii : IntervalIntegrable
              (fun s ↦ (κ / N) • ∑ k : Fin N,
                (x_star s k - ⟪x_star s i, x_star s k⟫_ℝ • x_star s i)) volume 0 t :=
            (intervalIntegrable_finset_sum_fun fun k _ ↦ hii_pair k).smul (κ / N)
          have hfn_eq : (fun s ↦ firstOrderRHS κ u_star s (x_star s) i) =
              fun s ↦ ((κ / N) • ∑ k : Fin N,
                (x_star s k - ⟪x_star s i, x_star s k⟫_ℝ • x_star s i)) +
              (u_star i s - ⟪u_star i s, x_star s i⟫_ℝ • x_star s i) := by
            funext s; exact firstOrderRHS_apply _ _ _ _ _
          have hf_s := isCaratheodoryLipschitzOn_firstOrderTruncRHS κ hT.le hu_star_adm
          have hii_vec : IntervalIntegrable
              (fun s ↦ firstOrderRHS κ u_star s (x_star s)) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (((hf_s.integrableOn_comp hx_star_cont).congr_fun (fun s hs ↦
                firstOrderTruncRHS_eq_of_norm_le_two κ u_star s fun j ↦ by
                  rw [(isOnSphereConfig_iff _).mp (hx_star_sphere s hs) j]; norm_num)
                measurableSet_Icc).mono_set hsub_t)
          rw [eval_intervalIntegral_fin hii_vec i, hfn_eq,
            intervalIntegral.integral_add hsum_ii hii_ctrl,
            intervalIntegral.integral_smul,
            intervalIntegral.integral_finsetSum fun k _ ↦ hii_pair k]
        simp_rw [hrew_r]
        rw [hrew_lim]
        refine Tendsto.add ?_ ?_
        · refine tendsto_const_nhds.smul (tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_)
          exact tendsto_intervalIntegral_pair_of_unif i k ht.1 ht.2
            (fun r ↦ by
              have h := AbsolutelyContinuousOnInterval.continuousOn'
                ((isFirstOrderSol_iff κ T x₀ (u_seq (χ r)) (x_seq (χ r))).mp (hx_sol (χ r))).1
              rwa [uIcc_of_le hT.le] at h)
            hx_star_cont hx_unif
        · exact tendsto_intervalIntegral_sphereProj_of_weak_tendsto hT.le
            (fun r ↦ by
              have h := AbsolutelyContinuousOnInterval.continuousOn'
                ((isFirstOrderSol_iff κ T x₀ (u_seq (χ r)) (x_seq (χ r))).mp (hx_sol (χ r))).1
              rwa [uIcc_of_le hT.le] at h)
            hx_star_cont hx_unif
            (fun r ↦ hu_adm (χ r)) (fun r j ↦ hu_bdd_i (χ r) j) hu_star_adm
            (fun g hg ↦ (hweak g hg).comp hψ_mono.tendsto_atTop) i ht
      have heq_seq : (fun r ↦ x_seq (χ r) t) =
          fun r ↦ x₀ + ∫ s in (0 : ℝ)..t, firstOrderRHS κ (u_seq (χ r)) s (x_seq (χ r) s) := by
        funext r; exact hx_sol_int (χ r) t ht
      rw [heq_seq] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    have hx_star_sol : IsFirstOrderSol κ T x₀ u_star x_star := by
      have hf_s := isCaratheodoryLipschitzOn_firstOrderTruncRHS κ hT.le hu_star_adm
      have hcongr : IntegrableOn (fun s ↦ firstOrderRHS κ u_star s (x_star s)) (Icc 0 T) := by
        refine (hf_s.integrableOn_comp hx_star_cont).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
        exact firstOrderTruncRHS_eq_of_norm_le_two κ u_star s fun j ↦ by
          rw [(isOnSphereConfig_iff _).mp (hx_star_sphere s hs) j]; norm_num
      have hx_star_0 : x_star 0 = x₀ := by
        simpa using hx_star_int 0 (left_mem_Icc.mpr hT.le)
      have hac_d :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          hT.le hcongr).mpr fun t ht ↦ (hx_star_int t ht).trans (by rw [hx_star_0])
      exact (isFirstOrderSol_iff κ T x₀ u_star x_star).mpr ⟨hac_d.1, hx_star_0, hac_d.2⟩
    refine ⟨u_star, x_star, hu_star_adm, hx_star_sol, fun u x hu hx ↦ ?_⟩
    suffices hle_star : firstOrderCost T lam x_star u_star ≤ J_star from
      hle_star.trans (hJ_le u x hu hx)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcons_lim := tendsto_integral_consensus_cost_of_tendstoUniformlyOn hT.le
      (fun r ↦ by
        have h := AbsolutelyContinuousOnInterval.continuousOn'
          ((isFirstOrderSol_iff κ T x₀ (u_seq (χ r)) (x_seq (χ r))).mp (hx_sol (χ r))).1
        rwa [uIcc_of_le hT.le] at h)
      hx_star_cont hx_unif
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hcons_lim (ε / 3) (by positivity)
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
      ((hψ_mono.tendsto_atTop.eventually (hlsc (ε * (N : ℝ) / (3 * lam)) (by positivity))))
    obtain ⟨R₃, hR₃⟩ := Filter.eventually_atTop.mp
      ((hχ_mono.tendsto_atTop.eventually
        (eventually_atTop.mpr ⟨Nat.ceil (3 / ε), fun k hk ↦ hk⟩)))
    let r : ℕ := max R₁ (max R₂ R₃)
    have hr1 : R₁ ≤ r := le_max_left _ _
    have hr2 : R₂ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hr3 : R₃ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hcont_r : ContinuousOn (x_seq (χ r)) (Icc 0 T) := by
      have h := AbsolutelyContinuousOnInterval.continuousOn'
        ((isFirstOrderSol_iff κ T x₀ (u_seq (χ r)) (x_seq (χ r))).mp (hx_sol (χ r))).1
      rwa [uIcc_of_le hT.le] at h
    have hcost_star_eq := firstOrderCost_eq_split (lam := lam) hT.le hx_star_cont hu_star_adm
    have hcost_r_eq := firstOrderCost_eq_split (lam := lam) hT.le hcont_r (hu_adm (χ r))
    have hcost_r_lt := hcost_lt (χ r)
    dsimp only [χ, Function.comp_apply] at hcons_lim hR₃ hcont_r hcost_r_eq hcost_r_lt
    have hcons_r :
        (∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_star t j - meanPos (x_star t)‖ ^ 2) ≤
        (∫ t in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_seq (φ (ψ r)) t j - meanPos (x_seq (φ (ψ r)) t)‖ ^ 2) +
          ε / 3 := by
      have hd := hR₁ r hr1
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      linarith
    have hu_lsc_r :
        lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_star i t‖ ^ 2) ≤
        lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq (φ (ψ r)) i t‖ ^ 2) +
          ε / 3 := by
      have h1 := hR₂ r hr2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam * (N : ℝ)⁻¹)
      have hcancel : lam * (N : ℝ)⁻¹ * (ε * (N : ℝ) / (3 * lam)) = ε / 3 := by
        field_simp [hlam.ne', hN.ne']
      linarith [hcancel]
    have hinv_le : 1 / ((φ (ψ r) : ℝ) + 1) ≤ ε / 3 := by
      have hceil : 3 / ε ≤ (φ (ψ r) : ℝ) := Nat.ceil_le.mp (hR₃ r hr3)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith [div_mul_cancel₀ (3 : ℝ) hε.ne']
    linarith

end OptimalControl

end Papers.arxiv_2208_05281
