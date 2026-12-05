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
public import Papers.arxiv_2208_05281.SecondOrderAdjoint

import Papers.arxiv_2208_05281.VariationalTools
import Papers.arxiv_2208_05281.SecondOrder
import Papers.arxiv_2208_05281.WeakL2Compactness
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Directional Fréchet Derivative of the Second-Order Cost Functional

Fréchet differentiability of the second-order consensus-plus-energy cost functional `(2.2)` along
admissible control perturbations `u + ε • du`, establishing the representation of the directional
derivative by the exact `L²` gradient `(2.9)` (`secondOrderGrad`) via the corrected backward
adjoint system `(2.8)` for Hui Huang and Hansol Park, *Optimal consensus control models on the
sphere* (`arXiv:2208.05281`, Section 2.1).

## Main declarations

* `Papers.arxiv_2208_05281.secondOrderCost_hasDerivAt_perturbation`: directional Fréchet
  derivative of `secondOrderCost` at `ε = 0` represented by `secondOrderGrad`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Perturbation bounds and Taylor remainder for `secondOrderVelRHS` -/

section VelocityRemainder

private noncomputable def secondOrderCtrlLin {N d : ℕ}
    (x : ℝ → StateVec N d) (du : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  du i t - ⟪du i t, x t i⟫_ℝ • x t i

private noncomputable def secondOrderRemVelRHS {N d : ℕ} (m κ : ℝ)
    (x₁ v₁ u₁ Δx Δv δu : StateVec N d) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -((2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i + (‖Δv i‖ ^ 2) • x₁ i + (‖Δv i‖ ^ 2) • Δx i) -
    (κ / (m * N)) • ∑ j : Fin N,
      (⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i +
        ⟪x₁ i, Δx j⟫_ℝ • Δx i + ⟪Δx i, Δx j⟫_ℝ • Δx i) -
    (⟪δu i, Δx i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δx i +
      ⟪δu i, Δx i⟫_ℝ • Δx i + ⟪u₁ i, Δx i⟫_ℝ • Δx i)

private lemma secondOrderVelRHS_sub_expand {N d : ℕ} (m γ κ : ℝ)
    {x₁ x₂ v₁ v₂ u₁ u₂ : StateVec N d}
    (hx₁ : ∀ j : Fin N, ‖x₁ j‖ = 1) (hx₂ : ∀ j : Fin N, ‖x₂ j‖ = 1) (i : Fin N) :
    secondOrderVelRHS m γ κ (fun j _ ↦ u₂ j) 0 x₂ v₂ i -
        secondOrderVelRHS m γ κ (fun j _ ↦ u₁ j) 0 x₁ v₁ i =
      secondOrderLinVelMap m γ κ (fun _ ↦ x₁) (fun _ ↦ v₁) (fun j _ ↦ u₁ j) 0
          (x₂ - x₁) (v₂ - v₁) i +
        secondOrderCtrlLin (fun _ ↦ x₁) (fun j _ ↦ u₂ j - u₁ j) 0 i +
        secondOrderRemVelRHS m κ x₁ v₁ u₁ (x₂ - x₁) (v₂ - v₁) (u₂ - u₁) i := by
  rw [secondOrderVelRHS_apply, secondOrderVelRHS_apply, secondOrderLinVelMap_def]
  simp only [hx₁, hx₂, one_pow, div_one]
  dsimp only [secondOrderCtrlLin, secondOrderRemVelRHS, Pi.sub_apply]
  have hv_eq :
      (-(‖v₂ i‖ ^ 2) • x₂ i) - (-(‖v₁ i‖ ^ 2) • x₁ i) =
      (-(‖v₁ i‖ ^ 2) • (x₂ i - x₁ i) - (2 * ⟪v₁ i, v₂ i - v₁ i⟫_ℝ) • x₁ i) -
        ((2 * ⟪v₁ i, v₂ i - v₁ i⟫_ℝ) • (x₂ i - x₁ i) +
          (‖v₂ i - v₁ i‖ ^ 2) • x₁ i + (‖v₂ i - v₁ i‖ ^ 2) • (x₂ i - x₁ i)) := by
    have hv_sq : ‖v₂ i‖ ^ 2 =
        ‖v₁ i‖ ^ 2 + 2 * ⟪v₁ i, v₂ i - v₁ i⟫_ℝ + ‖v₂ i - v₁ i‖ ^ 2 := by
      conv_lhs => rw [show v₂ i = v₁ i + (v₂ i - v₁ i) from (add_sub_cancel _ _).symm]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (v₂ i - v₁ i) (v₁ i)]
      ring
    conv_lhs => rw [hv_sq, show x₂ i = x₁ i + (x₂ i - x₁ i) from (add_sub_cancel _ _).symm]
    simp only [neg_add_rev, add_smul, neg_smul, smul_add]
    abel
  have hsum_eq :
      (∑ j : Fin N, (x₂ j - ⟪x₂ i, x₂ j⟫_ℝ • x₂ i)) -
        ∑ j : Fin N, (x₁ j - ⟪x₁ i, x₁ j⟫_ℝ • x₁ i) =
      (∑ j : Fin N,
        ((x₂ j - x₁ j) - ⟪x₂ i - x₁ i, x₁ j⟫_ℝ • x₁ i -
          ⟪x₁ i, x₂ j - x₁ j⟫_ℝ • x₁ i - ⟪x₁ i, x₁ j⟫_ℝ • (x₂ i - x₁ i))) -
      ∑ j : Fin N,
        (⟪x₂ i - x₁ i, x₂ j - x₁ j⟫_ℝ • x₁ i +
          ⟪x₂ i - x₁ i, x₁ j⟫_ℝ • (x₂ i - x₁ i) +
          ⟪x₁ i, x₂ j - x₁ j⟫_ℝ • (x₂ i - x₁ i) +
          ⟪x₂ i - x₁ i, x₂ j - x₁ j⟫_ℝ • (x₂ i - x₁ i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [show x₂ j = x₁ j + (x₂ j - x₁ j) from (add_sub_cancel _ _).symm,
      show x₂ i = x₁ i + (x₂ i - x₁ i) from (add_sub_cancel _ _).symm]
    rw [inner_add_left, inner_add_right, inner_add_right, add_smul, add_smul, add_smul,
      smul_add, smul_add, smul_add, smul_add]; abel
  have hctrl_eq :
      (u₂ i - ⟪u₂ i, x₂ i⟫_ℝ • x₂ i) - (u₁ i - ⟪u₁ i, x₁ i⟫_ℝ • x₁ i) =
      ((u₂ i - u₁ i) - ⟪u₂ i - u₁ i, x₁ i⟫_ℝ • x₁ i -
        ⟪u₁ i, x₂ i - x₁ i⟫_ℝ • x₁ i - ⟪u₁ i, x₁ i⟫_ℝ • (x₂ i - x₁ i)) -
      (⟪u₂ i - u₁ i, x₂ i - x₁ i⟫_ℝ • x₁ i +
        ⟪u₂ i - u₁ i, x₁ i⟫_ℝ • (x₂ i - x₁ i) +
        ⟪u₂ i - u₁ i, x₂ i - x₁ i⟫_ℝ • (x₂ i - x₁ i) +
        ⟪u₁ i, x₂ i - x₁ i⟫_ℝ • (x₂ i - x₁ i)) := by
    conv_lhs => rw [show u₂ i = u₁ i + (u₂ i - u₁ i) from (add_sub_cancel _ _).symm,
      show x₂ i = x₁ i + (x₂ i - x₁ i) from (add_sub_cancel _ _).symm]
    rw [inner_add_left, inner_add_right, inner_add_right, add_smul, add_smul, add_smul,
      smul_add, smul_add, smul_add, smul_add]; abel
  calc (-(‖v₂ i‖ ^ 2) • x₂ i - (γ / m) • v₂ i +
          (κ / (m * N)) • ∑ j : Fin N, (x₂ j - ⟪x₂ i, x₂ j⟫_ℝ • x₂ i) +
          (u₂ i - ⟪u₂ i, x₂ i⟫_ℝ • x₂ i)) -
        (-(‖v₁ i‖ ^ 2) • x₁ i - (γ / m) • v₁ i +
          (κ / (m * N)) • ∑ j : Fin N, (x₁ j - ⟪x₁ i, x₁ j⟫_ℝ • x₁ i) +
          (u₁ i - ⟪u₁ i, x₁ i⟫_ℝ • x₁ i))
    _ = ((-(‖v₂ i‖ ^ 2) • x₂ i) - (-(‖v₁ i‖ ^ 2) • x₁ i)) -
          (γ / m) • (v₂ i - v₁ i) +
          (κ / (m * N)) • ((∑ j : Fin N, (x₂ j - ⟪x₂ i, x₂ j⟫_ℝ • x₂ i)) -
            ∑ j : Fin N, (x₁ j - ⟪x₁ i, x₁ j⟫_ℝ • x₁ i)) +
          ((u₂ i - ⟪u₂ i, x₂ i⟫_ℝ • x₂ i) - (u₁ i - ⟪u₁ i, x₁ i⟫_ℝ • x₁ i)) := by
        rw [smul_sub, smul_sub]; abel
    _ = _ := by rw [hv_eq, hsum_eq, hctrl_eq]; simp only [smul_sub]; abel

private lemma norm_secondOrderRemVelRHS_le {N d : ℕ} {m κ Mv : ℝ}
    (hm : 0 < m) (hMv : 0 ≤ Mv)
    {x₁ v₁ u₁ Δx Δv δu : StateVec N d}
    (hx₁ : ∀ j : Fin N, ‖x₁ j‖ = 1) (hv₁ : ∀ j : Fin N, ‖v₁ j‖ ≤ Mv)
    (hΔx : ∀ j : Fin N, ‖Δx j‖ ≤ 2) :
    ‖secondOrderRemVelRHS m κ x₁ v₁ u₁ Δx Δv δu‖ ≤
      (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u₁ j‖) * ‖(Δx, Δv)‖ ^ 2 +
        4 * (∑ j : Fin N, ‖δu j‖) * ‖(Δx, Δv)‖ := by
  let Δ : StateVec N d × StateVec N d := (Δx, Δv)
  have hΔx_le : ‖Δx‖ ≤ ‖Δ‖ := norm_fst_le Δ
  have hΔv_le : ‖Δv‖ ≤ ‖Δ‖ := norm_snd_le Δ
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [secondOrderRemVelRHS]
  have hΔxi : ‖Δx i‖ ≤ ‖Δ‖ := (norm_le_pi_norm Δx i).trans hΔx_le
  have hΔvi : ‖Δv i‖ ≤ ‖Δ‖ := (norm_le_pi_norm Δv i).trans hΔv_le
  have hx1_le : ∀ j : Fin N, ‖x₁ j‖ ≤ 1 := fun j ↦ (hx₁ j).le
  have hpart_v :
      ‖(2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i + (‖Δv i‖ ^ 2) • x₁ i + (‖Δv i‖ ^ 2) • Δx i‖ ≤
        (2 * Mv + 3) * ‖Δ‖ ^ 2 := by
    have a1 : ‖(2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i‖ ≤ 2 * Mv * ‖Δ‖ ^ 2 := by
      rw [mul_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h := norm_inner_smul_le (v₁ i) (Δv i) (Δx i) (hv₁ i) hΔvi hΔxi
      linarith
    have a2 : ‖(‖Δv i‖ ^ 2) • x₁ i‖ ≤ ‖Δ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), hx₁ i, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) hΔvi 2
    have a3 : ‖(‖Δv i‖ ^ 2) • Δx i‖ ≤ 2 * ‖Δ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖Δv i‖ ^ 2 * ‖Δx i‖ ≤ ‖Δ‖ ^ 2 * 2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔvi 2) (hΔx i) (norm_nonneg _)
              (sq_nonneg _)
        _ = 2 * ‖Δ‖ ^ 2 := by ring
    calc _ ≤ ‖(2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i + (‖Δv i‖ ^ 2) • x₁ i‖ +
            ‖(‖Δv i‖ ^ 2) • Δx i‖ := norm_add_le _ _
      _ ≤ ‖(2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i‖ + ‖(‖Δv i‖ ^ 2) • x₁ i‖ +
            ‖(‖Δv i‖ ^ 2) • Δx i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (2 * Mv + 3) * ‖Δ‖ ^ 2 := by linarith
  have hk_term : ∀ j : Fin N,
      ‖⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i +
        ⟪x₁ i, Δx j⟫_ℝ • Δx i + ⟪Δx i, Δx j⟫_ℝ • Δx i‖ ≤ 5 * ‖Δ‖ ^ 2 := fun j ↦ by
    have hΔxj := (norm_le_pi_norm Δx j).trans hΔx_le
    have t1 := norm_inner_smul_le (Δx i) (Δx j) (x₁ i) hΔxi hΔxj (hx1_le i)
    have t2 := norm_inner_smul_le (Δx i) (x₁ j) (Δx i) hΔxi (hx1_le j) hΔxi
    have t3 := norm_inner_smul_le (x₁ i) (Δx j) (Δx i) (hx1_le i) hΔxj hΔxi
    have t4 := norm_inner_smul_le (Δx i) (Δx j) (Δx i) hΔxi hΔxj (hΔx i)
    calc _ ≤ ‖⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i + ⟪x₁ i, Δx j⟫_ℝ • Δx i‖ +
            ‖⟪Δx i, Δx j⟫_ℝ • Δx i‖ := norm_add_le _ _
      _ ≤ ‖⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i‖ + ‖⟪x₁ i, Δx j⟫_ℝ • Δx i‖ +
            ‖⟪Δx i, Δx j⟫_ℝ • Δx i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖⟪Δx i, Δx j⟫_ℝ • x₁ i‖ + ‖⟪Δx i, x₁ j⟫_ℝ • Δx i‖ + ‖⟪x₁ i, Δx j⟫_ℝ • Δx i‖ +
            ‖⟪Δx i, Δx j⟫_ℝ • Δx i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 5 * ‖Δ‖ ^ 2 := by linarith
  have hpart_k :
      ‖(κ / (m * N)) • ∑ j : Fin N,
          (⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i +
            ⟪x₁ i, Δx j⟫_ℝ • Δx i + ⟪Δx i, Δx j⟫_ℝ • Δx i)‖ ≤
        5 * (|κ| / m) * ‖Δ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ / (m * (N : ℝ))| * ‖∑ j : Fin N, _‖
      _ ≤ |κ / (m * (N : ℝ))| * ∑ j : Fin N,
            ‖⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i +
              ⟪x₁ i, Δx j⟫_ℝ • Δx i + ⟪Δx i, Δx j⟫_ℝ • Δx i‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |κ / (m * (N : ℝ))| * ∑ _j : Fin N, (5 * ‖Δ‖ ^ 2) := by
          gcongr with j _; exact hk_term j
      _ = (|κ / (m * (N : ℝ))| * (N : ℝ)) * (5 * ‖Δ‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (|κ| / m) * (5 * ‖Δ‖ ^ 2) := by gcongr; exact abs_div_mul_nat_mul_le hm κ N
      _ = 5 * (|κ| / m) * ‖Δ‖ ^ 2 := by ring
  have hpart_u :
      ‖⟪δu i, Δx i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δx i +
        ⟪δu i, Δx i⟫_ℝ • Δx i + ⟪u₁ i, Δx i⟫_ℝ • Δx i‖ ≤
        (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 + 4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ := by
    have hδu_sum : ‖δu i‖ ≤ ∑ j : Fin N, ‖δu j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (δu j)) (Finset.mem_univ i)
    have hu1_sum : ‖u₁ i‖ ≤ ∑ j : Fin N, ‖u₁ j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (u₁ j)) (Finset.mem_univ i)
    have c1 := norm_inner_smul_le (δu i) (Δx i) (x₁ i) le_rfl hΔxi (hx1_le i)
    have c2 := norm_inner_smul_le (δu i) (x₁ i) (Δx i) le_rfl (hx1_le i) hΔxi
    have c3 := norm_inner_smul_le (δu i) (Δx i) (Δx i) le_rfl hΔxi (hΔx i)
    have c4 := norm_inner_smul_le (u₁ i) (Δx i) (Δx i) le_rfl hΔxi hΔxi
    calc _ ≤ ‖⟪δu i, Δx i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δx i + ⟪δu i, Δx i⟫_ℝ • Δx i‖ +
            ‖⟪u₁ i, Δx i⟫_ℝ • Δx i‖ := norm_add_le _ _
      _ ≤ ‖⟪δu i, Δx i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δx i‖ + ‖⟪δu i, Δx i⟫_ℝ • Δx i‖ +
            ‖⟪u₁ i, Δx i⟫_ℝ • Δx i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖⟪δu i, Δx i⟫_ℝ • x₁ i‖ + ‖⟪δu i, x₁ i⟫_ℝ • Δx i‖ + ‖⟪δu i, Δx i⟫_ℝ • Δx i‖ +
            ‖⟪u₁ i, Δx i⟫_ℝ • Δx i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * ‖δu i‖ * ‖Δ‖ + ‖u₁ i‖ * ‖Δ‖ ^ 2 := by linarith
      _ ≤ (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 + 4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ := by
          have : ‖δu i‖ * ‖Δ‖ ≤ (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right hδu_sum (norm_nonneg _)
          have : ‖u₁ i‖ * ‖Δ‖ ^ 2 ≤ (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hu1_sum (sq_nonneg _)
          linarith
  calc _ ≤ ‖-((2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i + (‖Δv i‖ ^ 2) • x₁ i + (‖Δv i‖ ^ 2) • Δx i) -
            (κ / (m * N)) • ∑ j : Fin N,
              (⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i +
                ⟪x₁ i, Δx j⟫_ℝ • Δx i + ⟪Δx i, Δx j⟫_ℝ • Δx i)‖ +
          ‖⟪δu i, Δx i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δx i +
            ⟪δu i, Δx i⟫_ℝ • Δx i + ⟪u₁ i, Δx i⟫_ℝ • Δx i‖ := norm_sub_le _ _
    _ ≤ ‖(2 * ⟪v₁ i, Δv i⟫_ℝ) • Δx i + (‖Δv i‖ ^ 2) • x₁ i + (‖Δv i‖ ^ 2) • Δx i‖ +
          ‖(κ / (m * N)) • ∑ j : Fin N,
            (⟪Δx i, Δx j⟫_ℝ • x₁ i + ⟪Δx i, x₁ j⟫_ℝ • Δx i +
              ⟪x₁ i, Δx j⟫_ℝ • Δx i + ⟪Δx i, Δx j⟫_ℝ • Δx i)‖ +
          ‖⟪δu i, Δx i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δx i +
            ⟪δu i, Δx i⟫_ℝ • Δx i + ⟪u₁ i, Δx i⟫_ℝ • Δx i‖ := by
        gcongr; exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
    _ ≤ (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 +
          4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ := by linarith

private lemma norm_secondOrderCtrlLin_le {N d : ℕ}
    {x : StateVec N d} (hx : IsOnSphereConfig x) (w : StateVec N d) :
    ‖secondOrderCtrlLin (fun _ ↦ x) (fun i _ ↦ w i) 0‖ ≤ 2 * ∑ j : Fin N, ‖w j‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [secondOrderCtrlLin]
  have hx1 : ‖x i‖ = 1 := (isOnSphereConfig_iff _).mp hx i
  have h1 := norm_inner_smul_le (w i) (x i) (x i) le_rfl hx1.le hx1.le
  calc ‖w i - ⟪w i, x i⟫_ℝ • x i‖ ≤ ‖w i‖ + ‖⟪w i, x i⟫_ℝ • x i‖ := norm_sub_le _ _
    _ ≤ ‖w i‖ + ‖w i‖ * 1 * 1 := by linarith
    _ = 2 * ‖w i‖ := by ring
    _ ≤ 2 * ∑ j : Fin N, ‖w j‖ := by
        gcongr; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_univ i)

private lemma isAdmissibleControl_pert_so {N d : ℕ} {T : ℝ}
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du) (ε : ℝ) :
    IsAdmissibleControl T (fun i t ↦ u i t + ε • du i t) :=
  (isAdmissibleControl_iff T _).mpr fun i ↦
    ((isAdmissibleControl_iff T u).mp hu i).add
      (((isAdmissibleControl_iff T du).mp hdu i).const_smul ε)

private lemma tangent_and_vel_bound_of_isSecondOrderSol {N d : ℕ} {m γ κ T : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T)
    {x₀ v₀ : StateVec N d} (hinit : IsTangentConfig x₀ v₀)
    {w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hw : IsAdmissibleControl T w)
    {x v : ℝ → StateVec N d} (hx : IsSecondOrderSol m γ κ T x₀ v₀ w x v) :
    (∀ t ∈ Icc (0 : ℝ) T, IsTangentConfig (x t) (v t)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N,
      ‖v t i‖ ≤ ‖v₀ i‖ + (|κ| / m) * T +
        Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖w i s‖ ^ 2)) := by
  obtain ⟨x_u, v_u, _, htan_u, hvel_u, huniq_u⟩ :=
    secondOrder_existsUnique_global (κ := κ) hm hγ hT hinit hw
  have huniq := huniq_u x v hx
  refine ⟨fun t ht ↦ ?_, fun t ht i ↦ ?_⟩
  · rw [huniq.1 ht, huniq.2 ht]; exact htan_u t ht
  · rw [huniq.2 ht]; exact hvel_u t ht i

private lemma secondOrder_perturbation_state_bound {N d : ℕ} {m γ κ T : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T)
    {x₀ v₀ : StateVec N d} (hinit : IsTangentConfig x₀ v₀)
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du)
    {x v : ℝ → StateVec N d} (hx : IsSecondOrderSol m γ κ T x₀ v₀ u x v) :
    ∃ (Mv C₁ : ℝ), 0 ≤ Mv ∧ 0 ≤ C₁ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, ‖v t i‖ ≤ Mv) ∧
      ∀ (ε : ℝ), |ε| ≤ 1 →
        ∀ (x_ε v_ε : ℝ → StateVec N d),
          IsSecondOrderSol m γ κ T x₀ v₀ (fun i t ↦ u i t + ε • du i t) x_ε v_ε →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, ‖v_ε t i‖ ≤ Mv) ∧
          (∀ t ∈ Icc (0 : ℝ) T, ‖(x_ε t - x t, v_ε t - v t)‖ ≤ C₁ * |ε|) := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  obtain ⟨hxtan, hxvel⟩ := tangent_and_vel_bound_of_isSecondOrderSol hm hγ hT hinit hu hx
  obtain ⟨hx_ac, hv_ac, hx0, hv0, _, hderiv⟩ := (isSecondOrderSol_iff m γ κ T x₀ v₀ u x v).mp hx
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hu' j))
  have hdu_int : ∀ j : Fin N, IntegrableOn (du j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hdu' j))
  let Mv : ℝ := 1 + ∑ i : Fin N,
    (‖v₀ i‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt
      (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2))
  have hMv_nn : 0 ≤ Mv := by
    dsimp only [Mv]
    have hs : 0 ≤ ∑ i : Fin N,
        (‖v₀ i‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt
          (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2)) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  have hv_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, ‖v t i‖ ≤ Mv := fun t ht i ↦ by
    have h1 := hxvel t ht i
    have h2 : ∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2 ≤
        2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2 := by
      have ha : 0 ≤ ∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
      have hb : 0 ≤ ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
      linarith
    have h3 : Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤
        Real.sqrt (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2) :=
      Real.sqrt_le_sqrt h2
    have h4 : ‖v₀ i‖ + (|κ| / m) * T +
        Real.sqrt T * Real.sqrt (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2) ≤ Mv := by
      dsimp only [Mv]
      have hle := Finset.single_le_sum
        (f := fun j : Fin N ↦ ‖v₀ j‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt
          (2 * (∫ s in (0 : ℝ)..T, ‖u j s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du j s‖ ^ 2))
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
      linarith
    have hmul : Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤
        Real.sqrt T * Real.sqrt (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg T)
    linarith
  let R_unif : ℝ := 2 + 2 * Mv
  let C_A : ℝ := 1 + Mv ^ 2 + 4 * (|κ| / m) + 2 * Mv + |γ| / m
  let L₁ : ℝ → ℝ := fun t ↦
    C_A + (2 * Mv + 3 + 5 * (|κ| / m)) * R_unif + (2 + R_unif) * ∑ j : Fin N, ‖u j t‖
  let g₁ : ℝ → ℝ := fun t ↦ ∑ j : Fin N, ‖du j t‖
  have hL₁_int : IntegrableOn L₁ (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul (2 + R_unif))
  have hg₁_int : IntegrableOn g₁ (Icc 0 T) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hdu_int j).norm
  let C₁ : ℝ := ((2 + 4 * R_unif) * ∫ s in (0 : ℝ)..T, g₁ s) * Real.exp (∫ s in (0 : ℝ)..T, L₁ s)
  have hC₁_nn : 0 ≤ C₁ := by
    dsimp only [C₁]
    have hg0 : 0 ≤ ∫ s in (0 : ℝ)..T, g₁ s :=
      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    exact mul_nonneg (mul_nonneg (by positivity) hg0) (Real.exp_pos _).le
  refine ⟨Mv, C₁, hMv_nn, hC₁_nn, hv_bdd, fun ε hε1 x_ε v_ε hx_ε ↦ ?_⟩
  have hu_ε := isAdmissibleControl_pert_so hu hdu ε
  obtain ⟨hxetan, hxevel⟩ := tangent_and_vel_bound_of_isSecondOrderSol hm hγ hT hinit hu_ε hx_ε
  have hve_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, ‖v_ε t i‖ ≤ Mv := fun t ht i ↦ by
    have h1 := hxevel t ht i
    have hii1 : IntervalIntegrable (fun s ↦ ‖u i s + ε • du i s‖ ^ 2) volume 0 T :=
      intervalIntegrable_norm_sq_of_memLp_two hT.le ((isAdmissibleControl_iff T _).mp hu_ε i)
    have hii2 : IntervalIntegrable (fun s ↦ 2 * ‖u i s‖ ^ 2 + 2 * ‖du i s‖ ^ 2) volume 0 T :=
      ((intervalIntegrable_norm_sq_of_memLp_two hT.le (hu' i)).const_mul 2).add
        ((intervalIntegrable_norm_sq_of_memLp_two hT.le (hdu' i)).const_mul 2)
    have hint_le : ∫ s in (0 : ℝ)..T, ‖u i s + ε • du i s‖ ^ 2 ≤
        2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2 := by
      have hpt : ∀ s : ℝ, ‖u i s + ε • du i s‖ ^ 2 ≤ 2 * ‖u i s‖ ^ 2 + 2 * ‖du i s‖ ^ 2 :=
        fun s ↦ by
        have htri : ‖u i s + ε • du i s‖ ≤ ‖u i s‖ + ‖du i s‖ := by
          calc ‖u i s + ε • du i s‖ ≤ ‖u i s‖ + ‖ε • du i s‖ := norm_add_le _ _
            _ = ‖u i s‖ + |ε| * ‖du i s‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖u i s‖ + 1 * ‖du i s‖ := by gcongr
            _ = ‖u i s‖ + ‖du i s‖ := by ring
        have hsq : ‖u i s + ε • du i s‖ ^ 2 ≤ (‖u i s‖ + ‖du i s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖u i s‖ - ‖du i s‖)]
      calc ∫ s in (0 : ℝ)..T, ‖u i s + ε • du i s‖ ^ 2
        _ ≤ ∫ s in (0 : ℝ)..T, (2 * ‖u i s‖ ^ 2 + 2 * ‖du i s‖ ^ 2) :=
            intervalIntegral.integral_mono_on hT.le hii1 hii2 fun s _ ↦ hpt s
        _ = 2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2 := by
            rw [intervalIntegral.integral_add
              ((intervalIntegrable_norm_sq_of_memLp_two hT.le (hu' i)).const_mul 2)
              ((intervalIntegrable_norm_sq_of_memLp_two hT.le (hdu' i)).const_mul 2),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s + ε • du i s‖ ^ 2) ≤
        Real.sqrt (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2) :=
      Real.sqrt_le_sqrt hint_le
    have h4 : ‖v₀ i‖ + (|κ| / m) * T +
        Real.sqrt T * Real.sqrt (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2) ≤ Mv := by
      dsimp only [Mv]
      have hle := Finset.single_le_sum
        (f := fun j : Fin N ↦ ‖v₀ j‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt
          (2 * (∫ s in (0 : ℝ)..T, ‖u j s‖ ^ 2) + 2 * ∫ s in (0 : ℝ)..T, ‖du j s‖ ^ 2))
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
      linarith
    have hmul : Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s + ε • du i s‖ ^ 2) ≤
        Real.sqrt T * Real.sqrt (2 * (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..T, ‖du i s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg T)
    linarith
  refine ⟨hve_bdd, fun t ht ↦ ?_⟩
  obtain ⟨hxe_ac, hve_ac, hxe0, hve0, _, hderiv_e⟩ :=
    (isSecondOrderSol_iff m γ κ T x₀ v₀ (fun i s ↦ u i s + ε • du i s) x_ε v_ε).mp hx_ε
  let e : ℝ → StateVec N d × StateVec N d := fun s ↦ (x_ε s - x s, v_ε s - v s)
  let de : ℝ → StateVec N d × StateVec N d := fun s ↦
    (v_ε s - v s,
      secondOrderVelRHS m γ κ (fun i τ ↦ u i τ + ε • du i τ) s (x_ε s) (v_ε s) -
        secondOrderVelRHS m γ κ u s (x s) (v s))
  have he_ac : AbsolutelyContinuousOnInterval e 0 T := (hxe_ac.sub hx_ac).prodMk (hve_ac.sub hv_ac)
  have he0 : e 0 = 0 := by simp [e, hxe0, hx0, hve0, hv0]
  have he_d : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt e (de s) s := by
    filter_upwards [hderiv_e, hderiv] with s h1 h2
    exact (h1.1.sub h2.1).prodMk (h1.2.sub h2.2)
  have hbound : ∀ s ∈ Icc 0 T, ‖de s‖ ≤ L₁ s * ‖e s‖ + ((2 + 4 * R_unif) * |ε|) * g₁ s := by
    intro s hs
    have hx_s1 : ∀ j : Fin N, ‖x s j‖ = 1 :=
      fun j ↦ (((isTangentConfig_iff _ _).mp (hxtan s hs)) j).1
    have hxe_s1 : ∀ j : Fin N, ‖x_ε s j‖ = 1 := fun j ↦
      (((isTangentConfig_iff _ _).mp (hxetan s hs)) j).1
    have hΔx_le2 : ∀ j : Fin N, ‖x_ε s j - x s j‖ ≤ 2 := fun j ↦ by
      calc ‖x_ε s j - x s j‖ ≤ ‖x_ε s j‖ + ‖x s j‖ := norm_sub_le _ _
        _ = 2 := by rw [hxe_s1 j, hx_s1 j]; norm_num
    have hΔ_le_R : ‖e s‖ ≤ R_unif := by
      have h1 : ‖x_ε s - x s‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hΔx_le2
      have h2 : ‖v_ε s - v s‖ ≤ 2 * Mv := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        calc ‖v_ε s j - v s j‖ ≤ ‖v_ε s j‖ + ‖v s j‖ := norm_sub_le _ _
          _ ≤ Mv + Mv := add_le_add (hve_bdd s hs j) (hv_bdd s hs j)
          _ = 2 * Mv := by ring
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg (v_ε s - v s)]) (by linarith)
    have hvec : (de s).2 =
        secondOrderLinVelMap m γ κ (fun _ ↦ x s) (fun _ ↦ v s) (fun j _ ↦ u j s) 0
            (x_ε s - x s) (v_ε s - v s) +
          secondOrderCtrlLin (fun _ ↦ x s) (fun j _ ↦ ε • du j s) 0 +
          secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
            (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s) := by
      funext i
      have hexp := secondOrderVelRHS_sub_expand m γ κ hx_s1 hxe_s1 (v₁ := v s) (v₂ := v_ε s)
        (u₁ := fun j ↦ u j s) (u₂ := fun j ↦ u j s + ε • du j s) i
      simp only [secondOrderVelRHS_apply] at hexp
      simp only [de, Pi.sub_apply, Pi.add_apply, secondOrderVelRHS_apply]
      rw [hexp]
      have hu_diff : (fun j ↦ u j s + ε • du j s) - (fun j ↦ u j s) = fun j ↦ ε • du j s := by
        funext j; exact add_sub_cancel_left _ _
      rw [hu_diff]
      simp only [add_sub_cancel_left]
    have hlin := norm_secondOrderLinVelMap_le (γ := γ) (κ := κ) hm zero_le_one hMv_nn
      (fun j ↦ (hx_s1 j).le) (hv_bdd s hs) (fun j ↦ u j s) (x_ε s - x s) (v_ε s - v s)
    have hlin' :
        ‖secondOrderLinVelMap m γ κ (fun _ ↦ x s) (fun _ ↦ v s) (fun j _ ↦ u j s) 0
          (x_ε s - x s) (v_ε s - v s)‖ ≤
          ((C_A - 1) + 2 * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ := by
      have h1 : ‖x_ε s - x s‖ ≤ ‖e s‖ := norm_fst_le (e s)
      have h2 : ‖v_ε s - v s‖ ≤ ‖e s‖ := norm_snd_le (e s)
      have hA_eq : Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) + 2 * 1 * ∑ j : Fin N, ‖u j s‖ =
          Mv ^ 2 + 4 * (|κ| / m) + 2 * ∑ j : Fin N, ‖u j s‖ := by ring
      have hc1 : 0 ≤ Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) +
          2 * 1 * ∑ j : Fin N, ‖u j s‖ := by positivity
      have hc2 : 0 ≤ 2 * Mv * 1 + |γ| / m := by positivity
      calc _ ≤ (Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) + 2 * 1 * ∑ j : Fin N, ‖u j s‖) *
              ‖x_ε s - x s‖ + (2 * Mv * 1 + |γ| / m) * ‖v_ε s - v s‖ := hlin
        _ ≤ (Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) + 2 * 1 * ∑ j : Fin N, ‖u j s‖) *
              ‖e s‖ + (2 * Mv * 1 + |γ| / m) * ‖e s‖ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)
        _ = ((C_A - 1) + 2 * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ := by dsimp only [C_A]; ring
    have hctrl : ‖secondOrderCtrlLin (fun _ ↦ x s) (fun j _ ↦ ε • du j s) 0‖ ≤
        2 * |ε| * g₁ s := by
      have h := norm_secondOrderCtrlLin_le ((isOnSphereConfig_iff _).mpr hx_s1) (fun j ↦ ε • du j s)
      have hsum : (∑ j : Fin N, ‖ε • du j s‖) = |ε| * g₁ s := by
        dsimp only [g₁]; simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
      linarith
    have hrem := norm_secondOrderRemVelRHS_le (m := m) (κ := κ) hm hMv_nn hx_s1 (hv_bdd s hs)
      hΔx_le2 (u₁ := fun j ↦ u j s) (Δv := v_ε s - v s) (δu := fun j ↦ ε • du j s)
    have hsum_du : (∑ j : Fin N, ‖ε • du j s‖) = |ε| * g₁ s := by
      dsimp only [g₁]; simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
    have hrem' :
        ‖secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
            (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s)‖ ≤
          (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) * R_unif * ‖e s‖ +
            4 * R_unif * |ε| * g₁ s := by
      rw [hsum_du] at hrem
      have hsq : ‖e s‖ ^ 2 ≤ R_unif * ‖e s‖ := by
        rw [sq, mul_comm]; exact mul_le_mul_of_nonneg_right hΔ_le_R (norm_nonneg _)
      have h4 : 4 * (|ε| * g₁ s) * ‖e s‖ ≤ 4 * R_unif * |ε| * g₁ s := by
        calc 4 * (|ε| * g₁ s) * ‖e s‖ ≤ 4 * (|ε| * g₁ s) * R_unif := by
              have hnn : 0 ≤ 4 * (|ε| * g₁ s) := by
                have : 0 ≤ g₁ s := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
                positivity
              exact mul_le_mul_of_nonneg_left hΔ_le_R hnn
          _ = 4 * R_unif * |ε| * g₁ s := by ring
      have hc : 0 ≤ 2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖ := by positivity
      calc _ ≤ (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) * ‖e s‖ ^ 2 +
              4 * (|ε| * g₁ s) * ‖e s‖ := hrem
        _ ≤ (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) * (R_unif * ‖e s‖) +
              4 * R_unif * |ε| * g₁ s := add_le_add (mul_le_mul_of_nonneg_left hsq hc) h4
        _ = (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) * R_unif * ‖e s‖ +
              4 * R_unif * |ε| * g₁ s := by ring
    have hde2 : ‖(de s).2‖ ≤
        ((C_A - 1) + (2 * Mv + 3 + 5 * (|κ| / m)) * R_unif + (2 + R_unif) * ∑ j : Fin N, ‖u j s‖) *
            ‖e s‖ +
          ((2 + 4 * R_unif) * |ε|) * g₁ s := by
      calc ‖(de s).2‖
        _ ≤ ‖secondOrderLinVelMap m γ κ (fun _ ↦ x s) (fun _ ↦ v s) (fun j _ ↦ u j s) 0
                (x_ε s - x s) (v_ε s - v s) +
              secondOrderCtrlLin (fun _ ↦ x s) (fun j _ ↦ ε • du j s) 0‖ +
              ‖secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
                (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s)‖ := by
            rw [hvec]; exact norm_add_le _ _
        _ ≤ ‖secondOrderLinVelMap m γ κ (fun _ ↦ x s) (fun _ ↦ v s) (fun j _ ↦ u j s) 0
                (x_ε s - x s) (v_ε s - v s)‖ +
              ‖secondOrderCtrlLin (fun _ ↦ x s) (fun j _ ↦ ε • du j s) 0‖ +
              ‖secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
                (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((C_A - 1) + 2 * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ + 2 * |ε| * g₁ s +
              ((2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) * R_unif * ‖e s‖ +
                4 * R_unif * |ε| * g₁ s) := by linarith
        _ = _ := by ring
    have hde1 : ‖(de s).1‖ ≤ 1 * ‖e s‖ := by
      rw [one_mul]; exact norm_snd_le (e s)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hg_nn : 0 ≤ ((2 + 4 * R_unif) * |ε|) * g₁ s :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hL1 : 1 ≤ L₁ s := by
        dsimp only [L₁, C_A]
        have hu_nn : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hrest : 0 ≤ Mv ^ 2 + 4 * (|κ| / m) + 2 * Mv + |γ| / m +
            (2 * Mv + 3 + 5 * (|κ| / m)) * R_unif + (2 + R_unif) * ∑ j : Fin N, ‖u j s‖ := by
          positivity
        linarith
      calc ‖(de s).1‖ ≤ 1 * ‖e s‖ := hde1
        _ ≤ L₁ s * ‖e s‖ := mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)
        _ ≤ L₁ s * ‖e s‖ + ((2 + 4 * R_unif) * |ε|) * g₁ s := le_add_of_nonneg_right hg_nn
    · calc ‖(de s).2‖ ≤ ((C_A - 1) + (2 * Mv + 3 + 5 * (|κ| / m)) * R_unif +
              (2 + R_unif) * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ +
            ((2 + 4 * R_unif) * |ε|) * g₁ s := hde2
        _ ≤ L₁ s * ‖e s‖ + ((2 + 4 * R_unif) * |ε|) * g₁ s := by
            gcongr; dsimp only [L₁]; linarith
  have hgron := gronwall_of_ac_deriv_bound hT.le (by positivity : 0 ≤ (2 + 4 * R_unif) * |ε|)
    he_ac he0 he_d hL₁_int hg₁_int
    (fun s ↦ by
      dsimp only [L₁, C_A]
      have hu_nn : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hbound t ht
  calc ‖(x_ε t - x t, v_ε t - v t)‖
    _ ≤ ((2 + 4 * R_unif) * |ε| * ∫ s in (0 : ℝ)..T, g₁ s) * Real.exp (∫ s in (0 : ℝ)..T, L₁ s) :=
        hgron
    _ = C₁ * |ε| := by dsimp only [C₁]; ring

end VelocityRemainder

/-! ### Linearized phase-space variational approximation -/

section VariationalApprox

private lemma integrableOn_secondOrderCtrlLin_phase {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → StateVec N d} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_sp : ∀ t ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x t))
    {du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hdu : IsAdmissibleControl T du) :
    IntegrableOn (fun t ↦ toPhase ((0 : StateVec N d), secondOrderCtrlLin x du t)) (Icc 0 T) := by
  let singleCLM := fun i : Fin N ↦
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  have hdu_int : ∀ j : Fin N, IntegrableOn (du j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_of_memLp_two hT (hdu' j))
  have hmeas_snd : AEStronglyMeasurable (secondOrderCtrlLin x du)
      (volume.restrict (Icc 0 T)) := by
    have heq : secondOrderCtrlLin x du =
        fun t ↦ ∑ i : Fin N, singleCLM i (secondOrderCtrlLin x du t i) := by
      funext t j
      rw [Finset.sum_apply]
      simp [singleCLM, ContinuousLinearMap.single_apply, Pi.single_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    refine (singleCLM i).continuous.comp_aestronglyMeasurable ?_
    have hxm : AEStronglyMeasurable (fun t ↦ x t i) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply i).comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc
    exact (hdu' i).aestronglyMeasurable.sub
      (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂
        (hdu' i).aestronglyMeasurable hxm).smul hxm)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ toPhase ((0 : StateVec N d), secondOrderCtrlLin x du t))
      (volume.restrict (Icc 0 T)) := by
    let inrL := ContinuousLinearMap.inr ℝ (StateVec N d) (StateVec N d)
    have heq : (fun t ↦ toPhase ((0 : StateVec N d), secondOrderCtrlLin x du t)) =
        fun t ↦ toPhase (inrL (secondOrderCtrlLin x du t)) := by
      funext t; rfl
    rw [heq]
    exact (toPhase.toContinuousLinearMap.comp inrL).continuous.comp_aestronglyMeasurable hmeas_snd
  refine (((integrable_finsetSum Finset.univ fun j _ ↦ (hdu_int j).norm).const_mul 2).const_mul
    (Real.sqrt N)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc ‖toPhase ((0 : StateVec N d), secondOrderCtrlLin x du t)‖
    _ ≤ Real.sqrt N * (‖(0 : StateVec N d)‖ + ‖secondOrderCtrlLin x du t‖) :=
        norm_toPhase_le _ _
    _ = Real.sqrt N * ‖secondOrderCtrlLin x du t‖ := by rw [norm_zero, zero_add]
    _ ≤ Real.sqrt N * (2 * ∑ j : Fin N, ‖du j t‖) :=
        mul_le_mul_of_nonneg_left
          (norm_secondOrderCtrlLin_le (hx_sp t ht) (fun j ↦ du j t)) (Real.sqrt_nonneg N)
    _ = Real.sqrt N * (2 * ∑ j : Fin N, ‖du j t‖) := rfl

private lemma secondOrder_variational_linear_approx {N d : ℕ} {m γ κ T : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T)
    {x₀ v₀ : StateVec N d} (hinit : IsTangentConfig x₀ v₀)
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du)
    {x v : ℝ → StateVec N d} (hx : IsSecondOrderSol m γ κ T x₀ v₀ u x v) :
    ∃ (y w : ℝ → StateVec N d) (zH : ℝ → PhaseHilbert N d) (C₂ : ℝ),
      ContinuousOn y (Icc 0 T) ∧ ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, zH t = toPhase (y t, w t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        zH t = 0 + ∫ s in (0 : ℝ)..t,
          (secondOrderLinCLM m γ κ x v u s (zH s) +
            toPhase ((0 : StateVec N d), secondOrderCtrlLin x du s))) ∧
      0 ≤ C₂ ∧
      ∀ (ε : ℝ), |ε| ≤ 1 →
        ∀ (x_ε v_ε : ℝ → StateVec N d),
          IsSecondOrderSol m γ κ T x₀ v₀ (fun i t ↦ u i t + ε • du i t) x_ε v_ε →
          ∀ t ∈ Icc (0 : ℝ) T, ‖x_ε t - x t - ε • y t‖ ≤ C₂ * ε ^ 2 := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  obtain ⟨hxtan, _⟩ := tangent_and_vel_bound_of_isSecondOrderSol hm hγ hT hinit hu hx
  have hx_sp : ∀ t ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x t) := fun t ht ↦
    (isOnSphereConfig_iff _).mpr fun j ↦ (((isTangentConfig_iff _ _).mp (hxtan t ht)) j).1
  obtain ⟨hx_ac, hv_ac, hx0, hv0, _, hderiv⟩ := (isSecondOrderSol_iff m γ κ T x₀ v₀ u x v).mp hx
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hx_ac; rwa [uIcc_of_le hT.le] at h
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hv_ac; rwa [uIcc_of_le hT.le] at h
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hu' j))
  have hdu_int : ∀ j : Fin N, IntegrableOn (du j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hdu' j))
  obtain ⟨Mv, C₁, hMv_nn, hC₁_nn, hv_bdd, hΔ_lip⟩ :=
    secondOrder_perturbation_state_bound hm hγ hT hinit hu hdu hx
  let A : ℝ → PhaseHilbert N d →L[ℝ] PhaseHilbert N d := secondOrderLinCLM m γ κ x v u
  let vH : ℝ → PhaseHilbert N d := fun t ↦ toPhase ((0 : StateVec N d), secondOrderCtrlLin x du t)
  have hv_int : IntegrableOn vH (Icc 0 T) :=
    integrableOn_secondOrderCtrlLin_phase hT.le hx_cont hx_sp hdu
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (A := A) (g := vH) hT.le
    (aestronglyMeasurable_secondOrderLinCLM m γ κ hx_cont hv_cont hu)
    (integrableOn_norm_secondOrderLinCLM (γ := γ) (κ := κ) hm hT.le hx_cont hv_cont hu) hv_int
  let zH : ℝ → PhaseHilbert N d := hlin.forwardSol 0
  let y : ℝ → StateVec N d := fun t ↦ (toPhase.symm (zH t)).1
  let w : ℝ → StateVec N d := fun t ↦ (toPhase.symm (zH t)).2
  have hzH_ac := hlin.absolutelyContinuousOnInterval_forwardSol 0
  have hL_fst : LipschitzWith 1 (fun z : PhaseHilbert N d ↦ (toPhase.symm z).1) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Prod.fst_sub, ← map_sub]
      exact norm_toPhase_symm_fst_le (a - b)
  have hL_snd : LipschitzWith 1 (fun z : PhaseHilbert N d ↦ (toPhase.symm z).2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Prod.snd_sub, ← map_sub]
      exact norm_toPhase_symm_snd_le (a - b)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    hL_fst.comp_absolutelyContinuousOnInterval hzH_ac
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T :=
    hL_snd.comp_absolutelyContinuousOnInterval hzH_ac
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hy_ac; rwa [uIcc_of_le hT.le] at h
  have hw_cont : ContinuousOn w (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hw_ac; rwa [uIcc_of_le hT.le] at h
  have hzH0 : zH 0 = 0 := hlin.forwardSol_initial 0
  have hy0 : y 0 = 0 := by dsimp only [y]; rw [hzH0, map_zero, Prod.fst_zero]
  have hw0 : w 0 = 0 := by dsimp only [w]; rw [hzH0, map_zero, Prod.snd_zero]
  have hyw_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt y (w t) t ∧
      HasDerivAt w (secondOrderLinVelMap m γ κ x v u t (y t) (w t) +
        secondOrderCtrlLin x du t) t := by
    filter_upwards [hlin.ae_hasDerivAt_forwardSol 0] with t ht
    have hd := hasDerivAt_toPhase_symm ht
    have hrhs : toPhase.symm (A t (zH t) + vH t) =
        (w t, secondOrderLinVelMap m γ κ x v u t (y t) (w t) + secondOrderCtrlLin x du t) := by
      dsimp only [A, vH, y, w]
      rw [map_add, secondOrderLinCLM_apply, toPhase.symm_apply_apply, toPhase.symm_apply_apply,
        Prod.mk_add_mk, add_zero]
    rw [hrhs] at hd
    exact ⟨hd.fst, hd.snd⟩
  let C_A : ℝ := 1 + Mv ^ 2 + 4 * (|κ| / m) + 2 * Mv + |γ| / m
  let L₂ : ℝ → ℝ := fun t ↦ C_A + 2 * ∑ j : Fin N, ‖u j t‖
  let g₂ : ℝ → ℝ := fun t ↦
    (2 * Mv + 3 + 5 * (|κ| / m)) * C₁ ^ 2 + 4 * C₁ * (∑ j : Fin N, ‖du j t‖) +
      C₁ ^ 2 * ∑ j : Fin N, ‖u j t‖
  have hL₂_int : IntegrableOn L₂ (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul 2)
  have hg₂_int : IntegrableOn g₂ (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hdu_int j).norm).const_mul (4 * C₁))).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul (C₁ ^ 2))
  let C₂ : ℝ := (∫ s in (0 : ℝ)..T, g₂ s) * Real.exp (∫ s in (0 : ℝ)..T, L₂ s)
  have hC₂_nn : 0 ≤ C₂ := by
    dsimp only [C₂]
    have hg0 : 0 ≤ ∫ s in (0 : ℝ)..T, g₂ s :=
      intervalIntegral.integral_nonneg hT.le fun s _ ↦ by
        dsimp only [g₂]
        have h1 : 0 ≤ ∑ j : Fin N, ‖du j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h2 : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        positivity
    exact mul_nonneg hg0 (Real.exp_pos _).le
  refine ⟨y, w, zH, C₂, hy_cont, hw_cont, fun t _ ↦ (toPhase.apply_symm_apply (zH t)).symm,
    fun t ht ↦ hlin.forwardSol_eq_add_intervalIntegral 0 t ht, hC₂_nn,
    fun ε hε1 x_ε v_ε hx_ε t ht ↦ ?_⟩
  obtain ⟨hxetan, _⟩ := tangent_and_vel_bound_of_isSecondOrderSol hm hγ hT hinit
    (isAdmissibleControl_pert_so hu hdu ε) hx_ε
  have hxe_sp : ∀ s ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x_ε s) := fun s hs ↦
    (isOnSphereConfig_iff _).mpr fun j ↦ (((isTangentConfig_iff _ _).mp (hxetan s hs)) j).1
  obtain ⟨hxe_ac, hve_ac, hxe0, hve0, _, hderiv_e⟩ :=
    (isSecondOrderSol_iff m γ κ T x₀ v₀ (fun i s ↦ u i s + ε • du i s) x_ε v_ε).mp hx_ε
  let e : ℝ → StateVec N d × StateVec N d :=
    fun s ↦ (x_ε s - x s - ε • y s, v_ε s - v s - ε • w s)
  let de : ℝ → StateVec N d × StateVec N d := fun s ↦
    (v_ε s - v s - ε • w s,
      secondOrderLinVelMap m γ κ x v u s (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s) +
        secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
          (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s))
  have he_ac : AbsolutelyContinuousOnInterval e 0 T :=
    ((hxe_ac.sub hx_ac).sub (hy_ac.const_smul ε)).prodMk
      ((hve_ac.sub hv_ac).sub (hw_ac.const_smul ε))
  have he0 : e 0 = 0 := by simp [e, hxe0, hx0, hy0, hve0, hv0, hw0]
  have he_d : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt e (de s) s := by
    filter_upwards [hderiv_e, hderiv, hyw_deriv, ae_restrict_mem measurableSet_Icc] with
      s h1 h2 h3 hs
    have hd1 : HasDerivAt (fun τ ↦ x_ε τ - x τ - ε • y τ) (v_ε s - v s - ε • w s) s :=
      (h1.1.sub h2.1).sub (h3.1.const_smul ε)
    have hd2_raw := (h1.2.sub h2.2).sub (h3.2.const_smul ε)
    have hx_s1 : ∀ j : Fin N, ‖x s j‖ = 1 := fun j ↦ (isOnSphereConfig_iff _).mp (hx_sp s hs) j
    have hxe_s1 : ∀ j : Fin N, ‖x_ε s j‖ = 1 := fun j ↦
      (isOnSphereConfig_iff _).mp (hxe_sp s hs) j
    have hrhs :
        secondOrderVelRHS m γ κ (fun i τ ↦ u i τ + ε • du i τ) s (x_ε s) (v_ε s) -
          secondOrderVelRHS m γ κ u s (x s) (v s) -
          ε • (secondOrderLinVelMap m γ κ x v u s (y s) (w s) + secondOrderCtrlLin x du s) =
        secondOrderLinVelMap m γ κ x v u s (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s) +
          secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
            (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s) := by
      funext i
      have hu_diff : (fun j ↦ u j s + ε • du j s) - (fun j ↦ u j s) = fun j ↦ ε • du j s := by
        funext j; exact add_sub_cancel_left _ _
      have hexp := secondOrderVelRHS_sub_expand m γ κ hx_s1 hxe_s1
        (v₁ := v s) (v₂ := v_ε s) (u₁ := fun j ↦ u j s) (u₂ := fun j ↦ u j s + ε • du j s) i
      simp only [secondOrderVelRHS_apply, hx_s1, hxe_s1, one_pow, div_one] at hexp
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, secondOrderVelRHS_apply,
        hx_s1, hxe_s1, one_pow, div_one]
      rw [hexp, hu_diff]
      have hlin_at :
          secondOrderLinVelMap m γ κ (fun _ ↦ x s) (fun _ ↦ v s) (fun j _ ↦ u j s) 0
              (x_ε s - x s) (v_ε s - v s) i =
            secondOrderLinVelMap m γ κ x v u s (x_ε s - x s) (v_ε s - v s) i := by
        simp only [secondOrderLinVelMap_def]
      have hlin_sub :
          secondOrderLinVelMap m γ κ x v u s (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s) i =
            secondOrderLinVelMap m γ κ x v u s (x_ε s - x s) (v_ε s - v s) i -
              ε • secondOrderLinVelMap m γ κ x v u s (y s) (w s) i := by
        have hmaps : toPhase (x_ε s - x s - ε • y s, v_ε s - v s - ε • w s) =
            toPhase (x_ε s - x s, v_ε s - v s) - ε • toPhase (y s, w s) := by
          rw [← Prod.mk_sub_mk, ← Prod.smul_mk, map_sub, map_smul]
        have hclm : secondOrderLinCLM m γ κ x v u s
              (toPhase (x_ε s - x s - ε • y s, v_ε s - v s - ε • w s)) =
            secondOrderLinCLM m γ κ x v u s (toPhase (x_ε s - x s, v_ε s - v s)) -
              ε • secondOrderLinCLM m γ κ x v u s (toPhase (y s, w s)) := by
          rw [hmaps, map_sub, map_smul]
        rw [secondOrderLinCLM_apply, secondOrderLinCLM_apply, secondOrderLinCLM_apply,
          toPhase.symm_apply_apply, toPhase.symm_apply_apply, toPhase.symm_apply_apply] at hclm
        have h := congrArg (fun z ↦ (toPhase.symm z).2) hclm
        rw [map_sub, map_smul, toPhase.symm_apply_apply, toPhase.symm_apply_apply,
          toPhase.symm_apply_apply] at h
        exact congrFun h i
      have hctrl_smul :
          secondOrderCtrlLin (fun _ ↦ x s) (fun j _ ↦ u j s + ε • du j s - u j s) 0 i =
            ε • secondOrderCtrlLin x du s i := by
        simp [secondOrderCtrlLin, inner_smul_left, smul_sub, smul_smul]
      rw [hlin_at, hlin_sub, hctrl_smul, smul_add]
      abel
    have hd2 : HasDerivAt (fun τ ↦ v_ε τ - v τ - ε • w τ) (de s).2 s := by
      dsimp only [de]; rwa [hrhs] at hd2_raw
    exact hd1.prodMk hd2
  have hbound : ∀ s ∈ Icc 0 T, ‖de s‖ ≤ L₂ s * ‖e s‖ + (ε ^ 2) * g₂ s := by
    intro s hs
    have hx_s1 : ∀ j : Fin N, ‖x s j‖ = 1 := fun j ↦ (isOnSphereConfig_iff _).mp (hx_sp s hs) j
    have hxe_s1 : ∀ j : Fin N, ‖x_ε s j‖ = 1 := fun j ↦
      (isOnSphereConfig_iff _).mp (hxe_sp s hs) j
    have hΔx_le2 : ∀ j : Fin N, ‖x_ε s j - x s j‖ ≤ 2 := fun j ↦ by
      calc ‖x_ε s j - x s j‖ ≤ ‖x_ε s j‖ + ‖x s j‖ := norm_sub_le _ _
        _ = 2 := by rw [hxe_s1 j, hx_s1 j]; norm_num
    have hΔ_s : ‖(x_ε s - x s, v_ε s - v s)‖ ≤ C₁ * |ε| :=
      (hΔ_lip ε hε1 x_ε v_ε hx_ε).2 s hs
    have hΔ_sq : ‖(x_ε s - x s, v_ε s - v s)‖ ^ 2 ≤ C₁ ^ 2 * ε ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hΔ_s 2
      have h2 : (C₁ * |ε|) ^ 2 = C₁ ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]
      linarith
    have hsum_du : (∑ j : Fin N, ‖ε • du j s‖) * ‖(x_ε s - x s, v_ε s - v s)‖ ≤
        C₁ * (∑ j : Fin N, ‖du j s‖) * ε ^ 2 := by
      have h1 : (∑ j : Fin N, ‖ε • du j s‖) = |ε| * ∑ j : Fin N, ‖du j s‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
      rw [h1]
      calc (|ε| * ∑ j : Fin N, ‖du j s‖) * ‖(x_ε s - x s, v_ε s - v s)‖
        _ ≤ (|ε| * ∑ j : Fin N, ‖du j s‖) * (C₁ * |ε|) := by gcongr
        _ = C₁ * (∑ j : Fin N, ‖du j s‖) * (|ε| ^ 2) := by ring
        _ = C₁ * (∑ j : Fin N, ‖du j s‖) * ε ^ 2 := by rw [sq_abs]
    have hlin_s := norm_secondOrderLinVelMap_le (γ := γ) (κ := κ) hm zero_le_one hMv_nn
      (fun j ↦ (hx_s1 j).le) (hv_bdd s hs) (fun j ↦ u j s)
      (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s)
    have hl :
        ‖secondOrderLinVelMap m γ κ x v u s (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s)‖ ≤
          ((C_A - 1) + 2 * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ := by
      have h1 : ‖x_ε s - x s - ε • y s‖ ≤ ‖e s‖ := norm_fst_le (e s)
      have h2 : ‖v_ε s - v s - ε • w s‖ ≤ ‖e s‖ := norm_snd_le (e s)
      have hc1 : 0 ≤ Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) +
          2 * 1 * ∑ j : Fin N, ‖u j s‖ := by positivity
      have hc2 : 0 ≤ 2 * Mv * 1 + |γ| / m := by positivity
      calc ‖secondOrderLinVelMap m γ κ x v u s
              (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s)‖
        _ = ‖secondOrderLinVelMap m γ κ (fun _ ↦ x s) (fun _ ↦ v s) (fun i _ ↦ u i s) 0
              (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s)‖ :=
            congrArg norm (funext fun i ↦ by simp only [secondOrderLinVelMap_def])
        _ ≤ (Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) + 2 * 1 * ∑ j : Fin N, ‖u j s‖) *
              ‖x_ε s - x s - ε • y s‖ + (2 * Mv * 1 + |γ| / m) * ‖v_ε s - v s - ε • w s‖ :=
            hlin_s
        _ ≤ (Mv ^ 2 + (1 + 3 * (1 : ℝ) ^ 2) * (|κ| / m) + 2 * 1 * ∑ j : Fin N, ‖u j s‖) *
              ‖e s‖ + (2 * Mv * 1 + |γ| / m) * ‖e s‖ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)
        _ = ((C_A - 1) + 2 * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ := by dsimp only [C_A]; ring
    have hrem := norm_secondOrderRemVelRHS_le (m := m) (κ := κ) hm hMv_nn hx_s1 (hv_bdd s hs)
      hΔx_le2 (u₁ := fun j ↦ u j s) (Δv := v_ε s - v s) (δu := fun j ↦ ε • du j s)
    have hr :
        ‖secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
            (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s)‖ ≤
          (ε ^ 2) * g₂ s := by
      have hc : 0 ≤ 2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖ := by positivity
      calc _ ≤ (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) *
              ‖(x_ε s - x s, v_ε s - v s)‖ ^ 2 +
              4 * ((∑ j : Fin N, ‖ε • du j s‖) * ‖(x_ε s - x s, v_ε s - v s)‖) := by
            rw [mul_assoc] at hrem; exact hrem
        _ ≤ (2 * Mv + 3 + 5 * (|κ| / m) + ∑ j : Fin N, ‖u j s‖) * (C₁ ^ 2 * ε ^ 2) +
              4 * (C₁ * (∑ j : Fin N, ‖du j s‖) * ε ^ 2) := by gcongr
        _ = (ε ^ 2) * g₂ s := by dsimp only [g₂]; ring
    have hde1 : ‖(de s).1‖ ≤ 1 * ‖e s‖ := by rw [one_mul]; exact norm_snd_le (e s)
    have hde2 : ‖(de s).2‖ ≤ L₂ s * ‖e s‖ + (ε ^ 2) * g₂ s := by
      calc ‖(de s).2‖
        _ ≤ ‖secondOrderLinVelMap m γ κ x v u s
                (x_ε s - x s - ε • y s) (v_ε s - v s - ε • w s)‖ +
              ‖secondOrderRemVelRHS m κ (x s) (v s) (fun j ↦ u j s)
                (x_ε s - x s) (v_ε s - v s) (fun j ↦ ε • du j s)‖ := norm_add_le _ _
        _ ≤ ((C_A - 1) + 2 * ∑ j : Fin N, ‖u j s‖) * ‖e s‖ + (ε ^ 2) * g₂ s :=
            add_le_add hl hr
        _ ≤ L₂ s * ‖e s‖ + (ε ^ 2) * g₂ s := by
            gcongr; dsimp only [L₂, C_A]; linarith
    rw [Prod.norm_def]
    refine max_le ?_ hde2
    have hg_nn : 0 ≤ (ε ^ 2) * g₂ s := by
      dsimp only [g₂]
      have h1 : 0 ≤ ∑ j : Fin N, ‖du j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    have hL2 : 1 ≤ L₂ s := by
      dsimp only [L₂, C_A]
      have hu_nn : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hrest : 0 ≤ Mv ^ 2 + 4 * (|κ| / m) + 2 * Mv + |γ| / m +
          2 * ∑ j : Fin N, ‖u j s‖ := by positivity
      linarith
    calc ‖(de s).1‖ ≤ 1 * ‖e s‖ := hde1
      _ ≤ L₂ s * ‖e s‖ := mul_le_mul_of_nonneg_right hL2 (norm_nonneg _)
      _ ≤ L₂ s * ‖e s‖ + (ε ^ 2) * g₂ s := le_add_of_nonneg_right hg_nn
  have hgron := gronwall_of_ac_deriv_bound hT.le (sq_nonneg ε) he_ac he0 he_d hL₂_int hg₂_int
    (fun s ↦ by
      dsimp only [L₂, C_A]
      have : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity)
    (fun s ↦ by
      dsimp only [g₂]
      have h1 : 0 ≤ ∑ j : Fin N, ‖du j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : 0 ≤ ∑ j : Fin N, ‖u j s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity)
    hbound t ht
  calc ‖x_ε t - x t - ε • y t‖ ≤ ‖e t‖ := norm_fst_le (e t)
    _ ≤ (ε ^ 2 * ∫ s in (0 : ℝ)..T, g₂ s) * Real.exp (∫ s in (0 : ℝ)..T, L₂ s) := hgron
    _ = C₂ * ε ^ 2 := by dsimp only [C₂]; ring

end VariationalApprox

/-! ### Directional Fréchet differentiability of `secondOrderCost` (`\eqref{secondgrad}`) -/

section CostGateauxDeriv

private lemma secondOrderCost_eq_single_integral {N d : ℕ} {T lam : ℝ} (hT : 0 ≤ T)
    (hmean_cont : Continuous (meanPos (N := N) (d := d)))
    {z : ℝ → StateVec N d} {w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : ContinuousOn z (Icc 0 T)) (hw : IsAdmissibleControl T w) :
    secondOrderCost T lam z w =
      ∫ t in (0 : ℝ)..T,
        (N : ℝ)⁻¹ * ∑ i : Fin N, (‖z t i - meanPos (z t)‖ ^ 2 + lam * ‖w i t‖ ^ 2) := by
  have hw' := (isAdmissibleControl_iff T w).mp hw
  have h1 : IntervalIntegrable
      (fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖z t i - meanPos (z t)‖ ^ 2) volume 0 T := by
    have hc : Continuous (fun v : StateVec N d ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - meanPos v‖ ^ 2) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        (((continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) i).sub
          hmean_cont).norm).pow 2)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hc.comp_continuousOn hz).integrableOn_Icc
  have h2 : IntervalIntegrable
      (fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, lam * ‖w i t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_finset_sum_real fun i ↦
      (intervalIntegrable_norm_sq_of_memLp_two hT (hw' i)).const_mul lam).const_mul (N : ℝ)⁻¹
  have h2' : lam * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖w j t‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ i : Fin N, lam * ‖w i t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [secondOrderCost_def, h2', ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]

/-- Directional Fréchet derivative of `secondOrderCost` at `ε = 0` along any admissible control
perturbation `du`, represented by the `L²` gradient `secondOrderGrad` (`\eqref{secondgrad}`). -/
theorem secondOrderCost_hasDerivAt_perturbation {N d : ℕ} {m γ κ T lam : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsTangentConfig x₀ v₀)
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du)
    {x v p q : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsSecondOrderSol m γ κ T x₀ v₀ u x v)
    (hpq : IsSecondOrderAdjointSol m γ κ T x v u p q)
    (x_eps v_eps : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (hx_eps : ∀ ε : ℝ,
      IsSecondOrderSol m γ κ T x₀ v₀ (fun i t ↦ u i t + ε • du i t) (x_eps ε) (v_eps ε)) :
    HasDerivAt
      (fun ε : ℝ ↦ secondOrderCost T lam (x_eps ε) (fun i t ↦ u i t + ε • du i t))
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪secondOrderGrad lam u x q i t, du i t⟫_ℝ) 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hconst : (fun ε : ℝ ↦ secondOrderCost T lam (x_eps ε) (fun i t ↦ u i t + ε • du i t)) =
        fun _ ↦ 0 := by ext ε; simp [secondOrderCost_def]
    rw [hconst]; simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : NeZero N := ⟨hN.ne'⟩
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  obtain ⟨hxtan, _⟩ := tangent_and_vel_bound_of_isSecondOrderSol hm hγ hT hinit hu hx
  have hx_sp : ∀ t ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x t) := fun t ht ↦
    (isOnSphereConfig_iff _).mpr fun j ↦ (((isTangentConfig_iff _ _).mp (hxtan t ht)) j).1
  obtain ⟨hx_ac, hv_ac, _, _, _, _⟩ := (isSecondOrderSol_iff m γ κ T x₀ v₀ u x v).mp hx
  obtain ⟨hp_ac, hq_ac, hpT, hqT, hpq_d⟩ := (isSecondOrderAdjointSol_iff m γ κ T x v u p q).mp hpq
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hx_ac; rwa [uIcc_of_le hT.le] at h
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hv_ac; rwa [uIcc_of_le hT.le] at h
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hp_ac; rwa [uIcc_of_le hT.le] at h
  have hq_cont : ContinuousOn q (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hq_ac; rwa [uIcc_of_le hT.le] at h
  obtain ⟨y, w, zH, C₂, hy_cont, hw_cont, hzH_eq, hzH_sol, hC₂_nn, he_quad⟩ :=
    secondOrder_variational_linear_approx hm hγ hT hinit hu hdu hx
  let A : ℝ → PhaseHilbert N d →L[ℝ] PhaseHilbert N d := secondOrderLinCLM m γ κ x v u
  let vH : ℝ → PhaseHilbert N d := fun t ↦ toPhase ((0 : StateVec N d), secondOrderCtrlLin x du t)
  let gH : ℝ → PhaseHilbert N d := fun t ↦ toPhase (secondOrderCostGradX x t, (0 : StateVec N d))
  have hv_int : IntegrableOn vH (Icc 0 T) :=
    integrableOn_secondOrderCtrlLin_phase hT.le hx_cont hx_sp hdu
  have hA_meas := aestronglyMeasurable_secondOrderLinCLM m γ κ hx_cont hv_cont hu
  have hA_norm :=
    integrableOn_norm_secondOrderLinCLM (γ := γ) (κ := κ) hm hT.le hx_cont hv_cont hu
  have hg_int : IntegrableOn gH (Icc 0 T) :=
    (continuousOn_secondOrderCostGrad_phase hx_cont).integrableOn_Icc
  have hneg_lip := ODE.isCaratheodoryLipschitzOn_neg_adjoint (A := A) (g := gH)
    hT.le hA_meas hA_norm hg_int
  let pH : ℝ → PhaseHilbert N d := fun t ↦ toPhase (p t, q t)
  have hpH_ac : AbsolutelyContinuousOnInterval pH 0 T :=
    (lipschitzWith_toPhase N d).comp_absolutelyContinuousOnInterval (hp_ac.prodMk hq_ac)
  have hpH_cont : ContinuousOn pH (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hpH_ac; rwa [uIcc_of_le hT.le] at h
  have hzH_cont : ContinuousOn zH (Icc 0 T) :=
    (toPhase.continuous.comp_continuousOn (hy_cont.prodMk hw_cont)).congr fun t ht ↦ hzH_eq t ht
  have hpH_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt pH (-(A t).adjoint (pH t) - gH t) t := by
    let L₁ : StateVec N d →L[ℝ] PhaseHilbert N d :=
      toPhase.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (StateVec N d) (StateVec N d))
    let L₂ : StateVec N d →L[ℝ] PhaseHilbert N d :=
      toPhase.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (StateVec N d) (StateVec N d))
    have hpH_eq : pH = ⇑L₁ ∘ p + ⇑L₂ ∘ q := by
      funext s
      dsimp only [pH, L₁, L₂, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    filter_upwards [hpq_d] with t ht
    have hd := (L₁.hasFDerivAt.comp_hasDerivAt t ht.1).add (L₂.hasFDerivAt.comp_hasDerivAt t ht.2)
    have hdp : L₁ (-secondOrderAdjointNegPosRHS m κ x v u t (q t)) +
        L₂ (-secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) =
        toPhase (-secondOrderAdjointNegPosRHS m κ x v u t (q t),
          -secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) := by
      dsimp only [L₁, L₂, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [← hpH_eq, hdp] at hd
    have hrhs : toPhase (-secondOrderAdjointNegPosRHS m κ x v u t (q t),
          -secondOrderAdjointNegVelRHS m γ x v t (p t) (q t)) =
        -(A t).adjoint (pH t) - gH t := by
      dsimp only [A, gH, pH]
      exact (adjoint_rhs_toPhase m γ κ x v u t (p t) (q t)).symm
    rwa [hrhs] at hd
  have hpH_sol : ∀ t ∈ Icc 0 T,
      pH t = pH T + ∫ s in t..T, ((A s).adjoint (pH s) + gH s) := by
    have hiff :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hT.le (hneg_lip.integrableOn_comp hpH_cont)).mp ⟨hpH_ac, hpH_deriv⟩
    intro t ht
    have h1 := hiff t ht
    have hneg : -(∫ s in t..T, (-(A s).adjoint (pH s) - gH s)) =
        ∫ s in t..T, ((A s).adjoint (pH s) + gH s) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by abel
    rw [h1, sub_eq_add_neg, hneg]
  have hzH0 : zH 0 = 0 := by
    have h := hzH_sol 0 (left_mem_Icc.mpr hT.le)
    rwa [intervalIntegral.integral_same, add_zero] at h
  have hzH_sol' : ∀ t ∈ Icc 0 T, zH t = zH 0 + ∫ s in (0 : ℝ)..t, (A s (zH s) + vH s) := by
    intro t ht; rw [hzH0]; exact hzH_sol t ht
  have hdual := ODE.inner_adjoint_sub_eq_integral (A := A) hT.le hA_meas hA_norm hv_int hg_int
    hzH_cont hpH_cont hzH_sol' hpH_sol
  have hpHT : pH T = 0 := by dsimp only [pH]; rw [hpT, hqT, Prod.mk_zero_zero, map_zero]
  rw [hpHT, hzH0, inner_zero_left, inner_zero_right, sub_self] at hdual
  have hdual_eq :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪q t i - ⟪q t i, x t i⟫_ℝ • x t i, du i t⟫_ℝ := by
    have hii1 : IntervalIntegrable (fun t ↦ inner ℝ (pH t) (vH t)) volume 0 T := by
      obtain ⟨Rp, hRp⟩ := isCompact_Icc.exists_bound_of_continuousOn hpH_cont
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
      refine (hv_int.norm.const_mul Rp).mono' ?_ ?_
      · exact (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂
          (hpH_cont.aestronglyMeasurable measurableSet_Icc) hv_int.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hRp t ht) (norm_nonneg _))
    have hii2 : IntervalIntegrable (fun t ↦ inner ℝ (gH t) (zH t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (((continuousOn_secondOrderCostGrad_phase hx_cont).inner hzH_cont).integrableOn_Icc)
    rw [intervalIntegral.integral_sub hii1 hii2] at hdual
    have heq1 : (∫ t in (0 : ℝ)..T, inner ℝ (pH t) (vH t)) =
        ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪q t i - ⟪q t i, x t i⟫_ℝ • x t i, du i t⟫_ℝ := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [pH, vH]
      rw [inner_toPhase]
      simp only [Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [secondOrderCtrlLin]
      rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, conj_trivial,
        real_inner_comm (du i t) (x t i)]
      ring
    have heq2 : (∫ t in (0 : ℝ)..T, inner ℝ (gH t) (zH t)) =
        ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT.le] at ht
      dsimp only [gH]
      rw [hzH_eq t ht, inner_toPhase]
      simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [secondOrderCostGradX_def]
      congr 1
      rw [neg_smul, ← smul_neg, neg_sub]
    linarith [hdual, heq1, heq2]
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  set My : ℝ := max Ry 0
  have hMy_nn : 0 ≤ My := le_max_right Ry 0
  have hy_bdd : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖y t i‖ ≤ My := fun t ht i ↦
    (norm_le_pi_norm (y t) i).trans ((hRy t ht).trans (le_max_left Ry 0))
  have hmean_cont : Continuous (meanPos (N := N) (d := d)) := by
    rw [show (meanPos (N := N) (d := d)) = fun z ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, z j by
      ext z; rw [meanPos_def]]
    exact (continuous_const (y := (N : ℝ)⁻¹)).smul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j)
  have hcost_ii : ∀ (z : ℝ → StateVec N d) (w' : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      ContinuousOn z (Icc 0 T) → IsAdmissibleControl T w' →
      IntervalIntegrable
        (fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (‖z t i - meanPos (z t)‖ ^ 2 + lam * ‖w' i t‖ ^ 2))
        volume 0 T := by
    intro z w' hz hw'
    have hw'' := (isAdmissibleControl_iff T w').mp hw'
    have hz_ii : IntervalIntegrable
        (fun t ↦ ∑ i : Fin N, ‖z t i - meanPos (z t)‖ ^ 2) volume 0 T := by
      have hc : Continuous (fun s : StateVec N d ↦ ∑ i : Fin N, ‖s i - meanPos s‖ ^ 2) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          (((continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) i).sub
            hmean_cont).norm).pow 2
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (hc.comp_continuousOn hz).integrableOn_Icc
    have hw_ii : IntervalIntegrable (fun t ↦ ∑ i : Fin N, lam * ‖w' i t‖ ^ 2) volume 0 T :=
      intervalIntegrable_finset_sum_real fun i ↦
        (intervalIntegrable_norm_sq_of_memLp_two hT.le (hw'' i)).const_mul lam
    simp_rw [Finset.sum_add_distrib]
    exact (hz_ii.add hw_ii).const_mul (N : ℝ)⁻¹
  have hproj_mem : ∀ i : Fin N,
      MemLp (fun t ↦ q t i - ⟪q t i, x t i⟫_ℝ • x t i) 2 (volume.restrict (Icc 0 T)) := fun i ↦
    memLp_two_of_continuousOn
      (((continuous_apply i).comp_continuousOn hq_cont).sub
        ((ContinuousOn.inner (𝕜 := ℝ) ((continuous_apply i).comp_continuousOn hq_cont)
          ((continuous_apply i).comp_continuousOn hx_cont)).smul
          ((continuous_apply i).comp_continuousOn hx_cont)))
  have hy_mem : ∀ i : Fin N, MemLp (fun t ↦ y t i) 2 (volume.restrict (Icc 0 T)) := fun i ↦
    memLp_two_of_continuousOn ((continuous_apply i).comp_continuousOn hy_cont)
  have hx_mean_mem : ∀ i : Fin N,
      MemLp (fun t ↦ x t i - meanPos (x t)) 2 (volume.restrict (Icc 0 T)) := fun i ↦
    memLp_two_of_continuousOn
      (((continuous_apply i).comp_continuousOn hx_cont).sub (hmean_cont.comp_continuousOn hx_cont))
  have hgrad_split :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪secondOrderGrad lam u x q i t, du i t⟫_ℝ) =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ := by
    rw [hdual_eq]
    have h1 : IntervalIntegrable
        (fun t ↦ ∑ i : Fin N, ⟪q t i - ⟪q t i, x t i⟫_ℝ • x t i, du i t⟫_ℝ) volume 0 T :=
      intervalIntegrable_finset_sum_real fun i ↦
        intervalIntegrable_inner_of_memLp_two hT.le (hproj_mem i) (hdu' i)
    have h2 : IntervalIntegrable
        (fun t ↦ ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ) volume 0 T :=
      intervalIntegrable_finset_sum_real fun i ↦ by
        simp_rw [inner_smul_left, conj_trivial]
        exact (intervalIntegrable_inner_of_memLp_two hT.le (hu' i) (hdu' i)).const_mul
          ((2 * lam) / N)
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [secondOrderGrad_def, inner_add_left, add_comm]
  let C_cost : ℝ := T * (8 * C₂ + (2 * My + 2 * C₂) ^ 2) +
    |lam| * (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖du i t‖ ^ 2
  have hC_cost_nn : 0 ≤ C_cost :=
    add_nonneg (mul_nonneg hT.le (by positivity))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
        (Finset.sum_nonneg fun i _ ↦
          intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _))
  refine hasDerivAt_zero_of_ball_sub_le_sq hC_cost_nn fun ε hε1 ↦ ?_
  have hu_ε : IsAdmissibleControl T (fun i t ↦ u i t + ε • du i t) :=
    (isAdmissibleControl_iff T _).mpr fun i ↦ (hu' i).add ((hdu' i).const_smul ε)
  obtain ⟨hxe_ac, _, _, _, _, _⟩ :=
    (isSecondOrderSol_iff m γ κ T x₀ v₀ (fun i t ↦ u i t + ε • du i t) (x_eps ε)
      (v_eps ε)).mp (hx_eps ε)
  have hxe_cont : ContinuousOn (x_eps ε) (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hxe_ac; rwa [uIcc_of_le hT.le] at h
  have h_f0 : secondOrderCost T lam (x_eps 0) (fun i t ↦ u i t + (0 : ℝ) • du i t) =
      secondOrderCost T lam x u := by
    obtain ⟨_, _, _, _, _, huniq0⟩ := secondOrder_existsUnique_global (m := m) (γ := γ) (κ := κ)
      hm hγ hT hinit hu
    have h0 : (fun i t ↦ u i t + (0 : ℝ) • du i t) = u := by ext i t; simp
    rw [h0, secondOrderCost_def, secondOrderCost_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht
    rw [(huniq0 (x_eps 0) (v_eps 0) (h0 ▸ hx_eps 0)).1 ht, (huniq0 x v hx).1 ht]
  rw [h_f0, secondOrderCost_eq_single_integral hT.le hmean_cont hxe_cont hu_ε,
    secondOrderCost_eq_single_integral hT.le hmean_cont hx_cont hu, hgrad_split,
    ← intervalIntegral.integral_sub (hcost_ii _ _ hxe_cont hu_ε) (hcost_ii _ _ hx_cont hu)]
  have h1_ii : IntervalIntegrable
      (fun t ↦ ε * ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ)
      volume 0 T :=
    (intervalIntegrable_finset_sum_real fun i ↦ by
      simp_rw [inner_smul_left, conj_trivial]
      exact (intervalIntegrable_inner_of_memLp_two hT.le (hx_mean_mem i) (hy_mem i)).const_mul
        ((2 : ℝ) / N)).const_mul ε
  have h2_ii : IntervalIntegrable
      (fun t ↦ ε * ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ) volume 0 T :=
    (intervalIntegrable_finset_sum_real fun i ↦ by
      simp_rw [inner_smul_left, conj_trivial]
      exact (intervalIntegrable_inner_of_memLp_two hT.le (hu' i) (hdu' i)).const_mul
        ((2 * lam) / N)).const_mul ε
  have hsub_ii := (hcost_ii _ _ hxe_cont hu_ε).sub (hcost_ii _ _ hx_cont hu)
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1_ii h2_ii,
    ← intervalIntegral.integral_sub hsub_ii (h1_ii.add h2_ii), ← Real.norm_eq_abs]
  have hdom_ii : IntervalIntegrable (fun t ↦
      (8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 +
        |lam| * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2) volume 0 T :=
    intervalIntegrable_const.add
      (((intervalIntegrable_finset_sum_real fun i ↦
        intervalIntegrable_norm_sq_of_memLp_two hT.le (hdu' i)).const_mul
        (|lam| * (N : ℝ)⁻¹)).mul_const (ε ^ 2))
  have hpt : ∀ t ∈ Ioc 0 T,
      ‖((N : ℝ)⁻¹ * ∑ i : Fin N,
            (‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 + lam * ‖u i t + ε • du i t‖ ^ 2) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, (‖x t i - meanPos (x t)‖ ^ 2 + lam * ‖u i t‖ ^ 2)) -
        (ε * ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ +
          ε * ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ)‖ ≤
      (8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 +
        |lam| * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2 := by
    intro t ht_ioc
    have ht : t ∈ Icc 0 T := Ioc_subset_Icc_self ht_ioc
    have he_t := he_quad ε hε1 (x_eps ε) (v_eps ε) (hx_eps ε) t ht
    have hmean_e : ‖meanPos (x_eps ε t - x t - ε • y t)‖ ≤ C₂ * ε ^ 2 := by
      rw [meanPos_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, (x_eps ε t - x t - ε • y t) j‖
        _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖(x_eps ε t - x t - ε • y t) j‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (C₂ * ε ^ 2) := by
            gcongr with j _; exact (norm_le_pi_norm _ j).trans he_t
        _ = C₂ * ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hmean_y : ‖meanPos (y t)‖ ≤ My := by
      rw [meanPos_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, y t j‖ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖y t j‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, My := by gcongr with j _; exact hy_bdd t ht j
        _ = My := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    let z := fun i ↦ x t i - meanPos (x t)
    let wy := fun i ↦ y t i - meanPos (y t)
    let we := fun i ↦ (x_eps ε t - x t - ε • y t) i - meanPos (x_eps ε t - x t - ε • y t)
    have hz_bdd : ∀ i : Fin N, ‖z i‖ ≤ 2 := fun i ↦ by
      have hm := norm_meanPos_le_one (N := N) (d := d) (x := x t)
        (fun j ↦ (isOnSphereConfig_iff _).mp (hx_sp t ht) j)
      calc ‖x t i - meanPos (x t)‖ ≤ ‖x t i‖ + ‖meanPos (x t)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [(isOnSphereConfig_iff _).mp (hx_sp t ht) i]
    have hwy_bdd : ∀ i : Fin N, ‖wy i‖ ≤ 2 * My := fun i ↦ by
      calc ‖y t i - meanPos (y t)‖ ≤ ‖y t i‖ + ‖meanPos (y t)‖ := norm_sub_le _ _
        _ ≤ 2 * My := by linarith [hy_bdd t ht i]
    have hwe_bdd : ∀ i : Fin N, ‖we i‖ ≤ 2 * C₂ * ε ^ 2 := fun i ↦ by
      calc ‖(x_eps ε t - x t - ε • y t) i - meanPos (x_eps ε t - x t - ε • y t)‖
        _ ≤ ‖(x_eps ε t - x t - ε • y t) i‖ + ‖meanPos (x_eps ε t - x t - ε • y t)‖ :=
            norm_sub_le _ _
        _ ≤ 2 * C₂ * ε ^ 2 := by linarith [(norm_le_pi_norm _ i).trans he_t]
    have hsum_z_zero : ∑ i : Fin N, z i = 0 := by
      ext k; simp [z, meanPos_apply, Finset.sum_sub_distrib]
      field_simp [hNpos.ne']; ring
    have hlin_x :
        (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * ⟪z i, wy i⟫_ℝ =
          ∑ i : Fin N, ⟪((2 : ℝ) / N) • z i, y t i⟫_ℝ := by
      have horth : ∑ i : Fin N, ⟪z i, meanPos (y t)⟫_ℝ = 0 := by
        rw [← sum_inner, hsum_z_zero, inner_zero_left]
      have h1 : ∑ i : Fin N, ⟪z i, wy i⟫_ℝ = ∑ i : Fin N, ⟪z i, y t i⟫_ℝ := by
        simp_rw [wy, inner_sub_right, Finset.sum_sub_distrib, horth, sub_zero]
      rw [← Finset.mul_sum, h1, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, conj_trivial]; ring
    have hctrl_id :
        (N : ℝ)⁻¹ * ∑ i : Fin N, lam * (‖u i t + ε • du i t‖ ^ 2 - ‖u i t‖ ^ 2) -
          ε * ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ =
        lam * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2 := by
      have hsq : ∀ i : Fin N,
          ‖u i t + ε • du i t‖ ^ 2 - ‖u i t‖ ^ 2 =
            2 * ε * ⟪u i t, du i t⟫_ℝ + ε ^ 2 * ‖du i t‖ ^ 2 := fun i ↦ by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [hsq, inner_smul_left, conj_trivial, mul_add, Finset.sum_add_distrib]
      have hA : (∑ i : Fin N, lam * (2 * ε * ⟪u i t, du i t⟫_ℝ)) =
          lam * (2 * ε) * ∑ i : Fin N, ⟪u i t, du i t⟫_ℝ := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
      have hB : (∑ i : Fin N, lam * (ε ^ 2 * ‖du i t‖ ^ 2)) =
          lam * ε ^ 2 * ∑ i : Fin N, ‖du i t‖ ^ 2 := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
      have hC : (∑ i : Fin N, ((2 * lam) / N) * ⟪u i t, du i t⟫_ℝ) =
          ((2 * lam) / N) * ∑ i : Fin N, ⟪u i t, du i t⟫_ℝ :=
        (Finset.mul_sum _ _ _).symm
      rw [hA, hB, hC]; ring
    have hstate_diff : ∀ i : Fin N,
        ‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 - ‖z i‖ ^ 2 =
          2 * ε * ⟪z i, wy i⟫_ℝ + (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2) := fun i ↦ by
      have hmean_lin : meanPos (x_eps ε t) - meanPos (x t) - ε • meanPos (y t) =
          meanPos (x_eps ε t - x t - ε • y t) := by
        ext k
        simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, meanPos_apply,
          smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      have hde : x_eps ε t i - meanPos (x_eps ε t) = z i + (ε • wy i + we i) := by
        calc x_eps ε t i - meanPos (x_eps ε t)
          _ = (x t i - meanPos (x t)) +
                (ε • (y t i - meanPos (y t)) +
                  ((x_eps ε t i - x t i - ε • y t i) -
                    (meanPos (x_eps ε t) - meanPos (x t) - ε • meanPos (y t)))) := by
              rw [smul_sub]; abel
          _ = z i + (ε • wy i + we i) := by rw [hmean_lin]; rfl
      rw [hde, norm_add_sq_real, inner_add_right, inner_smul_right]; ring
    have hstate_err :
        ‖(N : ℝ)⁻¹ * ∑ i : Fin N, (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2)‖ ≤
          (8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2)|
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ((8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2) := by
            gcongr with i _
            have h1 : |2 * ⟪z i, we i⟫_ℝ| ≤ 8 * C₂ * ε ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              calc 2 * |⟪z i, we i⟫_ℝ| ≤ 2 * (‖z i‖ * ‖we i‖) := by
                    gcongr; exact abs_real_inner_le_norm _ _
                _ ≤ 2 * (2 * (2 * C₂ * ε ^ 2)) := by
                    gcongr
                    · exact hz_bdd i
                    · exact hwe_bdd i
                _ = 8 * C₂ * ε ^ 2 := by ring
            have h2 : ‖ε • wy i + we i‖ ≤ (2 * My + 2 * C₂) * |ε| := by
              calc ‖ε • wy i + we i‖ ≤ ‖ε • wy i‖ + ‖we i‖ := norm_add_le _ _
                _ = |ε| * ‖wy i‖ + ‖we i‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ |ε| * (2 * My) + 2 * C₂ * ε ^ 2 := add_le_add
                      (mul_le_mul_of_nonneg_left (hwy_bdd i) (abs_nonneg ε)) (hwe_bdd i)
                _ = 2 * My * |ε| + 2 * C₂ * |ε| ^ 2 := by rw [sq_abs]; ring
                _ ≤ 2 * My * |ε| + 2 * C₂ * (1 * |ε|) := by gcongr; nlinarith [abs_nonneg ε]
                _ = (2 * My + 2 * C₂) * |ε| := by ring
            have h2_sq : ‖ε • wy i + we i‖ ^ 2 ≤ (2 * My + 2 * C₂) ^ 2 * ε ^ 2 := by
              have h := pow_le_pow_left₀ (norm_nonneg _) h2 2
              have hr : ((2 * My + 2 * C₂) * |ε|) ^ 2 = (2 * My + 2 * C₂) ^ 2 * ε ^ 2 := by
                rw [mul_pow, sq_abs]
              linarith
            calc |2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2|
              _ ≤ |2 * ⟪z i, we i⟫_ℝ| + |‖ε • wy i + we i‖ ^ 2| := abs_add_le _ _
              _ = |2 * ⟪z i, we i⟫_ℝ| + ‖ε • wy i + we i‖ ^ 2 := by
                  rw [abs_of_nonneg (sq_nonneg ‖ε • wy i + we i‖)]
              _ ≤ (8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 := by linarith
        _ = (8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hsplit_t :
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
            (‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 + lam * ‖u i t + ε • du i t‖ ^ 2) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, (‖x t i - meanPos (x t)‖ ^ 2 + lam * ‖u i t‖ ^ 2)) -
        (ε * ∑ i : Fin N, ⟪((2 : ℝ) / N) • z i, y t i⟫_ℝ +
          ε * ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ) =
        ((N : ℝ)⁻¹ * ∑ i : Fin N, (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2)) +
          lam * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2 := by
      have hs1 : (N : ℝ)⁻¹ * ∑ i : Fin N,
            (‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 - ‖z i‖ ^ 2) =
          ε * ∑ i : Fin N, ⟪((2 : ℝ) / N) • z i, y t i⟫_ℝ +
            (N : ℝ)⁻¹ * ∑ i : Fin N, (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2) := by
        simp_rw [hstate_diff, Finset.sum_add_distrib, mul_add]
        have hlin_eps : (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * ε * ⟪z i, wy i⟫_ℝ =
            ε * ∑ i : Fin N, ⟪((2 : ℝ) / N) • z i, y t i⟫_ℝ := by
          rw [← hlin_x]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          ring
        linarith [hlin_eps]
      have hs2 :
          (N : ℝ)⁻¹ * ∑ i : Fin N,
              (‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 + lam * ‖u i t + ε • du i t‖ ^ 2) -
            (N : ℝ)⁻¹ * ∑ i : Fin N, (‖z i‖ ^ 2 + lam * ‖u i t‖ ^ 2) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, (‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 - ‖z i‖ ^ 2) +
            (N : ℝ)⁻¹ * ∑ i : Fin N, lam * (‖u i t + ε • du i t‖ ^ 2 - ‖u i t‖ ^ 2) := by
        rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      change (N : ℝ)⁻¹ * ∑ i : Fin N,
            (‖x_eps ε t i - meanPos (x_eps ε t)‖ ^ 2 + lam * ‖u i t + ε • du i t‖ ^ 2) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, (‖z i‖ ^ 2 + lam * ‖u i t‖ ^ 2) -
        (ε * ∑ i : Fin N, ⟪((2 : ℝ) / N) • z i, y t i⟫_ℝ +
          ε * ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ) = _
      linarith [hs1, hs2, hctrl_id]
    have hctrl_norm :
        ‖lam * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2‖ ≤
          |lam| * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2 := by
      have h1 : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have h2 : 0 ≤ ∑ i : Fin N, ‖du i t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h3 : 0 ≤ ε ^ 2 := sq_nonneg ε
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2,
        abs_of_nonneg h3]
    calc _ = ‖((N : ℝ)⁻¹ * ∑ i : Fin N, (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2)) +
              lam * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2‖ := by rw [hsplit_t]
      _ ≤ ‖(N : ℝ)⁻¹ * ∑ i : Fin N, (2 * ⟪z i, we i⟫_ℝ + ‖ε • wy i + we i‖ ^ 2)‖ +
            ‖lam * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2‖ := norm_add_le _ _
      _ ≤ (8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 +
            |lam| * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2 :=
          add_le_add hstate_err hctrl_norm
  calc _ ≤ ∫ t in (0 : ℝ)..T,
          ((8 * C₂ + (2 * My + 2 * C₂) ^ 2) * ε ^ 2 +
            |lam| * (N : ℝ)⁻¹ * (∑ i : Fin N, ‖du i t‖ ^ 2) * ε ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le hT.le (Eventually.of_forall hpt) hdom_ii
    _ = C_cost * ε ^ 2 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (((intervalIntegrable_finset_sum_real fun i ↦
            intervalIntegrable_norm_sq_of_memLp_two hT.le (hdu' i)).const_mul
            (|lam| * (N : ℝ)⁻¹)).mul_const (ε ^ 2)),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T,
          intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun i _ ↦
            intervalIntegrable_norm_sq_of_memLp_two hT.le (hdu' i)]
        dsimp only [C_cost]; ring

end CostGateauxDeriv

end Papers.arxiv_2208_05281

