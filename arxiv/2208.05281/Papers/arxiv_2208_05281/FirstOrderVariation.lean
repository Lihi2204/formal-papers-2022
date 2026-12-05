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
public import Papers.arxiv_2208_05281.FirstOrderAdjoint

import Papers.arxiv_2208_05281.VariationalTools
import Papers.arxiv_2208_05281.FirstOrder
import Papers.arxiv_2208_05281.WeakL2Compactness
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Directional Fréchet Derivative of the First-Order Cost Functional

Fréchet differentiability of the first-order consensus-plus-energy cost functional `(2.11)` along
admissible control perturbations `u + ε • du`, establishing the representation of the directional
derivative by the corrected `L²` gradient `(2.13)` (`firstOrderGrad`) via the backward adjoint
system `(2.12)` for Hui Huang and Hansol Park, *Optimal consensus control models on the sphere*
(`arXiv:2208.05281`, Section 2.2).

## Main declarations

* `Papers.arxiv_2208_05281.firstOrderCost_hasDerivAt_perturbation`: directional Fréchet
  derivative of `firstOrderCost` at `ε = 0` represented by `firstOrderGrad`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Directional Fréchet differentiability of `firstOrderCost` (`\eqref{gradfirst}`) -/

section CostGateauxDeriv

private noncomputable def firstOrderCtrlLin {N d : ℕ}
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (du : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  du i t - ⟪du i t, x t i⟫_ℝ • x t i

private noncomputable def firstOrderRemRHS {N d : ℕ} (κ : ℝ)
    (x₁ u₁ Δ δu : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  -((κ / N) • ∑ k : Fin N,
      (⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i +
        ⟪x₁ i, Δ k⟫_ℝ • Δ i + ⟪Δ i, Δ k⟫_ℝ • Δ i)) -
    (⟪δu i, Δ i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δ i +
      ⟪δu i, Δ i⟫_ℝ • Δ i + ⟪u₁ i, Δ i⟫_ℝ • Δ i)

private lemma firstOrderRHS_sub_expand {N d : ℕ} (κ : ℝ)
    (x₁ x₂ u₁ u₂ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    firstOrderRHS κ (fun j _ ↦ u₂ j) 0 x₂ i - firstOrderRHS κ (fun j _ ↦ u₁ j) 0 x₁ i =
      firstOrderLinMap κ (fun _ ↦ x₁) (fun j _ ↦ u₁ j) 0 (x₂ - x₁) i +
        firstOrderCtrlLin (fun _ ↦ x₁) (fun j _ ↦ u₂ j - u₁ j) 0 i +
        firstOrderRemRHS κ x₁ u₁ (x₂ - x₁) (u₂ - u₁) i := by
  rw [firstOrderRHS_apply, firstOrderRHS_apply, firstOrderLinMap_apply]
  dsimp only [firstOrderCtrlLin, firstOrderRemRHS, Pi.sub_apply]
  have hsum_eq :
      (∑ k : Fin N, (x₂ k - ⟪x₂ i, x₂ k⟫_ℝ • x₂ i)) -
        ∑ k : Fin N, (x₁ k - ⟪x₁ i, x₁ k⟫_ℝ • x₁ i) =
      (∑ k : Fin N,
        ((x₂ k - x₁ k) - ⟪x₂ i - x₁ i, x₁ k⟫_ℝ • x₁ i -
          ⟪x₁ i, x₂ k - x₁ k⟫_ℝ • x₁ i - ⟪x₁ i, x₁ k⟫_ℝ • (x₂ i - x₁ i))) -
      ∑ k : Fin N,
        (⟪x₂ i - x₁ i, x₂ k - x₁ k⟫_ℝ • x₁ i + ⟪x₂ i - x₁ i, x₁ k⟫_ℝ • (x₂ i - x₁ i) +
          ⟪x₁ i, x₂ k - x₁ k⟫_ℝ • (x₂ i - x₁ i) +
          ⟪x₂ i - x₁ i, x₂ k - x₁ k⟫_ℝ • (x₂ i - x₁ i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [show x₂ k = x₁ k + (x₂ k - x₁ k) from (add_sub_cancel _ _).symm,
      show x₂ i = x₁ i + (x₂ i - x₁ i) from (add_sub_cancel _ _).symm]
    rw [inner_add_left, inner_add_right, inner_add_right, add_smul, add_smul, add_smul,
      smul_add, smul_add, smul_add, smul_add]; abel
  have hctrl_eq :
      (u₂ i - ⟪u₂ i, x₂ i⟫_ℝ • x₂ i) - (u₁ i - ⟪u₁ i, x₁ i⟫_ℝ • x₁ i) =
      ((u₂ i - u₁ i) - ⟪u₂ i - u₁ i, x₁ i⟫_ℝ • x₁ i -
        ⟪u₁ i, x₂ i - x₁ i⟫_ℝ • x₁ i - ⟪u₁ i, x₁ i⟫_ℝ • (x₂ i - x₁ i)) -
      (⟪u₂ i - u₁ i, x₂ i - x₁ i⟫_ℝ • x₁ i + ⟪u₂ i - u₁ i, x₁ i⟫_ℝ • (x₂ i - x₁ i) +
        ⟪u₂ i - u₁ i, x₂ i - x₁ i⟫_ℝ • (x₂ i - x₁ i) +
        ⟪u₁ i, x₂ i - x₁ i⟫_ℝ • (x₂ i - x₁ i)) := by
    conv_lhs => rw [show u₂ i = u₁ i + (u₂ i - u₁ i) from (add_sub_cancel _ _).symm,
      show x₂ i = x₁ i + (x₂ i - x₁ i) from (add_sub_cancel _ _).symm]
    rw [inner_add_left, inner_add_right, inner_add_right, add_smul, add_smul, add_smul,
      smul_add, smul_add, smul_add, smul_add]; abel
  rw [show ((κ / N) • ∑ k : Fin N, (x₂ k - ⟪x₂ i, x₂ k⟫_ℝ • x₂ i) +
        (u₂ i - ⟪u₂ i, x₂ i⟫_ℝ • x₂ i)) -
      ((κ / N) • ∑ k : Fin N, (x₁ k - ⟪x₁ i, x₁ k⟫_ℝ • x₁ i) +
        (u₁ i - ⟪u₁ i, x₁ i⟫_ℝ • x₁ i)) =
      (κ / N) • ((∑ k : Fin N, (x₂ k - ⟪x₂ i, x₂ k⟫_ℝ • x₂ i)) -
          ∑ k : Fin N, (x₁ k - ⟪x₁ i, x₁ k⟫_ℝ • x₁ i)) +
        ((u₂ i - ⟪u₂ i, x₂ i⟫_ℝ • x₂ i) - (u₁ i - ⟪u₁ i, x₁ i⟫_ℝ • x₁ i)) by
      rw [smul_sub]; abel,
    hsum_eq, hctrl_eq, smul_sub]
  abel

private lemma norm_firstOrderRemRHS_le {N d : ℕ} (κ : ℝ)
    {x₁ u₁ Δ δu : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx₁ : ∀ j : Fin N, ‖x₁ j‖ ≤ 1) (hΔ : ∀ j : Fin N, ‖Δ j‖ ≤ 2) :
    ‖firstOrderRemRHS κ x₁ u₁ Δ δu‖ ≤
      5 * |κ| * ‖Δ‖ ^ 2 + 4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ + (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [firstOrderRemRHS]
  have hΔi : ‖Δ i‖ ≤ ‖Δ‖ := norm_le_pi_norm Δ i
  have hk_term : ∀ k : Fin N,
      ‖⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i +
        ⟪x₁ i, Δ k⟫_ℝ • Δ i + ⟪Δ i, Δ k⟫_ℝ • Δ i‖ ≤ 5 * ‖Δ‖ ^ 2 := fun k ↦ by
    have hΔk := norm_le_pi_norm Δ k
    have t1 := norm_inner_smul_le (Δ i) (Δ k) (x₁ i) hΔi hΔk (hx₁ i)
    have t2 := norm_inner_smul_le (Δ i) (x₁ k) (Δ i) hΔi (hx₁ k) hΔi
    have t3 := norm_inner_smul_le (x₁ i) (Δ k) (Δ i) (hx₁ i) hΔk hΔi
    have t4 := norm_inner_smul_le (Δ i) (Δ k) (Δ i) hΔi hΔk (hΔ i)
    calc _ ≤ ‖⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i + ⟪x₁ i, Δ k⟫_ℝ • Δ i‖ +
            ‖⟪Δ i, Δ k⟫_ℝ • Δ i‖ := norm_add_le _ _
      _ ≤ ‖⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i‖ + ‖⟪x₁ i, Δ k⟫_ℝ • Δ i‖ +
            ‖⟪Δ i, Δ k⟫_ℝ • Δ i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖⟪Δ i, Δ k⟫_ℝ • x₁ i‖ + ‖⟪Δ i, x₁ k⟫_ℝ • Δ i‖ + ‖⟪x₁ i, Δ k⟫_ℝ • Δ i‖ +
            ‖⟪Δ i, Δ k⟫_ℝ • Δ i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖Δ‖ * ‖Δ‖ * 1 + ‖Δ‖ * 1 * ‖Δ‖ + 1 * ‖Δ‖ * ‖Δ‖ + ‖Δ‖ * ‖Δ‖ * 2 := by linarith
      _ = 5 * ‖Δ‖ ^ 2 := by ring
  have hpart1 :
      ‖-((κ / N) • ∑ k : Fin N,
          (⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i +
            ⟪x₁ i, Δ k⟫_ℝ • Δ i + ⟪Δ i, Δ k⟫_ℝ • Δ i))‖ ≤ 5 * |κ| * ‖Δ‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    calc |κ / (N : ℝ)| * ‖∑ k : Fin N,
          (⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i +
            ⟪x₁ i, Δ k⟫_ℝ • Δ i + ⟪Δ i, Δ k⟫_ℝ • Δ i)‖
      _ ≤ |κ / (N : ℝ)| * ∑ k : Fin N,
            ‖⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i +
              ⟪x₁ i, Δ k⟫_ℝ • Δ i + ⟪Δ i, Δ k⟫_ℝ • Δ i‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ |κ / (N : ℝ)| * ∑ _k : Fin N, (5 * ‖Δ‖ ^ 2) := by gcongr with k _; exact hk_term k
      _ = (|κ / (N : ℝ)| * (N : ℝ)) * (5 * ‖Δ‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ |κ| * (5 * ‖Δ‖ ^ 2) := by gcongr; exact abs_div_nat_mul_le κ N
      _ = 5 * |κ| * ‖Δ‖ ^ 2 := by ring
  have c1 := norm_inner_smul_le (δu i) (Δ i) (x₁ i) le_rfl hΔi (hx₁ i)
  have c2 := norm_inner_smul_le (δu i) (x₁ i) (Δ i) le_rfl (hx₁ i) hΔi
  have c3 := norm_inner_smul_le (δu i) (Δ i) (Δ i) le_rfl hΔi (hΔ i)
  have c4 := norm_inner_smul_le (u₁ i) (Δ i) (Δ i) le_rfl hΔi hΔi
  have hpart2 :
      ‖⟪δu i, Δ i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δ i +
        ⟪δu i, Δ i⟫_ℝ • Δ i + ⟪u₁ i, Δ i⟫_ℝ • Δ i‖ ≤
      4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ + (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 := by
    have hδu_sum : ‖δu i‖ ≤ ∑ j : Fin N, ‖δu j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (δu j)) (Finset.mem_univ i)
    have hu1_sum : ‖u₁ i‖ ≤ ∑ j : Fin N, ‖u₁ j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (u₁ j)) (Finset.mem_univ i)
    calc _ ≤ ‖⟪δu i, Δ i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δ i + ⟪δu i, Δ i⟫_ℝ • Δ i‖ +
            ‖⟪u₁ i, Δ i⟫_ℝ • Δ i‖ := norm_add_le _ _
      _ ≤ ‖⟪δu i, Δ i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δ i‖ + ‖⟪δu i, Δ i⟫_ℝ • Δ i‖ +
            ‖⟪u₁ i, Δ i⟫_ℝ • Δ i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖⟪δu i, Δ i⟫_ℝ • x₁ i‖ + ‖⟪δu i, x₁ i⟫_ℝ • Δ i‖ + ‖⟪δu i, Δ i⟫_ℝ • Δ i‖ +
            ‖⟪u₁ i, Δ i⟫_ℝ • Δ i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖δu i‖ * ‖Δ‖ * 1 + ‖δu i‖ * 1 * ‖Δ‖ + ‖δu i‖ * ‖Δ‖ * 2 + ‖u₁ i‖ * ‖Δ‖ * ‖Δ‖ := by
          linarith
      _ = 4 * ‖δu i‖ * ‖Δ‖ + ‖u₁ i‖ * ‖Δ‖ ^ 2 := by ring
      _ ≤ 4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ + (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 := by gcongr
  calc _ ≤ ‖-((κ / N) • ∑ k : Fin N,
            (⟪Δ i, Δ k⟫_ℝ • x₁ i + ⟪Δ i, x₁ k⟫_ℝ • Δ i +
              ⟪x₁ i, Δ k⟫_ℝ • Δ i + ⟪Δ i, Δ k⟫_ℝ • Δ i))‖ +
          ‖⟪δu i, Δ i⟫_ℝ • x₁ i + ⟪δu i, x₁ i⟫_ℝ • Δ i +
            ⟪δu i, Δ i⟫_ℝ • Δ i + ⟪u₁ i, Δ i⟫_ℝ • Δ i‖ := norm_sub_le _ _
    _ ≤ 5 * |κ| * ‖Δ‖ ^ 2 +
          (4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ + (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2) :=
        add_le_add hpart1 hpart2
    _ = 5 * |κ| * ‖Δ‖ ^ 2 + 4 * (∑ j : Fin N, ‖δu j‖) * ‖Δ‖ + (∑ j : Fin N, ‖u₁ j‖) * ‖Δ‖ ^ 2 := by
        ring

private lemma sphere_of_isFirstOrderSol {N d : ℕ} {κ T : ℝ} (hT : 0 < T)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsOnSphereConfig x₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderSol κ T x₀ u x) :
    ∀ t ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x t) := by
  obtain ⟨x_uniq, _, hsp, huniq⟩ := firstOrder_existsUnique_global (κ := κ) hT hinit hu
  intro t ht; rw [huniq x hx ht]; exact hsp t ht

lemma isAdmissibleControl_pert {N d : ℕ} {T : ℝ}
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du) (ε : ℝ) :
    IsAdmissibleControl T (fun i t ↦ u i t + ε • du i t) :=
  (isAdmissibleControl_iff T _).mpr fun i ↦
    ((isAdmissibleControl_iff T u).mp hu i).add
      (((isAdmissibleControl_iff T du).mp hdu i).const_smul ε)

private lemma norm_firstOrderCtrlLin_le {N d : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : IsOnSphereConfig x)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖firstOrderCtrlLin (fun _ ↦ x) (fun i _ ↦ w i) 0‖ ≤ 2 * ∑ j : Fin N, ‖w j‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [firstOrderCtrlLin]
  have h1 := norm_inner_smul_le (w i) (x i) (x i) le_rfl
    (by rw [(isOnSphereConfig_iff _).mp hx i]) (by rw [(isOnSphereConfig_iff _).mp hx i])
  calc ‖w i - ⟪w i, x i⟫_ℝ • x i‖ ≤ ‖w i‖ + ‖⟪w i, x i⟫_ℝ • x i‖ := norm_sub_le _ _
    _ ≤ ‖w i‖ + ‖w i‖ * 1 * 1 := by linarith
    _ = 2 * ‖w i‖ := by ring
    _ ≤ 2 * ∑ j : Fin N, ‖w j‖ := by
        gcongr; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_univ i)

private lemma firstOrder_perturbation_state_bound {N d : ℕ} {κ T : ℝ} (hT : 0 < T)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsOnSphereConfig x₀)
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderSol κ T x₀ u x) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (ε : ℝ) (x_ε : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsFirstOrderSol κ T x₀ (fun i t ↦ u i t + ε • du i t) x_ε →
        ∀ t ∈ Icc (0 : ℝ) T, ‖x_ε t - x t‖ ≤ C₁ * |ε| := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  have hx_sp := sphere_of_isFirstOrderSol hT hinit hu hx
  obtain ⟨hx_ac, hx0, hx_d⟩ := (isFirstOrderSol_iff κ T x₀ u x).mp hx
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hu' j))
  have hdu_int : ∀ j : Fin N, IntegrableOn (du j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hdu' j))
  let L₁ : ℝ → ℝ := fun t ↦ 14 * |κ| + 4 * ∑ j : Fin N, ‖u j t‖
  let g₁ : ℝ → ℝ := fun t ↦ ∑ j : Fin N, ‖du j t‖
  have hL₁_int : IntegrableOn L₁ (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul 4)
  have hg₁_int : IntegrableOn g₁ (Icc 0 T) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hdu_int j).norm
  let C₁ : ℝ := (10 * ∫ s in (0 : ℝ)..T, g₁ s) * Real.exp (∫ s in (0 : ℝ)..T, L₁ s)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (Real.exp_pos _).le
  refine ⟨C₁, hC₁_nn, fun ε x_ε hx_ε t ht ↦ ?_⟩
  have hxe_sp := sphere_of_isFirstOrderSol hT hinit (isAdmissibleControl_pert hu hdu ε) hx_ε
  obtain ⟨hxe_ac, hxe0, hxe_d⟩ :=
    (isFirstOrderSol_iff κ T x₀ (fun i s ↦ u i s + ε • du i s) x_ε).mp hx_ε
  have hbound : ∀ s ∈ Icc 0 T,
      ‖firstOrderRHS κ (fun i τ ↦ u i τ + ε • du i τ) s (x_ε s) -
          firstOrderRHS κ u s (x s)‖ ≤
        L₁ s * ‖x_ε s - x s‖ + (10 * |ε|) * g₁ s := by
    intro s hs
    have hΔ_le2 : ∀ i : Fin N, ‖x_ε s i - x s i‖ ≤ 2 := fun i ↦ by
      calc ‖x_ε s i - x s i‖ ≤ ‖x_ε s i‖ + ‖x s i‖ := norm_sub_le _ _
        _ = 2 := by
            rw [(isOnSphereConfig_iff _).mp (hxe_sp s hs) i,
              (isOnSphereConfig_iff _).mp (hx_sp s hs) i]; norm_num
    have hΔ_norm_le2 : ‖x_ε s - x s‖ ≤ 2 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hΔ_le2
    have hlin := norm_firstOrderLinMap_le κ zero_le_one
      (fun i ↦ by rw [(isOnSphereConfig_iff _).mp (hx_sp s hs) i])
      (fun i ↦ u i s) (x_ε s - x s)
    have hctrl : ‖firstOrderCtrlLin (fun _ ↦ x s) (fun i _ ↦ ε • du i s) 0‖ ≤
        2 * |ε| * g₁ s := by
      have h := norm_firstOrderCtrlLin_le (hx_sp s hs) (fun i ↦ ε • du i s)
      have hsum : (∑ j : Fin N, ‖ε • du j s‖) = |ε| * g₁ s := by
        dsimp only [g₁]; simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
      linarith
    have hrem := norm_firstOrderRemRHS_le κ (x₁ := x s) (u₁ := fun i ↦ u i s)
      (Δ := x_ε s - x s) (δu := fun i ↦ ε • du i s)
      (fun i ↦ by rw [(isOnSphereConfig_iff _).mp (hx_sp s hs) i]) hΔ_le2
    have hvec : firstOrderRHS κ (fun i τ ↦ u i τ + ε • du i τ) s (x_ε s) -
        firstOrderRHS κ u s (x s) =
        firstOrderLinMap κ (fun _ ↦ x s) (fun i _ ↦ u i s) 0 (x_ε s - x s) +
        firstOrderCtrlLin (fun _ ↦ x s) (fun i _ ↦ ε • du i s) 0 +
        firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s) := by
      funext i
      have hu_diff :
          (fun j ↦ u j s + ε • du j s) - (fun j ↦ u j s) = fun j ↦ ε • du j s := by
        funext j; exact add_sub_cancel_left _ _
      have hexp := firstOrderRHS_sub_expand κ (x s) (x_ε s) (fun j ↦ u j s)
        (fun j ↦ u j s + ε • du j s) i
      simp only [firstOrderRHS_apply] at hexp
      simp only [Pi.sub_apply, Pi.add_apply, firstOrderRHS_apply]
      rw [hexp, hu_diff]
      simp only [add_sub_cancel_left]
    have hsq : ‖x_ε s - x s‖ ^ 2 ≤ 2 * ‖x_ε s - x s‖ := by
      nlinarith [norm_nonneg (x_ε s - x s), hΔ_norm_le2]
    have hsum_du : (∑ j : Fin N, ‖ε • du j s‖) = |ε| * g₁ s := by
      dsimp only [g₁]; simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
    have hlin' : ‖firstOrderLinMap κ (fun _ ↦ x s) (fun i _ ↦ u i s) 0 (x_ε s - x s)‖ ≤
        (4 * |κ| + 2 * ∑ j : Fin N, ‖u j s‖) * ‖x_ε s - x s‖ := by
      norm_num at hlin; exact hlin
    have hrem' : ‖firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s)‖ ≤
        5 * |κ| * (2 * ‖x_ε s - x s‖) + 4 * (|ε| * g₁ s) * 2 +
          (∑ j : Fin N, ‖u j s‖) * (2 * ‖x_ε s - x s‖) := by
      rw [hsum_du] at hrem
      calc ‖firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s)‖
        _ ≤ 5 * |κ| * ‖x_ε s - x s‖ ^ 2 + 4 * (|ε| * g₁ s) * ‖x_ε s - x s‖ +
              (∑ j : Fin N, ‖u j s‖) * ‖x_ε s - x s‖ ^ 2 := hrem
        _ ≤ 5 * |κ| * (2 * ‖x_ε s - x s‖) + 4 * (|ε| * g₁ s) * 2 +
              (∑ j : Fin N, ‖u j s‖) * (2 * ‖x_ε s - x s‖) := by gcongr
    calc ‖firstOrderRHS κ (fun i τ ↦ u i τ + ε • du i τ) s (x_ε s) -
            firstOrderRHS κ u s (x s)‖
      _ ≤ ‖firstOrderLinMap κ (fun _ ↦ x s) (fun i _ ↦ u i s) 0 (x_ε s - x s) +
            firstOrderCtrlLin (fun _ ↦ x s) (fun i _ ↦ ε • du i s) 0‖ +
            ‖firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s)
              (fun i ↦ ε • du i s)‖ := by rw [hvec]; exact norm_add_le _ _
      _ ≤ ‖firstOrderLinMap κ (fun _ ↦ x s) (fun i _ ↦ u i s) 0 (x_ε s - x s)‖ +
            ‖firstOrderCtrlLin (fun _ ↦ x s) (fun i _ ↦ ε • du i s) 0‖ +
            ‖firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s)
              (fun i ↦ ε • du i s)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (4 * |κ| + 2 * ∑ j : Fin N, ‖u j s‖) * ‖x_ε s - x s‖ + 2 * |ε| * g₁ s +
          (5 * |κ| * (2 * ‖x_ε s - x s‖) + 4 * (|ε| * g₁ s) * 2 +
            (∑ j : Fin N, ‖u j s‖) * (2 * ‖x_ε s - x s‖)) := by linarith
      _ = L₁ s * ‖x_ε s - x s‖ + (10 * |ε|) * g₁ s := by dsimp only [L₁]; ring
  have hgron := gronwall_of_ac_deriv_bound hT.le (by positivity : 0 ≤ 10 * |ε|)
    (hxe_ac.sub hx_ac) (by simp [hxe0, hx0])
    (by filter_upwards [hxe_d, hx_d] with s h1 h2; exact h1.sub h2)
    hL₁_int hg₁_int (fun _ ↦ by dsimp [L₁]; positivity)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hbound t ht
  calc ‖x_ε t - x t‖
    _ ≤ ((10 * |ε|) * ∫ s in (0 : ℝ)..T, g₁ s) * Real.exp (∫ s in (0 : ℝ)..T, L₁ s) := hgron
    _ = C₁ * |ε| := by dsimp only [C₁]; ring

private lemma integrableOn_ctrlLin_hilbert {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_sp : ∀ t ∈ Icc (0 : ℝ) T, IsOnSphereConfig (x t))
    {du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hdu : IsAdmissibleControl T du) :
    IntegrableOn (fun t ↦ toHilbert (firstOrderCtrlLin x du t)) (Icc 0 T) := by
  let singleCLM := fun i : Fin N ↦
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  have hdu_int : ∀ j : Fin N, IntegrableOn (du j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_of_memLp_two hT (hdu' j))
  have hmeas : AEStronglyMeasurable (fun t ↦ toHilbert (firstOrderCtrlLin x du t))
      (volume.restrict (Icc 0 T)) := by
    refine toHilbert.continuous.comp_aestronglyMeasurable ?_
    have heq : firstOrderCtrlLin x du =
        fun t ↦ ∑ i : Fin N, singleCLM i (firstOrderCtrlLin x du t i) := by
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
  refine (((integrable_finsetSum Finset.univ fun j _ ↦ (hdu_int j).norm).const_mul 2).const_mul
    (Real.sqrt N)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (norm_toHilbert_le _).trans
    (mul_le_mul_of_nonneg_left (norm_firstOrderCtrlLin_le (hx_sp t ht) (fun j ↦ du j t))
      (Real.sqrt_nonneg N))

private lemma firstOrder_variational_linear_approx {N d : ℕ} {κ T : ℝ} (hT : 0 < T)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsOnSphereConfig x₀)
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : IsFirstOrderSol κ T x₀ u x) :
    ∃ (y : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (C₂ : ℝ),
      ContinuousOn y (Icc 0 T) ∧ y 0 = 0 ∧ 0 ≤ C₂ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        y t = ∫ s in (0 : ℝ)..t,
          (firstOrderLinMap κ x u s (y s) + firstOrderCtrlLin x du s)) ∧
      ∀ (ε : ℝ) (x_ε : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsFirstOrderSol κ T x₀ (fun i t ↦ u i t + ε • du i t) x_ε →
        ∀ t ∈ Icc (0 : ℝ) T, ‖x_ε t - x t - ε • y t‖ ≤ C₂ * ε ^ 2 := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  have hx_sp := sphere_of_isFirstOrderSol hT hinit hu hx
  obtain ⟨hx_ac, hx0, hx_d⟩ := (isFirstOrderSol_iff κ T x₀ u x).mp hx
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hx_ac; rwa [uIcc_of_le hT.le] at h
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hu' j))
  have hdu_int : ∀ j : Fin N, IntegrableOn (du j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le (hdu' j))
  obtain ⟨C₁, hC₁_nn, hΔ_lip⟩ := firstOrder_perturbation_state_bound hT hinit hu hdu hx
  let A : ℝ → StateHilbert N d →L[ℝ] StateHilbert N d := firstOrderLinCLM κ x u
  let vH : ℝ → StateHilbert N d := fun t ↦ toHilbert (firstOrderCtrlLin x du t)
  have hv_int : IntegrableOn vH (Icc 0 T) :=
    integrableOn_ctrlLin_hilbert hT.le hx_cont hx_sp hdu
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (A := A) (g := vH) hT.le
    (aestronglyMeasurable_firstOrderLinCLM κ hx_cont hu)
    (integrableOn_norm_firstOrderLinCLM κ hT.le hx_cont hu) hv_int
  let yH : ℝ → StateHilbert N d := hlin.forwardSol 0
  let y : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ toHilbert.symm (yH t)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    toHilbert.symm.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hlin.absolutelyContinuousOnInterval_forwardSol 0)
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hy_ac; rwa [uIcc_of_le hT.le] at h
  have hy0 : y 0 = 0 := by simp [y, yH]
  have hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt y (firstOrderLinMap κ x u t (y t) + firstOrderCtrlLin x du t) t := by
    filter_upwards [hlin.ae_hasDerivAt_forwardSol 0] with t ht
    have hd := hasDerivAt_toHilbert_symm ht
    have hrhs : toHilbert.symm (A t (yH t) + vH t) =
        firstOrderLinMap κ x u t (y t) + firstOrderCtrlLin x du t := by
      dsimp only [A, vH, y]
      rw [map_add, firstOrderLinCLM_apply, toHilbert.symm_apply_apply, toHilbert.symm_apply_apply]
    rwa [hrhs] at hd
  have hy_int : ∀ t ∈ Icc 0 T,
      y t = ∫ s in (0 : ℝ)..t, (firstOrderLinMap κ x u s (y s) + firstOrderCtrlLin x du s) := by
    intro t ht
    have h1 := hlin.forwardSol_eq_add_intervalIntegral 0 t ht
    have h2 : toHilbert.symm (yH t) =
        toHilbert.symm (0 + ∫ s in (0 : ℝ)..t, (A s (yH s) + vH s)) := congrArg _ h1
    have hii : IntervalIntegrable (fun s ↦ A s (yH s) + vH s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hlin.integrableOn_comp (hlin.continuousOn_forwardSol 0)).mono_set
          (Icc_subset_Icc_right ht.2))
    have hcomm := toHilbert.symm.toContinuousLinearMap.intervalIntegral_comp_comm hii
    simp only [ContinuousLinearEquiv.coe_coe] at hcomm
    rw [map_add, map_zero, zero_add, ← hcomm] at h2
    refine h2.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    dsimp only [A, vH, y]
    rw [map_add, firstOrderLinCLM_apply, toHilbert.symm_apply_apply, toHilbert.symm_apply_apply]
  let L₂ : ℝ → ℝ := fun t ↦ 4 * |κ| + 2 * ∑ j : Fin N, ‖u j t‖
  let g₂ : ℝ → ℝ := fun t ↦
    5 * |κ| * C₁ ^ 2 + 4 * C₁ * (∑ j : Fin N, ‖du j t‖) + C₁ ^ 2 * ∑ j : Fin N, ‖u j t‖
  have hL₂_int : IntegrableOn L₂ (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul 2)
  have hg₂_int : IntegrableOn g₂ (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hdu_int j).norm).const_mul (4 * C₁))).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul (C₁ ^ 2))
  let C₂ : ℝ := (∫ s in (0 : ℝ)..T, g₂ s) * Real.exp (∫ s in (0 : ℝ)..T, L₂ s)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by dsimp [g₂]; positivity)
    (Real.exp_pos _).le
  refine ⟨y, C₂, hy_cont, hy0, hC₂_nn, hy_int, fun ε x_ε hx_ε t ht ↦ ?_⟩
  have hxe_sp := sphere_of_isFirstOrderSol hT hinit (isAdmissibleControl_pert hu hdu ε) hx_ε
  obtain ⟨hxe_ac, hxe0, hxe_d⟩ :=
    (isFirstOrderSol_iff κ T x₀ (fun i s ↦ u i s + ε • du i s) x_ε).mp hx_ε
  have he_ac : AbsolutelyContinuousOnInterval (fun s ↦ x_ε s - x s - ε • y s) 0 T :=
    (hxe_ac.sub hx_ac).sub (hy_ac.const_smul ε)
  have he_d : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ x_ε τ - x τ - ε • y τ)
        (firstOrderLinMap κ x u s (x_ε s - x s - ε • y s) +
          firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s)) s := by
    filter_upwards [hxe_d, hx_d, hy_deriv] with s h1 h2 h3
    have hd := (h1.sub h2).sub (h3.const_smul ε)
    have hrhs : firstOrderRHS κ (fun i τ ↦ u i τ + ε • du i τ) s (x_ε s) -
        firstOrderRHS κ u s (x s) -
        ε • (firstOrderLinMap κ x u s (y s) + firstOrderCtrlLin x du s) =
        firstOrderLinMap κ x u s (x_ε s - x s - ε • y s) +
          firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s) := by
      funext i
      have hu_diff :
          (fun j ↦ u j s + ε • du j s) - (fun j ↦ u j s) = fun j ↦ ε • du j s := by
        funext j; exact add_sub_cancel_left _ _
      have hexp := firstOrderRHS_sub_expand κ (x s) (x_ε s) (fun j ↦ u j s)
        (fun j ↦ u j s + ε • du j s) i
      simp only [firstOrderRHS_apply] at hexp
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, firstOrderRHS_apply]
      rw [hexp, hu_diff]
      have hlin_at : firstOrderLinMap κ (fun _ ↦ x s) (fun j _ ↦ u j s) 0 (x_ε s - x s) i =
          firstOrderLinMap κ x u s (x_ε s - x s) i := by
        simp only [firstOrderLinMap_apply]
      have hlin_sub : firstOrderLinMap κ x u s (x_ε s - x s - ε • y s) i =
          firstOrderLinMap κ x u s (x_ε s - x s) i - ε • firstOrderLinMap κ x u s (y s) i := by
        have hmaps : toHilbert (x_ε s - x s - ε • y s) =
            toHilbert (x_ε s - x s) - ε • toHilbert (y s) := by
          rw [map_sub, map_smul]
        have hclm : firstOrderLinCLM κ x u s (toHilbert (x_ε s - x s - ε • y s)) =
            firstOrderLinCLM κ x u s (toHilbert (x_ε s - x s)) -
              ε • firstOrderLinCLM κ x u s (toHilbert (y s)) := by
          rw [hmaps, map_sub, map_smul]
        rw [firstOrderLinCLM_apply, firstOrderLinCLM_apply, firstOrderLinCLM_apply,
          toHilbert.symm_apply_apply, toHilbert.symm_apply_apply,
          toHilbert.symm_apply_apply] at hclm
        have h := congrArg toHilbert.symm hclm
        rw [map_sub, map_smul, toHilbert.symm_apply_apply, toHilbert.symm_apply_apply,
          toHilbert.symm_apply_apply] at h
        exact congrFun h i
      have hctrl_smul :
          firstOrderCtrlLin (fun _ ↦ x s) (fun j _ ↦ u j s + ε • du j s - u j s) 0 i =
            ε • firstOrderCtrlLin x du s i := by
        simp [firstOrderCtrlLin, inner_smul_left, smul_sub, smul_smul]
      rw [hlin_at, hlin_sub, hctrl_smul, smul_add]
      abel
    rwa [hrhs] at hd
  have hbound : ∀ s ∈ Icc 0 T,
      ‖firstOrderLinMap κ x u s (x_ε s - x s - ε • y s) +
          firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s)‖ ≤
        L₂ s * ‖x_ε s - x s - ε • y s‖ + (ε ^ 2) * g₂ s := by
    intro s hs
    have hΔ_le2 : ∀ i : Fin N, ‖x_ε s i - x s i‖ ≤ 2 := fun i ↦ by
      calc ‖x_ε s i - x s i‖ ≤ ‖x_ε s i‖ + ‖x s i‖ := norm_sub_le _ _
        _ = 2 := by
            rw [(isOnSphereConfig_iff _).mp (hxe_sp s hs) i,
              (isOnSphereConfig_iff _).mp (hx_sp s hs) i]; norm_num
    have hlin := norm_firstOrderLinMap_le κ zero_le_one
      (fun i ↦ by rw [(isOnSphereConfig_iff _).mp (hx_sp s hs) i])
      (fun i ↦ u i s) (x_ε s - x s - ε • y s)
    have hrem := norm_firstOrderRemRHS_le κ (x₁ := x s) (u₁ := fun i ↦ u i s)
      (Δ := x_ε s - x s) (δu := fun i ↦ ε • du i s)
      (fun i ↦ by rw [(isOnSphereConfig_iff _).mp (hx_sp s hs) i]) hΔ_le2
    have hΔ_s : ‖x_ε s - x s‖ ≤ C₁ * |ε| := hΔ_lip ε x_ε hx_ε s hs
    have hΔ_sq : ‖x_ε s - x s‖ ^ 2 ≤ C₁ ^ 2 * ε ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hΔ_s 2
      have h2 : (C₁ * |ε|) ^ 2 = C₁ ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]
      linarith
    have hsum_du : (∑ j : Fin N, ‖ε • du j s‖) * ‖x_ε s - x s‖ ≤
        C₁ * (∑ j : Fin N, ‖du j s‖) * ε ^ 2 := by
      have h1 : (∑ j : Fin N, ‖ε • du j s‖) = |ε| * ∑ j : Fin N, ‖du j s‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
      rw [h1]
      calc (|ε| * ∑ j : Fin N, ‖du j s‖) * ‖x_ε s - x s‖
        _ ≤ (|ε| * ∑ j : Fin N, ‖du j s‖) * (C₁ * |ε|) := by gcongr
        _ = C₁ * (∑ j : Fin N, ‖du j s‖) * (|ε| ^ 2) := by ring
        _ = C₁ * (∑ j : Fin N, ‖du j s‖) * ε ^ 2 := by rw [sq_abs]
    have hlin_eq : firstOrderLinMap κ x u s (x_ε s - x s - ε • y s) =
        firstOrderLinMap κ (fun _ ↦ x s) (fun i _ ↦ u i s) 0 (x_ε s - x s - ε • y s) := by
      funext j; simp [firstOrderLinMap_apply]
    have hl : ‖firstOrderLinMap κ x u s (x_ε s - x s - ε • y s)‖ ≤
        L₂ s * ‖x_ε s - x s - ε • y s‖ := by
      rw [hlin_eq]
      norm_num at hlin
      dsimp only [L₂]
      exact hlin
    have hr : ‖firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s)‖ ≤
        (ε ^ 2) * g₂ s := by
      calc ‖firstOrderRemRHS κ (x s) (fun i ↦ u i s) (x_ε s - x s) (fun i ↦ ε • du i s)‖
        _ ≤ 5 * |κ| * ‖x_ε s - x s‖ ^ 2 +
              4 * ((∑ j : Fin N, ‖ε • du j s‖) * ‖x_ε s - x s‖) +
              (∑ j : Fin N, ‖u j s‖) * ‖x_ε s - x s‖ ^ 2 := by linarith [hrem]
        _ ≤ 5 * |κ| * (C₁ ^ 2 * ε ^ 2) + 4 * (C₁ * (∑ j : Fin N, ‖du j s‖) * ε ^ 2) +
              (∑ j : Fin N, ‖u j s‖) * (C₁ ^ 2 * ε ^ 2) := by gcongr
        _ = (ε ^ 2) * g₂ s := by dsimp only [g₂]; ring
    exact (norm_add_le _ _).trans (add_le_add hl hr)
  have hgron := gronwall_of_ac_deriv_bound hT.le (sq_nonneg ε) he_ac
    (by simp [hxe0, hx0, hy0]) he_d hL₂_int hg₂_int
    (fun _ ↦ by dsimp [L₂]; positivity) (fun _ ↦ by dsimp [g₂]; positivity) hbound t ht
  calc ‖x_ε t - x t - ε • y t‖
    _ ≤ (ε ^ 2 * ∫ s in (0 : ℝ)..T, g₂ s) * Real.exp (∫ s in (0 : ℝ)..T, L₂ s) := hgron
    _ = C₂ * ε ^ 2 := by dsimp only [C₂]; ring

/-- Directional Fréchet derivative of `firstOrderCost` at `ε = 0` along any admissible control
perturbation `du`, represented by the `L²` gradient `firstOrderGrad` (`\eqref{gradfirst}`). -/
theorem firstOrderCost_hasDerivAt_perturbation {N d : ℕ} {κ T lam : ℝ}
    (hT : 0 < T)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsOnSphereConfig x₀)
    {u du : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) (hdu : IsAdmissibleControl T du)
    {x p : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderSol κ T x₀ u x)
    (hp : IsFirstOrderAdjointSol κ T x u p)
    (x_eps : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (hx_eps : ∀ ε : ℝ, IsFirstOrderSol κ T x₀ (fun i t ↦ u i t + ε • du i t) (x_eps ε)) :
    HasDerivAt
      (fun ε : ℝ ↦ firstOrderCost T lam (x_eps ε) (fun i t ↦ u i t + ε • du i t))
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪firstOrderGrad lam u x p i t, du i t⟫_ℝ) 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hconst : (fun ε : ℝ ↦ firstOrderCost T lam (x_eps ε) (fun i t ↦ u i t + ε • du i t)) =
        fun _ ↦ 0 := by ext ε; simp [firstOrderCost_def]
    rw [hconst]; simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : NeZero N := ⟨hN.ne'⟩
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hdu' := (isAdmissibleControl_iff T du).mp hdu
  have hx_sp := sphere_of_isFirstOrderSol hT hinit hu hx
  obtain ⟨hx_ac, _, _⟩ := (isFirstOrderSol_iff κ T x₀ u x).mp hx
  obtain ⟨hp_ac, hpT, hp_d⟩ := (isFirstOrderAdjointSol_iff κ T x u p).mp hp
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hx_ac; rwa [uIcc_of_le hT.le] at h
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hp_ac; rwa [uIcc_of_le hT.le] at h
  obtain ⟨y, C₂, hy_cont, hy0, hC₂_nn, hy_int, he_quad⟩ :=
    firstOrder_variational_linear_approx hT hinit hu hdu hx
  let A : ℝ → StateHilbert N d →L[ℝ] StateHilbert N d := firstOrderLinCLM κ x u
  let vH : ℝ → StateHilbert N d := fun t ↦ toHilbert (firstOrderCtrlLin x du t)
  let gH : ℝ → StateHilbert N d := fun t ↦ toHilbert (firstOrderCostGradX x t)
  have hv_int : IntegrableOn vH (Icc 0 T) :=
    integrableOn_ctrlLin_hilbert hT.le hx_cont hx_sp hdu
  have hA_meas := aestronglyMeasurable_firstOrderLinCLM κ hx_cont hu
  have hA_norm := integrableOn_norm_firstOrderLinCLM κ hT.le hx_cont hu
  have hg_int : IntegrableOn gH (Icc 0 T) :=
    (continuousOn_costGradX_hilbert hx_cont).integrableOn_Icc
  have hneg_lip := ODE.isCaratheodoryLipschitzOn_neg_adjoint (A := A) (g := gH)
    hT.le hA_meas hA_norm hg_int
  have hlin := ODE.isCaratheodoryLipschitzOn_linear (A := A) (g := vH) hT.le hA_meas hA_norm hv_int
  have hpH_sol : ∀ t ∈ Icc 0 T,
      toHilbert (p t) = toHilbert (p T) +
        ∫ s in t..T, ((A s).adjoint (toHilbert (p s)) + gH s) := by
    have hpH_d : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ toHilbert (p s))
          (-(A t).adjoint (toHilbert (p t)) - gH t) t := by
      filter_upwards [hp_d] with t ht
      have hd := hasDerivAt_toHilbert ht
      have hrhs : toHilbert (-firstOrderAdjointNegRHS κ x u t (p t)) =
          -(A t).adjoint (toHilbert (p t)) - gH t := by
        dsimp only [A, gH]
        rw [adjoint_firstOrderLinCLM_apply, toHilbert.symm_apply_apply, ← map_neg, ← map_sub]
        refine congrArg toHilbert ?_
        rw [firstOrderAdjointNegRHS_eq_add]
        funext i
        simp only [Pi.neg_apply, Pi.sub_apply]
        abel
      rwa [hrhs] at hd
    have hiff :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hT.le (hneg_lip.integrableOn_comp (toHilbert.continuous.comp_continuousOn hp_cont))).mp
        ⟨toHilbert.lipschitzWith.comp_absolutelyContinuousOnInterval hp_ac, hpH_d⟩
    intro t ht
    have h1 := hiff t ht
    dsimp only [Function.comp_apply] at h1
    have hneg : -(∫ s in t..T, (-(A s).adjoint (toHilbert (p s)) - gH s)) =
        ∫ s in t..T, ((A s).adjoint (toHilbert (p s)) + gH s) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by abel
    rw [h1, sub_eq_add_neg, hneg]
  have hyH_sol : ∀ t ∈ Icc 0 T,
      toHilbert (y t) = toHilbert (y 0) + ∫ s in (0 : ℝ)..t, (A s (toHilbert (y s)) + vH s) := by
    intro t ht
    have hii : IntervalIntegrable
        (fun s ↦ firstOrderLinMap κ x u s (y s) + firstOrderCtrlLin x du s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (IntegrableOn.congr_fun
          (toHilbert.symm.toContinuousLinearMap.integrable_comp
            ((hlin.integrableOn_comp (toHilbert.continuous.comp_continuousOn hy_cont)).mono_set
              (Icc_subset_Icc_right ht.2)))
          (fun s _ ↦ by
            simp only [A, vH, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
              map_add, firstOrderLinCLM_apply, ContinuousLinearEquiv.symm_apply_apply])
          measurableSet_Icc)
    have hcomm := toHilbert.toContinuousLinearMap.intervalIntegral_comp_comm hii
    simp only [ContinuousLinearEquiv.coe_coe] at hcomm
    rw [hy0, map_zero, zero_add, hy_int t ht, ← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [A, vH]; rw [map_add, firstOrderLinCLM_apply, toHilbert.symm_apply_apply]
  have hdual := ODE.inner_adjoint_sub_eq_integral (A := A) hT.le hA_meas hA_norm hv_int hg_int
    (toHilbert.continuous.comp_continuousOn hy_cont)
    (toHilbert.continuous.comp_continuousOn hp_cont) hyH_sol hpH_sol
  dsimp only [Function.comp_apply] at hdual
  rw [hpT, hy0, map_zero, inner_zero_left, inner_zero_right, sub_self] at hdual
  have hdual_eq :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪p t i - ⟪p t i, x t i⟫_ℝ • x t i, du i t⟫_ℝ := by
    have hii1 : IntervalIntegrable (fun t ↦ inner ℝ (toHilbert (p t)) (vH t)) volume 0 T := by
      obtain ⟨Rp, hRp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (toHilbert.continuous.comp_continuousOn hp_cont)
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
      refine (hv_int.norm.const_mul Rp).mono' ?_ ?_
      · exact (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂
          ((toHilbert.continuous.comp_continuousOn hp_cont).aestronglyMeasurable measurableSet_Icc)
          hv_int.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hRp t ht) (norm_nonneg _))
    have hii2 : IntervalIntegrable (fun t ↦ inner ℝ (gH t) (toHilbert (y t))) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (((continuousOn_costGradX_hilbert hx_cont).inner
          (toHilbert.continuous.comp_continuousOn hy_cont)).integrableOn_Icc)
    rw [intervalIntegral.integral_sub hii1 hii2] at hdual
    have heq1 : (∫ t in (0 : ℝ)..T, inner ℝ (toHilbert (p t)) (vH t)) =
        ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪p t i - ⟪p t i, x t i⟫_ℝ • x t i, du i t⟫_ℝ := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [vH]
      rw [inner_toHilbert]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [firstOrderCtrlLin]
      rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, conj_trivial,
        real_inner_comm (du i t) (x t i)]
      ring
    have heq2 : (∫ t in (0 : ℝ)..T, inner ℝ (gH t) (toHilbert (y t))) =
        ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [gH]
      rw [inner_toHilbert]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [firstOrderCostGradX_apply]
    linarith [hdual, heq1, heq2]
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  set My : ℝ := max Ry 0
  have hMy_nn : 0 ≤ My := le_max_right Ry 0
  have hy_bdd : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖y t i‖ ≤ My := fun t ht i ↦
    (norm_le_pi_norm (y t) i).trans ((hRy t ht).trans (le_max_left Ry 0))
  have hmean_cont : Continuous (meanPos (N := N) (d := d)) := by
    rw [show (meanPos (N := N) (d := d)) = fun v ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, v j by
      ext v; rw [meanPos_def]]
    exact (continuous_const (y := (N : ℝ)⁻¹)).smul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j)
  have hcost_ii : ∀ (z : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
      (w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      ContinuousOn z (Icc 0 T) → IsAdmissibleControl T w →
      IntervalIntegrable
        (fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (‖z t i - meanPos (z t)‖ ^ 2 + lam * ‖w i t‖ ^ 2))
        volume 0 T := by
    intro z w hz hw
    have hw' := (isAdmissibleControl_iff T w).mp hw
    have hz_ii : IntervalIntegrable
        (fun t ↦ ∑ i : Fin N, ‖z t i - meanPos (z t)‖ ^ 2) volume 0 T := by
      have hc : Continuous (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin N, ‖v i - meanPos v‖ ^ 2) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          (((continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) i).sub
            hmean_cont).norm).pow 2
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (hc.comp_continuousOn hz).integrableOn_Icc
    have hw_ii : IntervalIntegrable (fun t ↦ ∑ i : Fin N, lam * ‖w i t‖ ^ 2) volume 0 T :=
      intervalIntegrable_finset_sum_real fun i ↦
        (intervalIntegrable_norm_sq_of_memLp_two hT.le (hw' i)).const_mul lam
    simp_rw [Finset.sum_add_distrib]
    exact (hz_ii.add hw_ii).const_mul (N : ℝ)⁻¹
  have hproj_mem : ∀ i : Fin N,
      MemLp (fun t ↦ p t i - ⟪p t i, x t i⟫_ℝ • x t i) 2 (volume.restrict (Icc 0 T)) := fun i ↦
    memLp_two_of_continuousOn
      (((continuous_apply i).comp_continuousOn hp_cont).sub
        ((ContinuousOn.inner (𝕜 := ℝ) ((continuous_apply i).comp_continuousOn hp_cont)
          ((continuous_apply i).comp_continuousOn hx_cont)).smul
          ((continuous_apply i).comp_continuousOn hx_cont)))
  have hy_mem : ∀ i : Fin N, MemLp (fun t ↦ y t i) 2 (volume.restrict (Icc 0 T)) := fun i ↦
    memLp_two_of_continuousOn ((continuous_apply i).comp_continuousOn hy_cont)
  have hx_mean_mem : ∀ i : Fin N,
      MemLp (fun t ↦ x t i - meanPos (x t)) 2 (volume.restrict (Icc 0 T)) := fun i ↦
    memLp_two_of_continuousOn
      (((continuous_apply i).comp_continuousOn hx_cont).sub (hmean_cont.comp_continuousOn hx_cont))
  have hgrad_split :
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪firstOrderGrad lam u x p i t, du i t⟫_ℝ) =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 : ℝ) / N) • (x t i - meanPos (x t)), y t i⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪((2 * lam) / N) • u i t, du i t⟫_ℝ := by
    rw [hdual_eq]
    have h1 : IntervalIntegrable
        (fun t ↦ ∑ i : Fin N, ⟪p t i - ⟪p t i, x t i⟫_ℝ • x t i, du i t⟫_ℝ) volume 0 T :=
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
        rw [firstOrderGrad_def, inner_add_left, add_comm]
  let C_cost : ℝ := T * (8 * C₂ + (2 * My + 2 * C₂) ^ 2) +
    |lam| * (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖du i t‖ ^ 2
  have hC_cost_nn : 0 ≤ C_cost :=
    add_nonneg (mul_nonneg hT.le (by positivity))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
        (Finset.sum_nonneg fun i _ ↦
          intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _))
  refine hasDerivAt_zero_of_ball_sub_le_sq hC_cost_nn fun ε hε1 ↦ ?_
  have hu_ε := isAdmissibleControl_pert hu hdu ε
  have hxe_sp := sphere_of_isFirstOrderSol hT hinit hu_ε (hx_eps ε)
  obtain ⟨hxe_ac, _, _⟩ :=
    (isFirstOrderSol_iff κ T x₀ (fun i t ↦ u i t + ε • du i t) (x_eps ε)).mp (hx_eps ε)
  have hxe_cont : ContinuousOn (x_eps ε) (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hxe_ac; rwa [uIcc_of_le hT.le] at h
  have h_f0 : firstOrderCost T lam (x_eps 0) (fun i t ↦ u i t + (0 : ℝ) • du i t) =
      firstOrderCost T lam x u := by
    obtain ⟨_, _, _, huniq0⟩ := firstOrder_existsUnique_global (κ := κ) hT hinit hu
    have h0 : (fun i t ↦ u i t + (0 : ℝ) • du i t) = u := by ext i t; simp
    rw [h0, firstOrderCost_def, firstOrderCost_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht
    rw [huniq0 (x_eps 0) (h0 ▸ hx_eps 0) ht, huniq0 x hx ht]
  rw [h_f0, firstOrderCost_def, firstOrderCost_def, hgrad_split,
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
    have he_t := he_quad ε (x_eps ε) (hx_eps ε) t ht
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
