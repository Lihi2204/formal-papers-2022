/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14151.LagrangianFlow

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# A Priori `W^{1,∞} × L^∞` Estimates and Step 2 Lagrangian Perturbation Bound

This module proves the uniform a priori `W^{1,∞} × L^∞` bootstrap (`\eqref{u,rho-es}` and
`\eqref{u-es}`) and Step 2 (`Δ_j E ∘ ψ - Δ_j E₀`) of Section 3.2 in `arXiv:2204.14151`:

1. **Continuity of the nonlocal operators `F`, `E`, `G`**: `continuous_dpNonlinF`,
   `continuous_dpNonlinE`, and `continuous_dpNonlinG`.
2. **A priori `W^{1,∞} × L^∞` bootstrap (`\eqref{u,rho-es}` and `\eqref{u-es}`)**:
   `apriori_w1Infty_add_linfty_le` and `apriori_u_linfty_le_of_u0_zero`, establishing that small
   initial data `(u₀, ρ₀)` yield uniform `W^{1,∞} × L^∞` control on `[0, 1]` and quadratic `L^∞`
   control of `u` when `u₀ = 0`, together with small-data `[0, 1]` existence and uniqueness
   `existsUnique_twoComponentDPHamiltonianSolutionOn_of_small_w1Infty` and
   `existsUnique_twoComponentDPSolutionOn_of_small_w1Infty`.
3. **Step 2 (`Δ_j E ∘ ψ - Δ_j E₀`)**: `exists_step2_dpNonlinE_diff_le`, proving the cubic
   Lagrangian perturbation bound `2^j ‖(Δ_{j+1} E(ρ(τ)))(ψ(τ, x)) - (Δ_{j+1} E(ρ₀))(x)‖ ≤
   C (‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞})³` along any solution `(u, ρ)` of `\eqref{dp}` with small
   initial data.

## Main declarations

* `Papers.arxiv_2204_14151.continuous_dpNonlinF`,
  `Papers.arxiv_2204_14151.continuous_dpNonlinE`,
  `Papers.arxiv_2204_14151.continuous_dpNonlinG`
* `Papers.arxiv_2204_14151.apriori_w1Infty_add_linfty_le`,
  `Papers.arxiv_2204_14151.apriori_u_linfty_le_of_u0_zero`,
  `Papers.arxiv_2204_14151.existsUnique_twoComponentDPHamiltonianSolutionOn_of_small_w1Infty`,
  `Papers.arxiv_2204_14151.existsUnique_twoComponentDPSolutionOn_of_small_w1Infty`
* `Papers.arxiv_2204_14151.exists_step2_dpNonlinE_diff_le`

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 3.2 `\eqref{u,rho-es}`,
  `\eqref{u-es}`, and Step 2).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff ENNReal NNReal Real SchwartzMap

/-! ### 1. Continuity Helpers and A Priori Estimates `\eqref{u,rho-es}`, `\eqref{u-es}` -/

/-- Continuity of `dpNonlinF : H³(ℝ) → H³(ℝ)`. -/
theorem continuous_dpNonlinF : Continuous dpNonlinF :=
  PDE.TwoComponentDP.continuous_dpNonlinF.congr fun u ↦ by
    rw [PDE.TwoComponentDP.dpNonlinF_def, dpNonlinF_def]

/-- Continuity of `dpNonlinE : H²(ℝ) → H³(ℝ)`. -/
theorem continuous_dpNonlinE : Continuous dpNonlinE :=
  PDE.TwoComponentDP.continuous_dpNonlinE.congr fun ρ ↦ by
    rw [PDE.TwoComponentDP.dpNonlinE_def, dpNonlinE_def]

/-- Joint continuity of `dpNonlinG : H³(ℝ) × H²(ℝ) → H²(ℝ)`. -/
theorem continuous_dpNonlinG :
    Continuous fun p : RealHk 3 × RealHk 2 ↦ dpNonlinG p.1 p.2 := by
  have h1 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      wkpMulH2 (TauCeti.Wkp.lowerOrderL 2 p.1)
        (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 p.2)) :=
    continuous_wkpMulH2.comp
      (((TauCeti.Wkp.lowerOrderL 2).continuous.comp continuous_fst).prodMk
        ((TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2).continuous.comp
          (continuous_wkpSqH2.comp continuous_snd)))
  have h2 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2
        (wkpMulH2 (TauCeti.Wkp.lowerOrderL 2 p.1) (wkpSqH2 p.2)) :=
    (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2).continuous.comp
      (continuous_wkpMulH2.comp
        (((TauCeti.Wkp.lowerOrderL 2).continuous.comp continuous_fst).prodMk
          (continuous_wkpSqH2.comp continuous_snd)))
  have h3 : Continuous fun p : RealHk 3 × RealHk 2 ↦
      TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 (TauCeti.wkpDeriv1D 2 p.1))
          (TauCeti.Wkp.lowerOrderL 1 (wkpSqH2 p.2))) :=
    (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1).continuous.comp
      (continuous_wkpMulH1.comp
        ((((TauCeti.Wkp.lowerOrderL 1).continuous.comp
          (TauCeti.wkpDeriv1D 2).continuous).comp continuous_fst).prodMk
          (((TauCeti.Wkp.lowerOrderL 1).continuous.comp continuous_wkpSqH2).comp continuous_snd)))
  have hc : Continuous fun p : RealHk 3 × RealHk 2 ↦
      -(1 / 2 : ℝ) • wkpMulH2 (TauCeti.Wkp.lowerOrderL 2 p.1)
          (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 p.2)) +
        (1 / 2 : ℝ) • TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2
          (wkpMulH2 (TauCeti.Wkp.lowerOrderL 2 p.1) (wkpSqH2 p.2)) +
        (3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
          (wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 (TauCeti.wkpDeriv1D 2 p.1))
            (TauCeti.Wkp.lowerOrderL 1 (wkpSqH2 p.2))) :=
    (((continuous_const (y := -(1 / 2 : ℝ))).smul h1).add
      ((continuous_const (y := (1 / 2 : ℝ))).smul h2)).add
      ((continuous_const (y := (3 / 2 : ℝ))).smul h3)
  exact hc.congr fun p ↦ by
    rw [dpNonlinG_def, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply]

/-- **A priori `W^{1,∞} × L^∞` bootstrap**: for any solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` of the
nonlocal hyperbolic two-component Degasperis–Procesi system with small initial data
`‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`, the norm remains bounded by twice its initial value on
`[0, 1]`: `‖u(t)‖_{W^{1,∞}} + ‖ρ(t)‖_{L^∞} ≤ 2 (‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞})`. -/
theorem apriori_w1Infty_add_linfty_le {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ)
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    w1InftyNormH3 (u t) + lInftyNormHk (by omega) (ρ t) ≤
      2 * (w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀) :=
  PDE.TwoComponentDP.apriori_w1Infty_add_linfty_le_Icc zero_le_one le_rfl hsol hsmall t ht

/-- **Quadratic velocity `L^∞` estimate**: when `u₀ = 0` and `‖ρ₀‖_{L^∞} ≤ 1 / 48`, any nonlocal
hyperbolic solution `(u, ρ)` on `[0, 1]` satisfies `‖u(t)‖_{L^∞} ≤ 8 ‖ρ₀‖_{L^∞}²` on `[0, 1]`. -/
theorem apriori_u_linfty_le_of_u0_zero {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsTwoComponentDPHamiltonianSolutionOn 0 ρ₀ u ρ)
    (hsmall : lInftyNormHk (by omega) ρ₀ ≤ 1 / 48)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lInftyNormHk (by omega) (u t) ≤ 8 * (lInftyNormHk (by omega) ρ₀) ^ 2 :=
  PDE.TwoComponentDP.apriori_u_linfty_le_of_u0_zero_Icc zero_le_one le_rfl hsol hsmall t ht

/-- **Small-data global existence and uniqueness on `[0, 1]` (nonlocal hyperbolic form)**:
for any `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with `‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`, there exists a
unique solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` of `\eqref{dp}` issuing from `(u₀, ρ₀)`. -/
theorem existsUnique_twoComponentDPHamiltonianSolutionOn_of_small_w1Infty
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ ∧
      (∀ u' : ℝ → RealHk 3, ∀ ρ' : ℝ → RealHk 2,
        IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u' ρ' →
        Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) :=
  PDE.TwoComponentDP.exists_hamiltonianSolutionOn_Icc_zero_one_of_small_w1Infty hsmall

/-- **Small-data global existence and uniqueness on `[0, 1]` (momentum form)**:
for any `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with `‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`, there exists a
unique solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` of `\eqref{dp0}` issuing from `(u₀, ρ₀)`. -/
theorem existsUnique_twoComponentDPSolutionOn_of_small_w1Infty
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsTwoComponentDPSolutionOn u₀ ρ₀ u ρ ∧
      (∀ u' : ℝ → RealHk 3, ∀ ρ' : ℝ → RealHk 2,
        IsTwoComponentDPSolutionOn u₀ ρ₀ u' ρ' →
        Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) :=
  PDE.TwoComponentDP.exists_solutionOn_Icc_zero_one_of_small_w1Infty hsmall

/-! ### 2. Step 2: Upper Bound for `Δ_j E ∘ ψ - Δ_j E₀` -/

/-- **Lagrangian perturbation bound for `Δ_j E ∘ ψ - Δ_j E₀`**: there exists a universal constant
`C > 0` such that along any nonlocal hyperbolic solution `(u, ρ) ∈ C([0, 1]; H³ × H²)` with
`‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`, for every `j : ℕ`, `τ ∈ [0, 1]`, and `x : ℝ`,
`2^j ‖(Δ_{j+1} E(ρ(τ)))(ψ(τ, x)) - (Δ_{j+1} E(ρ₀))(x)‖ ≤ C (‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞})³`. -/
theorem exists_step2_dpNonlinE_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {u₀ : RealHk 3} {ρ₀ : RealHk 2}
      {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2},
      IsTwoComponentDPHamiltonianSolutionOn u₀ ρ₀ u ρ →
      w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48 →
      ∀ (j : ℕ) {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x : ℝ,
        (2 : ℝ) ^ j *
          ‖lpBlockEval (j + 1)
              (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
              (lagrangianFlow u τ x) -
            lpBlockEval (j + 1)
              (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₀))) x‖ ≤
          C * (w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀) ^ 3 := by
  obtain ⟨C_cmE, hCcmE, hcmE⟩ := exists_realHk_commutator_dpNonlinE_le
  obtain ⟨C_G, hCG, hG⟩ := exists_block_dpNonlinG_le
  refine ⟨8 * (C_cmE + C_G), by positivity, fun {u₀ ρ₀ u ρ} hsol hsmall j {τ} hτ x ↦ ?_⟩
  let v : ℝ → RealHk 2 := fun s ↦ TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s))
  let P : ℝ → RealHk 1 := fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u s) (ρ s))
  have hv_c : ContinuousOn v (Icc 0 1) := by
    have hfn : v = fun s ↦ TauCeti.Wkp.lowerOrderL 2 (dpNonlinE (ρ s)) := by
      funext s; dsimp only [v]; rw [TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact (TauCeti.Wkp.lowerOrderL 2).continuous.comp_continuousOn
      (continuous_dpNonlinE.comp_continuousOn hsol.2.1)
  have hP_c : ContinuousOn P (Icc 0 1) := by
    have hfn : P = fun s ↦ TauCeti.Wkp.lowerOrderL 1 (dpNonlinG (u s) (ρ s)) := by
      funext s; dsimp only [P]; rw [TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact (TauCeti.Wkp.lowerOrderL 1).continuous.comp_continuousOn
      (continuous_dpNonlinG.comp_continuousOn (hsol.1.prodMk hsol.2.1))
  have hduhamel := lpBlockEval_comp_lagrangianFlow_eq_integral (j + 1) hsol.1 hv_c hP_c
    (fun s hs ↦ hasDerivWithinAt_dpNonlinE hsol hs) x hτ
  dsimp only [v, P] at hduhamel
  rw [hsol.2.2.2.1] at hduhamel
  have hdiff_eq :
      lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))))
          (lagrangianFlow u τ x) -
        lpBlockEval (j + 1)
          (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₀))) x =
      (∫ s in (0 : ℝ)..τ,
        lpCommutatorEval (j + 1) (u s) (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s)))
          (lagrangianFlow u s x)) +
      (∫ s in (0 : ℝ)..τ,
        lpBlockEval (j + 1) (TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u s) (ρ s)))
          (lagrangianFlow u s x)) := by
    rw [hduhamel]; ring
  set M₀ : ℝ := w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀
  have hM₀_nn : 0 ≤ M₀ := add_nonneg (w1InftyNormH3_nonneg u₀) (lInftyNormHk_nonneg _ ρ₀)
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
  have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ']; linarith
  have hR_bd : ∀ s ∈ uIoc (0 : ℝ) τ,
      ‖lpCommutatorEval (j + 1) (u s) (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s)))
          (lagrangianFlow u s x)‖ ≤
        ((2 : ℝ) ^ j)⁻¹ * (C_cmE * (2 * M₀) ^ 3) := by
    intro s hs
    rw [uIoc_of_le hτ.1] at hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hτ.2⟩
    obtain ⟨w, hw_d, hw_bd⟩ := hcmE (u s) (ρ s)
    have hpt : ‖lpCommutatorEval (j + 1) (u s) (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s)))
        (lagrangianFlow u s x)‖ ≤ ‖w (j + 1)‖ := by
      refine norm_lpCommutatorEval_le (j + 1) (u s) (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s)))
        ?_ (lagrangianFlow u s x)
      have hd_eq : TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s))) =
          TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ s))) :=
        (TauCeti.lowerOrder_wkpDeriv1D 1 (dpNonlinE (ρ s))).symm
      have hlinf_eq : realHkToLinfty le_rfl
          (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s)))) =
          realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ s))) := by
        rw [hd_eq, realHkToLinfty_lowerOrder]
      have hblk_eq : (realHkToBesovInf 1
          (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s))))).block (j + 1) =
          (realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ s)))).block (j + 1) :=
        TauCeti.BesovSpace.block_eq_of_toDistr_eq (by
          rw [toDistr_realHkToBesovInf, toDistr_realHk2ToBesov0, hd_eq,
            realHkToTempDist_lowerOrder]) (j + 1)
      rw [hlinf_eq, hblk_eq]
      exact hw_d (j + 1)
    have hMs : w1InftyNormH3 (u s) + lInftyNormHk (by omega) (ρ s) ≤ 2 * M₀ :=
      apriori_w1Infty_add_linfty_le hsol hsmall hs1
    have hw_s : (2 : ℝ) ^ j * ‖w (j + 1)‖ ≤ C_cmE * (2 * M₀) ^ 3 := by
      calc (2 : ℝ) ^ j * ‖w (j + 1)‖
          ≤ (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) * ‖w (j + 1)‖ :=
            mul_le_mul_of_nonneg_right h2j_le (norm_nonneg _)
        _ ≤ C_cmE * (w1InftyNormH3 (u s) + lInftyNormHk (by omega) (ρ s)) ^ 3 := hw_bd (j + 1)
        _ ≤ C_cmE * (2 * M₀) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (add_nonneg (w1InftyNormH3_nonneg _) (lInftyNormHk_nonneg _ _))
                hMs 3) hCcmE.le
    rw [inv_mul_eq_div, le_div_iff₀' h2j_pos]
    exact (mul_le_mul_of_nonneg_left hpt h2j_pos.le).trans hw_s
  have hG_bd : ∀ s ∈ uIoc (0 : ℝ) τ,
      ‖lpBlockEval (j + 1) (TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u s) (ρ s)))
          (lagrangianFlow u s x)‖ ≤
        ((2 : ℝ) ^ j)⁻¹ * (C_G * (2 * M₀) ^ 3) := by
    intro s hs
    rw [uIoc_of_le hτ.1] at hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hτ.2⟩
    have hpt : ‖lpBlockEval (j + 1) (TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u s) (ρ s)))
        (lagrangianFlow u s x)‖ ≤ ‖(realHk2ToBesov0 (dpNonlinG (u s) (ρ s))).block (j + 1)‖ :=
      norm_le_norm_lp_of_continuous_ae_eq (continuous_lpBlockEval (j + 1) _)
        (lpBlockEval_ae_eq_block _ (by
          rw [TauCeti.BesovSpace.coe_block, toDistr_realHk2ToBesov0,
            realHkToTempDist_lowerOrder])) _
    have hMs : w1InftyNormH3 (u s) + lInftyNormHk (by omega) (ρ s) ≤ 2 * M₀ :=
      apriori_w1Infty_add_linfty_le hsol hsmall hs1
    have hGb : (2 : ℝ) ^ j * ‖(realHk2ToBesov0 (dpNonlinG (u s) (ρ s))).block (j + 1)‖ ≤
        C_G * (2 * M₀) ^ 3 := by
      calc (2 : ℝ) ^ j * ‖(realHk2ToBesov0 (dpNonlinG (u s) (ρ s))).block (j + 1)‖
          ≤ (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) *
              ‖(realHk2ToBesov0 (dpNonlinG (u s) (ρ s))).block (j + 1)‖ :=
            mul_le_mul_of_nonneg_right h2j_le (norm_nonneg _)
        _ ≤ C_G * (w1InftyNormH3 (u s) + lInftyNormHk (by omega) (ρ s)) ^ 3 := hG (u s) (ρ s) _
        _ ≤ C_G * (2 * M₀) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (add_nonneg (w1InftyNormH3_nonneg _) (lInftyNormHk_nonneg _ _))
                hMs 3) hCG
    rw [inv_mul_eq_div, le_div_iff₀' h2j_pos]
    exact (mul_le_mul_of_nonneg_left hpt h2j_pos.le).trans hGb
  have hint1 : ‖∫ s in (0 : ℝ)..τ,
      lpCommutatorEval (j + 1) (u s) (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ s)))
        (lagrangianFlow u s x)‖ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_cmE * (2 * M₀) ^ 3) := by
    calc _ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_cmE * (2 * M₀) ^ 3) * |τ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hR_bd
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_cmE * (2 * M₀) ^ 3) * 1 := by
          rw [sub_zero, abs_of_nonneg hτ.1]
          exact mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ = ((2 : ℝ) ^ j)⁻¹ * (C_cmE * (2 * M₀) ^ 3) := mul_one _
  have hint2 : ‖∫ s in (0 : ℝ)..τ,
      lpBlockEval (j + 1) (TauCeti.Wkp.lowerOrder 1 (dpNonlinG (u s) (ρ s)))
        (lagrangianFlow u s x)‖ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_G * (2 * M₀) ^ 3) := by
    calc _ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_G * (2 * M₀) ^ 3) * |τ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hG_bd
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * (C_G * (2 * M₀) ^ 3) * 1 := by
          rw [sub_zero, abs_of_nonneg hτ.1]
          exact mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ = ((2 : ℝ) ^ j)⁻¹ * (C_G * (2 * M₀) ^ 3) := mul_one _
  rw [hdiff_eq]
  calc (2 : ℝ) ^ j * ‖(∫ s in (0 : ℝ)..τ, _) + (∫ s in (0 : ℝ)..τ, _)‖
      ≤ (2 : ℝ) ^ j * (‖∫ s in (0 : ℝ)..τ, _‖ + ‖∫ s in (0 : ℝ)..τ, _‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) h2j_pos.le
    _ ≤ (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * (C_cmE * (2 * M₀) ^ 3) +
          ((2 : ℝ) ^ j)⁻¹ * (C_G * (2 * M₀) ^ 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add hint1 hint2) h2j_pos.le
    _ = 8 * (C_cmE + C_G) * M₀ ^ 3 := by field_simp [h2j_pos.ne']; ring

end Papers.arxiv_2204_14151
