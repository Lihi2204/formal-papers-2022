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

public import Papers.arxiv_2204_14151.Commutator

import Mathlib.Analysis.Normed.Lp.lpHolder
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlocal Degasperis–Procesi Nonlinearities and Frequency-Localized Estimates

This module defines the nonlocal Helmholtz nonlinearities `F`, `E`, `G` appearing in the
two-component Degasperis–Procesi system `\eqref{dp}` and its auxiliary transport equation
`\eqref{E}` in `arXiv:2204.14151`, and proves the frequency-localized Besov and commutator
bounds needed for Steps 1 and 2 of Theorem 1.1:

1. **Nonlinearities `F`, `E`, `G`**: `dpNonlinF`, `dpNonlinE`, `dpNonlinG`, together with the
   exact derivative identity `∂_x E(ρ) = (1/2) (ρ² - (1 - ∂_x²)⁻¹ ρ²)`.
2. **Dyadic-block and Besov upper bounds**: `exists_block_dpNonlinF_le` (`\eqref{g3}`),
   `exists_besov1_inf_dpNonlinE_le`, `lInftyNormHk_deriv_dpNonlinE_le`, and
   `exists_block_dpNonlinG_le` (Step 2).
3. **Asymptotic lower bound `\eqref{g1}`**: `exists_window_dpNonlinE_rhoZero_ge`, proving
   `∑_{j ∈ ℕ(n)} 2^j ‖Δ_j E(ρ₀)‖_{L^∞} ≥ c (log n)²` for large `n`.
4. **`H³(ℝ)` specializations of Lemma 2.2**: `exists_realHk_commutator_l1_le` (`\eqref{g2}`)
   and `exists_realHk_commutator_dpNonlinE_le` (Step 2).

## Main declarations

* `Papers.arxiv_2204_14151.dpNonlinF`, `Papers.arxiv_2204_14151.dpNonlinE`,
  `Papers.arxiv_2204_14151.dpNonlinG`
* `Papers.arxiv_2204_14151.wkpDeriv1D_dpNonlinE`,
  `Papers.arxiv_2204_14151.lInftyNormHk_deriv_dpNonlinE_le`
* `Papers.arxiv_2204_14151.exists_block_dpNonlinF_le`,
  `Papers.arxiv_2204_14151.exists_besov1_inf_dpNonlinE_le`,
  `Papers.arxiv_2204_14151.exists_block_dpNonlinG_le`
* `Papers.arxiv_2204_14151.exists_window_dpNonlinE_rhoZero_ge`
* `Papers.arxiv_2204_14151.exists_realHk_commutator_l1_le`,
  `Papers.arxiv_2204_14151.exists_realHk_commutator_dpNonlinE_le`

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 3.2 `\eqref{g1}`,
  `\eqref{g2}`, `\eqref{g3}`, `\eqref{E}`, and Step 2 bounds).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff ENNReal LineDeriv NNReal Pointwise Real RealInnerProductSpace SchwartzMap

private lemma lp_eq_of_toDistr_eq' {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure ℝ)} (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

/-! ### 1. Nonlocal Nonlinearities `F`, `E`, `G` and Dyadic Bounds -/

/-- Nonlocal velocity self-interaction `F(u) = -(3 / 2) ∂_x (1 - ∂_x²)⁻¹ (u²) ∈ H³(ℝ)`. -/
abbrev dpNonlinF : RealHk 3 → RealHk 3 := PDE.TwoComponentDP.dpNonlinF

/-- Nonlocal density coupling `E(ρ) = -(1 / 2) ∂_x (1 - ∂_x²)⁻¹ (ρ²) ∈ H³(ℝ)`. -/
abbrev dpNonlinE : RealHk 2 → RealHk 3 := PDE.TwoComponentDP.dpNonlinE

/-- Source term `G(u, ρ) = -(1 / 2) u (1 - ∂_x²)⁻¹ (ρ²) + (1 / 2) (1 - ∂_x²)⁻¹ (u ρ²) +
(3 / 2) ∂_x (1 - ∂_x²)⁻¹ (u_x ρ²) ∈ H²(ℝ)` in the auxiliary transport equation for `E`. -/
def dpNonlinG (u : RealHk 3) (ρ : RealHk 2) : RealHk 2 :=
  -(1 / 2 : ℝ) • wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u)
      (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)) +
    (1 / 2 : ℝ) • TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2
      (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (wkpSqH2 ρ)) +
    (3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
      (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
        (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ)))

theorem dpNonlinF_def (u : RealHk 3) :
    dpNonlinF u = -(3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)) :=
  PDE.TwoComponentDP.dpNonlinF_def u

theorem dpNonlinE_def (ρ : RealHk 2) :
    dpNonlinE ρ = -(1 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
      (wkpSqH2 ρ) :=
  PDE.TwoComponentDP.dpNonlinE_def ρ

theorem dpNonlinG_def (u : RealHk 3) (ρ : RealHk 2) :
    dpNonlinG u ρ =
      -(1 / 2 : ℝ) • wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u)
          (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)) +
        (1 / 2 : ℝ) • TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2
          (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (wkpSqH2 ρ)) +
        (3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
          (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
            (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ))) := (rfl)

theorem dpNonlinF_zero : dpNonlinF 0 = 0 := PDE.TwoComponentDP.dpNonlinF_zero

theorem dpNonlinE_zero : dpNonlinE 0 = 0 := PDE.TwoComponentDP.dpNonlinE_zero

theorem dpNonlinG_zero : dpNonlinG 0 0 = 0 := by
  simp [dpNonlinG_def, ← TauCeti.Wkp.lowerOrderL_apply]

/-- Exact derivative identity `∂_x E(ρ) = (1 / 2) (ρ² - (1 - ∂_x²)⁻¹ (ρ²))` in `H²(ℝ)`. -/
theorem wkpDeriv1D_dpNonlinE (ρ : RealHk 2) :
    TauCeti.wkpDeriv1D 2 (dpNonlinE ρ) =
      (1 / 2 : ℝ) • (wkpSqH2 ρ - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)) := by
  rw [dpNonlinE_def, map_smul, neg_smul, ← smul_neg,
    neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 (wkpSqH2 ρ)]

/-- Uniform `L^∞` bound `‖∂_x E(ρ)‖_{L^∞} ≤ ‖ρ‖_{L^∞}²`. -/
theorem lInftyNormHk_deriv_dpNonlinE_le (ρ : RealHk 2) :
    lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ)) ≤
      (lInftyNormHk (by omega) ρ) ^ 2 := by
  rw [wkpDeriv1D_dpNonlinE, lInftyNormHk_smul, abs_of_pos (by norm_num)]
  have h1 := lInftyNormHk_sub_le (by omega) (wkpSqH2 ρ)
    (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ))
  have h2 := lInftyNormHk_helmholtzResolvent1DMap_le (by omega) (wkpSqH2 ρ)
  have h3 := lInftyNormHk_wkpSqH2 ρ
  linarith

private lemma exists_block_realHk_of_deriv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (hk : 1 ≤ k) (v : RealHk (k + 1)) (m : ℕ),
      (2 : ℝ) ^ (m : ℝ) * ‖(realHkToBesovInf (k + 1) v).block m‖ ≤
        C * (lInftyNormHk (by omega) v + lInftyNormHk hk (TauCeti.wkpDeriv1D k v)) := by
  have hrIn : 0 < paperChi.rIn := paperChi.rIn_pos
  set B : ℝ := 2 * paperChi.rOut / paperChi.rIn
  have hB : 1 ≤ B := by dsimp only [B]; rw [paperChi_rIn, paperChi_rOut]; norm_num
  obtain ⟨Crev, hCrev, hrev⟩ := exists_lp_eq_and_norm_le_of_lineDerivOp_annulus hB
  obtain ⟨K_lp, hK_lp, hlp⟩ := exists_norm_block_lpToBesov0CLM_le
  set C : ℝ := max K_lp (2 * Crev / paperChi.rIn * K_lp)
  refine ⟨C, le_max_of_le_left hK_lp, fun {k} hk v m ↦ ?_⟩
  rcases m with _ | m
  · simp only [Nat.cast_zero, Real.rpow_zero, one_mul]
    let g : Lp ℂ (∞ : ℝ≥0∞) volume :=
      (lpToBesov0CLM (∞ : ℝ≥0∞) (realHkToLinfty (by omega) v)).block 0
    have hgd : (g : 𝓢'(ℝ, ℂ)) =
        littlewoodPaleyBlock ℂ paperChi 0 (realHkToLinfty (by omega) v : 𝓢'(ℝ, ℂ)) :=
      coe_block_lpToBesov0CLM _ 0
    have hgn : ‖g‖ ≤ K_lp * ‖realHkToLinfty (by omega) v‖ := hlp 0 _
    have hblk : (realHkToBesovInf (k + 1) v).block 0 = g := lp_eq_of_toDistr_eq' <| by
      rw [TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf,
        ← toTempDist_realHkToLinfty (by omega), hgd]
    rw [hblk]
    calc ‖g‖ ≤ K_lp * ‖realHkToLinfty (by omega) v‖ := hgn
      _ ≤ K_lp * lInftyNormHk (by omega) v :=
          mul_le_mul_of_nonneg_left (norm_realHkToLinfty_le (by omega) v) hK_lp
      _ ≤ C * (lInftyNormHk (by omega) v + lInftyNormHk hk (TauCeti.wkpDeriv1D k v)) := by
          refine mul_le_mul (le_max_left _ _) ?_ (lInftyNormHk_nonneg _ _)
            (le_max_of_le_left hK_lp)
          linarith [lInftyNormHk_nonneg hk (TauCeti.wkpDeriv1D k v)]
  · let g : Lp ℂ (∞ : ℝ≥0∞) volume :=
      (lpToBesov0CLM (∞ : ℝ≥0∞) (realHkToLinfty hk (TauCeti.wkpDeriv1D k v))).block (m + 1)
    have hgd : (g : 𝓢'(ℝ, ℂ)) =
        littlewoodPaleyBlock ℂ paperChi (m + 1)
          (realHkToLinfty hk (TauCeti.wkpDeriv1D k v) : 𝓢'(ℝ, ℂ)) :=
      coe_block_lpToBesov0CLM _ (m + 1)
    have hgn : ‖g‖ ≤ K_lp * ‖realHkToLinfty hk (TauCeti.wkpDeriv1D k v)‖ := hlp (m + 1) _
    set R : ℝ := (2 : ℝ) ^ m * paperChi.rIn
    have hBR : B * R = (2 : ℝ) ^ (m + 1) * paperChi.rOut := by
      simp only [B, R, pow_succ]; field_simp [hrIn.ne']
    have hvan : IsVanishingOn
        (𝓕 (littlewoodPaleyBlock ℂ paperChi (m + 1) (realHkToTempDist (k + 1) v)) : 𝓢'(ℝ, ℂ))
        (ball (0 : ℝ) R ∪ (closedBall (0 : ℝ) (B * R))ᶜ) := by
      rw [hBR]; exact isVanishingOn_fourier_lpBlock_succ_union paperChi m _
    have hder : ∂_{(1 : ℝ)}
        (littlewoodPaleyBlock ℂ paperChi (m + 1) (realHkToTempDist (k + 1) v)) =
        (g : 𝓢'(ℝ, ℂ)) := by
      rw [← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp, lineDerivOp_realHkToTempDist,
        ← toTempDist_realHkToLinfty hk, hgd]
    obtain ⟨f, hfd, hfn⟩ := hrev (mul_pos (pow_pos two_pos m) hrIn) _ g hvan hder
    have hblk : (realHkToBesovInf (k + 1) v).block (m + 1) = f := lp_eq_of_toDistr_eq' <| by
      rw [TauCeti.BesovSpace.coe_block, toDistr_realHkToBesovInf, hfd]
    rw [hblk]
    have h2m : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by
      rw [Real.rpow_natCast, pow_succ']
    have h2m0 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    calc (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) * ‖f‖
        ≤ (2 * (2 : ℝ) ^ m) * (Crev / R * (K_lp * lInftyNormHk hk (TauCeti.wkpDeriv1D k v))) := by
          rw [h2m]
          refine mul_le_mul_of_nonneg_left (hfn.trans (mul_le_mul_of_nonneg_left
            (hgn.trans (mul_le_mul_of_nonneg_left (norm_realHkToLinfty_le hk _) hK_lp))
            (by positivity))) (by positivity)
      _ = (2 * Crev / paperChi.rIn * K_lp) * lInftyNormHk hk (TauCeti.wkpDeriv1D k v) := by
          dsimp only [R]; field_simp [hrIn.ne', h2m0]
      _ ≤ C * (lInftyNormHk (by omega) v + lInftyNormHk hk (TauCeti.wkpDeriv1D k v)) := by
          refine mul_le_mul (le_max_right _ _) ?_ (lInftyNormHk_nonneg _ _)
            (le_max_of_le_left hK_lp)
          linarith [lInftyNormHk_nonneg (by omega) v]

/-- Frequency-localized dyadic bound for `F(u) = -(3/2) ∂_x (1 - ∂_x²)⁻¹ (u²)`:
`2^m ‖Δ_m F(u)‖_{L^∞} ≤ C ‖u‖_{L^∞}²` uniformly in `u ∈ H³(ℝ)` and `m : ℕ`. -/
theorem exists_block_dpNonlinF_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : RealHk 3) (m : ℕ),
      (2 : ℝ) ^ (m : ℝ) * ‖(realHk3ToBesov1 (dpNonlinF u)).block m‖ ≤
        C * (lInftyNormHk (by omega) u) ^ 2 := by
  obtain ⟨C₀, hC₀, hblk⟩ := exists_block_realHk_of_deriv_le
  refine ⟨C₀ * (9 / 2 : ℝ), by positivity, fun u m ↦ ?_⟩
  have hEq : (realHk3ToBesov1 (dpNonlinF u)).block m =
      (realHkToBesovInf 3 (dpNonlinF u)).block m := lp_eq_of_toDistr_eq' <| by
    rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block, toDistr_realHk3ToBesov1,
      toDistr_realHkToBesovInf]
  rw [hEq]
  have h1 : lInftyNormHk (by omega) (dpNonlinF u) ≤
      (3 / 2 : ℝ) * (lInftyNormHk (by omega) u) ^ 2 := by
    rw [dpNonlinF_def, lInftyNormHk_smul, abs_neg, abs_of_pos (by norm_num)]
    calc (3 / 2 : ℝ) * lInftyNormHk (by omega)
            (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
              (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)))
        ≤ (3 / 2 : ℝ) * lInftyNormHk (by omega) (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)) :=
          mul_le_mul_of_nonneg_left
            (lInftyNormHk_helmholtzDerivResolvent1D_le (by omega) _) (by norm_num)
      _ = (3 / 2 : ℝ) * (lInftyNormHk (by omega) u) ^ 2 := by
          rw [lInftyNormHk_wkpSqH2, lInftyNormHk_lowerOrder]
  have h2 : lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinF u)) ≤
      3 * (lInftyNormHk (by omega) u) ^ 2 := by
    rw [dpNonlinF_def, map_smul, neg_smul, ← smul_neg,
      neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)),
      lInftyNormHk_smul, abs_of_pos (by norm_num)]
    have ha := lInftyNormHk_sub_le (by omega) (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))
      (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)))
    have hb := lInftyNormHk_helmholtzResolvent1DMap_le (by omega)
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))
    rw [lInftyNormHk_wkpSqH2, lInftyNormHk_lowerOrder] at ha hb
    linarith
  calc (2 : ℝ) ^ (m : ℝ) * ‖(realHkToBesovInf 3 (dpNonlinF u)).block m‖
      ≤ C₀ * (lInftyNormHk (by omega) (dpNonlinF u) +
          lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinF u))) := hblk (by omega) _ m
    _ ≤ C₀ * ((3 / 2 : ℝ) * (lInftyNormHk (by omega) u) ^ 2 +
          3 * (lInftyNormHk (by omega) u) ^ 2) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀
    _ = C₀ * (9 / 2 : ℝ) * (lInftyNormHk (by omega) u) ^ 2 := by ring

/-- Uniform `B^1_{∞,∞}` bound for `E(ρ) = -(1/2) ∂_x (1 - ∂_x²)⁻¹ (ρ²)` (Step 2):
`‖E(ρ)‖_{B^1_{∞,∞}} ≤ C ‖ρ‖_{L^∞}²`. -/
theorem exists_besov1_inf_dpNonlinE_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : RealHk 2),
      ∃ E_B : TauCeti.BesovSpace ℂ paperChi 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞),
        E_B.toDistr = realHkToTempDist 3 (dpNonlinE ρ) ∧
        ‖E_B‖ ≤ C * (lInftyNormHk (by omega) ρ) ^ 2 := by
  obtain ⟨C₀, hC₀, hblk⟩ := exists_block_realHk_of_deriv_le
  refine ⟨C₀ * (3 / 2 : ℝ), by positivity, fun ρ ↦ ?_⟩
  let E_B : TauCeti.BesovSpace ℂ paperChi 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    TauCeti.BesovSpace.inclusionOfLT ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
      (by norm_num : (1 : ℝ) < ((3 : ℕ) : ℝ) - 1 / 2) (realHkToBesovInf 3 (dpNonlinE ρ))
  have hE_d : E_B.toDistr = realHkToTempDist 3 (dpNonlinE ρ) := by
    dsimp only [E_B]; rw [TauCeti.BesovSpace.toDistr_inclusionOfLT, toDistr_realHkToBesovInf]
  have h1 : lInftyNormHk (by omega) (dpNonlinE ρ) ≤
      (1 / 2 : ℝ) * (lInftyNormHk (by omega) ρ) ^ 2 := by
    rw [dpNonlinE_def, lInftyNormHk_smul, abs_neg, abs_of_pos (by norm_num)]
    calc (1 / 2 : ℝ) * lInftyNormHk (by omega)
            (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ))
        ≤ (1 / 2 : ℝ) * lInftyNormHk (by omega) (wkpSqH2 ρ) :=
          mul_le_mul_of_nonneg_left
            (lInftyNormHk_helmholtzDerivResolvent1D_le (by omega) _) (by norm_num)
      _ = (1 / 2 : ℝ) * (lInftyNormHk (by omega) ρ) ^ 2 := by rw [lInftyNormHk_wkpSqH2]
  have h2 := lInftyNormHk_deriv_dpNonlinE_le ρ
  refine ⟨E_B, hE_d, ?_⟩
  rw [← TauCeti.BesovSpace.norm_weightedBlocks]
  refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
  rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, one_mul]
  have hbm : E_B.block m = (realHkToBesovInf 3 (dpNonlinE ρ)).block m := lp_eq_of_toDistr_eq' <| by
    rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block, hE_d, toDistr_realHkToBesovInf]
  rw [hbm]
  calc (2 : ℝ) ^ (m : ℝ) * ‖(realHkToBesovInf 3 (dpNonlinE ρ)).block m‖
      ≤ C₀ * (lInftyNormHk (by omega) (dpNonlinE ρ) +
          lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ))) := hblk (by omega) _ m
    _ ≤ C₀ * ((1 / 2 : ℝ) * (lInftyNormHk (by omega) ρ) ^ 2 +
          (lInftyNormHk (by omega) ρ) ^ 2) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀
    _ = C₀ * (3 / 2 : ℝ) * (lInftyNormHk (by omega) ρ) ^ 2 := by ring

/-- Frequency-localized dyadic bound for `G(u, ρ)` (Step 2):
`2^m ‖Δ_m G(u, ρ)‖_{L^∞} ≤ C (‖u‖_{W^{1,∞}} + ‖ρ‖_{L^∞})³`. -/
theorem exists_block_dpNonlinG_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : RealHk 3) (ρ : RealHk 2) (m : ℕ),
      (2 : ℝ) ^ (m : ℝ) * ‖(realHk2ToBesov0 (dpNonlinG u ρ)).block m‖ ≤
        C * (w1InftyNormH3 u + lInftyNormHk (by omega) ρ) ^ 3 := by
  obtain ⟨C₀, hC₀, hblk⟩ := exists_block_realHk_of_deriv_le
  refine ⟨C₀ * 7, by positivity, fun u ρ m ↦ ?_⟩
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (by omega) ρ
  have hM_nn : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  have hu_le : lInftyNormHk (by omega) u ≤ M :=
    (lInftyNormHk_le_w1InftyNormH3 u).trans (le_add_of_nonneg_right (lInftyNormHk_nonneg _ ρ))
  have hux_le : lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 u) ≤ M :=
    (lInftyNormHk_deriv_le_w1InftyNormH3 u).trans
      (le_add_of_nonneg_right (lInftyNormHk_nonneg _ ρ))
  have hρ_le : lInftyNormHk (by omega) ρ ≤ M := le_add_of_nonneg_left (w1InftyNormH3_nonneg u)
  have hρ2_le : lInftyNormHk (by omega) (wkpSqH2 ρ) ≤ M ^ 2 := by
    rw [lInftyNormHk_wkpSqH2]; exact pow_le_pow_left₀ (lInftyNormHk_nonneg _ ρ) hρ_le 2
  have huρ2_le : lInftyNormHk (by omega) (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (wkpSqH2 ρ)) ≤
      M ^ 3 := by
    calc lInftyNormHk (by omega) (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (wkpSqH2 ρ))
        ≤ lInftyNormHk (by omega) (TauCeti.Wkp.lowerOrder 2 u) *
            lInftyNormHk (by omega) (wkpSqH2 ρ) := lInftyNormHk_wkpMulH2_le _ _
      _ ≤ M * M ^ 2 := by
          rw [lInftyNormHk_lowerOrder]
          exact mul_le_mul hu_le hρ2_le (lInftyNormHk_nonneg _ _) hM_nn
      _ = M ^ 3 := by ring
  have huxρ2_le : lInftyNormHk le_rfl
      (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
        (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ))) ≤ M ^ 3 := by
    calc _ ≤ lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u)) *
              lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ)) :=
            lInftyNormHk_wkpMulH1_le _ _
      _ ≤ M * M ^ 2 := by
          rw [lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
          exact mul_le_mul hux_le hρ2_le (lInftyNormHk_nonneg _ _) hM_nn
      _ = M ^ 3 := by ring
  have hEq : (realHk2ToBesov0 (dpNonlinG u ρ)).block m =
      (realHkToBesovInf 2 (dpNonlinG u ρ)).block m := lp_eq_of_toDistr_eq' <| by
    rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block, toDistr_realHk2ToBesov0,
      toDistr_realHkToBesovInf]
  rw [hEq]
  set G₁ : RealHk 2 := wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u)
    (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ))
  set G₂ : RealHk 2 := TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2
    (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (wkpSqH2 ρ))
  set G₃ : RealHk 2 := TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
    (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
      (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ)))
  have hG1 : lInftyNormHk (by omega) G₁ ≤ M ^ 3 := by
    calc lInftyNormHk (by omega) G₁
        ≤ lInftyNormHk (by omega) (TauCeti.Wkp.lowerOrder 2 u) *
            lInftyNormHk (by omega) (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)) :=
          lInftyNormHk_wkpMulH2_le _ _
      _ ≤ M * M ^ 2 := by
          rw [lInftyNormHk_lowerOrder]
          exact mul_le_mul hu_le
            ((lInftyNormHk_helmholtzResolvent1DMap_le (by omega) _).trans hρ2_le)
            (lInftyNormHk_nonneg _ _) hM_nn
      _ = M ^ 3 := by ring
  have hG2 : lInftyNormHk (by omega) G₂ ≤ M ^ 3 :=
    (lInftyNormHk_helmholtzResolvent1DMap_le (by omega) _).trans huρ2_le
  have hG3 : lInftyNormHk (by omega) G₃ ≤ M ^ 3 :=
    (lInftyNormHk_helmholtzDerivResolvent1D_le le_rfl _).trans huxρ2_le
  have hG_inf : lInftyNormHk (by omega) (dpNonlinG u ρ) ≤ (5 / 2 : ℝ) * M ^ 3 := by
    change lInftyNormHk (by omega) (-(1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂ + (3 / 2 : ℝ) • G₃) ≤ _
    calc _ ≤ lInftyNormHk (by omega) (-(1 / 2 : ℝ) • G₁) +
              lInftyNormHk (by omega) ((1 / 2 : ℝ) • G₂) +
              lInftyNormHk (by omega) ((3 / 2 : ℝ) • G₃) :=
            (lInftyNormHk_add_le _ _ _).trans (add_le_add (lInftyNormHk_add_le _ _ _) le_rfl)
      _ = (1 / 2 : ℝ) * lInftyNormHk (by omega) G₁ + (1 / 2 : ℝ) * lInftyNormHk (by omega) G₂ +
            (3 / 2 : ℝ) * lInftyNormHk (by omega) G₃ := by
          rw [lInftyNormHk_smul, lInftyNormHk_smul, lInftyNormHk_smul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ (5 / 2 : ℝ) * M ^ 3 := by linarith
  have hdG1 : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 G₁) ≤ 2 * M ^ 3 := by
    dsimp only [G₁]; rw [wkpDeriv1D_wkpMulH2]
    have hdu : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u)) ≤ M := by
      rw [← TauCeti.lowerOrder_wkpDeriv1D, lInftyNormHk_lowerOrder]; exact hux_le
    have hdres : lInftyNormHk le_rfl
        (TauCeti.wkpDeriv1D 1 (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ))) ≤
        M ^ 2 := by
      have heq : TauCeti.wkpDeriv1D 1
          (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)) =
          TauCeti.Wkp.lowerOrder 1
            (TauCeti.Wkp.lowerOrder 2
              (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ))) := by
        rw [TauCeti.helmholtzResolvent1DMap_apply, ← TauCeti.lowerOrder_wkpDeriv1D,
          ← TauCeti.lowerOrder_wkpDeriv1D, TauCeti.helmholtzDerivResolvent1D_apply]
      rw [heq, lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
      exact (lInftyNormHk_helmholtzDerivResolvent1D_le (by omega) _).trans hρ2_le
    calc lInftyNormHk le_rfl _
        ≤ lInftyNormHk le_rfl (wkpMulH1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 u))
              (TauCeti.Wkp.lowerOrder 1
                (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)))) +
            lInftyNormHk le_rfl (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
              (TauCeti.wkpDeriv1D 1
                (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ)))) :=
          lInftyNormHk_add_le _ _ _
      _ ≤ M * M ^ 2 + M * M ^ 2 := by
          refine add_le_add ((lInftyNormHk_wkpMulH1_le _ _).trans ?_)
            ((lInftyNormHk_wkpMulH1_le _ _).trans ?_)
          · rw [lInftyNormHk_lowerOrder]
            exact mul_le_mul hdu
              ((lInftyNormHk_helmholtzResolvent1DMap_le (by omega) _).trans hρ2_le)
              (lInftyNormHk_nonneg _ _) hM_nn
          · rw [lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
            exact mul_le_mul hu_le hdres (lInftyNormHk_nonneg _ _) hM_nn
      _ = 2 * M ^ 3 := by ring
  have hdG2 : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 G₂) ≤ M ^ 3 := by
    have heq : TauCeti.wkpDeriv1D 1 G₂ =
        TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
            (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (wkpSqH2 ρ)))) := by
      dsimp only [G₂]
      rw [TauCeti.helmholtzResolvent1DMap_apply, ← TauCeti.lowerOrder_wkpDeriv1D,
        ← TauCeti.lowerOrder_wkpDeriv1D, TauCeti.helmholtzDerivResolvent1D_apply]
    rw [heq, lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
    exact (lInftyNormHk_helmholtzDerivResolvent1D_le (by omega) _).trans huρ2_le
  have hdG3 : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 G₃) ≤ 2 * M ^ 3 := by
    dsimp only [G₃]
    rw [← lInftyNormHk_neg, neg_wkpDeriv1D_helmholtzDerivResolvent1D 1 _]
    have ha := lInftyNormHk_sub_le le_rfl
      (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
        (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ)))
      (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
          (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ))))
    have hb := lInftyNormHk_helmholtzResolvent1DMap_le le_rfl
      (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
        (TauCeti.Wkp.lowerOrder 1 (wkpSqH2 ρ)))
    linarith
  have hdG_inf : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 (dpNonlinG u ρ)) ≤
      (9 / 2 : ℝ) * M ^ 3 := by
    change lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1
      (-(1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂ + (3 / 2 : ℝ) • G₃)) ≤ _
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    calc _ ≤ lInftyNormHk le_rfl (-(1 / 2 : ℝ) • TauCeti.wkpDeriv1D 1 G₁) +
              lInftyNormHk le_rfl ((1 / 2 : ℝ) • TauCeti.wkpDeriv1D 1 G₂) +
              lInftyNormHk le_rfl ((3 / 2 : ℝ) • TauCeti.wkpDeriv1D 1 G₃) :=
            (lInftyNormHk_add_le _ _ _).trans (add_le_add (lInftyNormHk_add_le _ _ _) le_rfl)
      _ = (1 / 2 : ℝ) * lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 G₁) +
            (1 / 2 : ℝ) * lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 G₂) +
            (3 / 2 : ℝ) * lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 G₃) := by
          rw [lInftyNormHk_smul, lInftyNormHk_smul, lInftyNormHk_smul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ (9 / 2 : ℝ) * M ^ 3 := by linarith
  calc (2 : ℝ) ^ (m : ℝ) * ‖(realHkToBesovInf 2 (dpNonlinG u ρ)).block m‖
      ≤ C₀ * (lInftyNormHk (by omega) (dpNonlinG u ρ) +
          lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 (dpNonlinG u ρ))) := hblk le_rfl _ m
    _ ≤ C₀ * ((5 / 2 : ℝ) * M ^ 3 + (9 / 2 : ℝ) * M ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add hG_inf hdG_inf) hC₀
    _ = C₀ * 7 * M ^ 3 := by ring

/-! ### 2. Lower Bound `\eqref{g1}` for `E₀ = E(ρ₀)` -/

/-- **Asymptotic frequency-window lower bound for `E₀ = E(ρ₀)`**:
there exist `c > 0` and `N : ℕ` such that for all `n ≥ N`,
`∑_{j ∈ ℕ(n)} 2^j ‖Δ_j E(ρ₀)‖_{L^∞} ≥ c (log n)²`. -/
theorem exists_window_dpNonlinE_rhoZero_ge :
    ∃ c : ℝ, ∃ N : ℕ, 0 < c ∧ 16 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      c * (Real.log n) ^ 2 ≤
        ∑ j ∈ indexSetN n,
          (2 : ℝ) ^ j * ‖(realHk3ToBesov1 (dpNonlinE (rhoZeroWkp n))).block (j + 1)‖ := by
  obtain ⟨C_ann, hCann_pos, hann⟩ := bernstein_annulus
  obtain ⟨c₀, N₀, hc₀_pos, hN₀_16, hρsq⟩ := exists_besovWindowNorm_rhoZeroSq_ge
  let J₀ : ℕ := Nat.clog 2 (⌈Real.sqrt (3 * C_ann ^ 3)⌉₊ + 1)
  have hJ₀_bound (j : ℕ) (hj : J₀ ≤ j) : 3 ≤ C_ann ^ (-(3 : ℤ)) * ((2 : ℝ) ^ j) ^ 2 := by
    have hsqrt : Real.sqrt (3 * C_ann ^ 3) ≤ (2 : ℝ) ^ j := by
      have h1 : Real.sqrt (3 * C_ann ^ 3) ≤ (⌈Real.sqrt (3 * C_ann ^ 3)⌉₊ + 1 : ℕ) := by
        push_cast; linarith [Nat.le_ceil (Real.sqrt (3 * C_ann ^ 3))]
      have h2 : ((⌈Real.sqrt (3 * C_ann ^ 3)⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos hj)
      exact h1.trans h2
    have hsq : 3 * C_ann ^ 3 ≤ ((2 : ℝ) ^ j) ^ 2 := by
      calc 3 * C_ann ^ 3 = (Real.sqrt (3 * C_ann ^ 3)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_mul_eq_div,
      le_div_iff₀ (pow_pos hCann_pos 3)]
    exact hsq
  set N : ℕ := max N₀ (4 * J₀)
  refine ⟨c₀ / (4 * C_ann ^ 2), N, by positivity, hN₀_16.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have htd_sq : realHkToTempDist 2 (wkpSqH2 (rhoZeroWkp n)) =
      (rhoZeroSqSchwartz n : 𝓢'(ℝ, ℂ)) := by
    rw [← toTempDist_realHkToLinfty (by omega)]
    ext ψ
    rw [Lp.toTemperedDistribution_apply,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_realHkToLinfty_ae (by omega) (wkpSqH2 (rhoZeroWkp n))] with x hx
    rw [hx, wkpEval1D_wkpSqH2, wkpEval1D_rhoZeroWkp]
    have hre : ((rhoZeroSchwartz n x).re : ℂ) = rhoZeroSchwartz n x :=
      Complex.ext rfl (rhoZeroSchwartz_im n x).symm
    rw [rhoZeroSqSchwartz_apply, sq, Complex.ofReal_mul, hre]
  have hvan_ann (j : ℕ) (u : 𝓢'(ℝ, ℂ)) :
      IsVanishingOn (𝓕 (littlewoodPaleyBlock ℂ paperChi (j + 1) u) : 𝓢'(ℝ, ℂ))
        (((2 : ℝ) ^ j) • paperAnnulus)ᶜ := by
    have hset : (((2 : ℝ) ^ j) • paperAnnulus)ᶜ =
        ball (0 : ℝ) ((2 : ℝ) ^ j * paperChi.rIn) ∪
          (closedBall (0 : ℝ) ((2 : ℝ) ^ (j + 1) * paperChi.rOut))ᶜ := by
      ext ξ
      simp only [Set.mem_compl_iff, Set.mem_smul_set, mem_paperAnnulus, Set.mem_union,
        mem_ball_zero_iff, mem_closedBall_zero_iff, Real.norm_eq_abs, paperChi_rIn, paperChi_rOut,
        pow_succ']
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
      constructor
      · intro h; by_contra h'; push Not at h'; apply h
        refine ⟨((2 : ℝ) ^ j)⁻¹ * ξ, ?_, by simp [smul_eq_mul]⟩
        rw [abs_mul, abs_inv, abs_of_pos hpos, le_inv_mul_iff₀ hpos, inv_mul_le_iff₀ hpos]
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      · rintro (h | h) ⟨η, ⟨h1, h2⟩, rfl⟩ <;> rw [smul_eq_mul, abs_mul, abs_of_pos hpos] at h
        · nlinarith
        · exact h (by nlinarith)
    rw [hset]
    exact isVanishingOn_fourier_lpBlock_succ_union paperChi j u
  set E₀ : RealHk 3 := dpNonlinE (rhoZeroWkp n)
  set g : RealHk 2 := wkpSqH2 (rhoZeroWkp n)
  set v : RealHk 2 := TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 g
  have hterm (j : ℕ) (hj : j ∈ indexSetN n) :
      (4 * C_ann ^ 2)⁻¹ * ‖(rhoZeroSqBesov n).block (j + 1)‖ ≤
        (2 : ℝ) ^ j * ‖(realHk3ToBesov1 E₀).block (j + 1)‖ := by
    have hj_ge : J₀ ≤ j := by
      have hmem := (mem_indexSetN_nat_bounds hj).2.1
      have h4J : 4 * J₀ ≤ n := (le_max_right _ _).trans hn
      omega
    set Eb : Lp ℂ (∞ : ℝ≥0∞) volume := (realHk3ToBesov1 E₀).block (j + 1)
    set gb : Lp ℂ (∞ : ℝ≥0∞) volume := (rhoZeroSqBesov n).block (j + 1)
    set vb : Lp ℂ (∞ : ℝ≥0∞) volume := (realHk2ToBesov0 v).block (j + 1)
    have hEb_d : (Eb : 𝓢'(ℝ, ℂ)) =
        littlewoodPaleyBlock ℂ paperChi (j + 1) (realHkToTempDist 3 E₀) := by
      dsimp only [Eb]; rw [TauCeti.BesovSpace.coe_block, toDistr_realHk3ToBesov1]
    have hgb_d : (gb : 𝓢'(ℝ, ℂ)) =
        littlewoodPaleyBlock ℂ paperChi (j + 1) (realHkToTempDist 2 g) := by
      dsimp only [gb]; rw [TauCeti.BesovSpace.coe_block, toDistr_rhoZeroSqBesov, ← htd_sq]
    have hvb_d : (vb : 𝓢'(ℝ, ℂ)) =
        littlewoodPaleyBlock ℂ paperChi (j + 1) (realHkToTempDist 2 v) := by
      dsimp only [vb]; rw [TauCeti.BesovSpace.coe_block, toDistr_realHk2ToBesov0]
    have hhelm_td : realHkToTempDist 2 v -
        ∂^{fun _ : Fin 2 ↦ (1 : ℝ)} (realHkToTempDist 2 v) = realHkToTempDist 2 g := by
      have hop := TauCeti.helmholtzOp1D_helmholtzResolvent1D 1 zero_lt_one 2 g
      rw [TauCeti.helmholtzOp1D_apply, one_smul, ← TauCeti.helmholtzResolvent1DMap_apply] at hop
      have h2 := congrArg (realHkToTempDist 2) hop
      rw [map_sub] at h2
      have hd2 : realHkToTempDist 2 (TauCeti.wkpDeriv1D 2 (TauCeti.wkpDeriv1D 3
          (TauCeti.helmholtzResolvent1D 1 zero_lt_one 2 g))) =
          ∂^{fun _ : Fin 2 ↦ (1 : ℝ)} (realHkToTempDist 2 v) := by
        rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
          LineDeriv.iteratedLineDerivOp_fin_zero]
        change realHkToTempDist 2 (TauCeti.wkpDeriv1D 2 (TauCeti.wkpDeriv1D 3
            (TauCeti.helmholtzResolvent1D 1 zero_lt_one 2 g))) =
          ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (realHkToTempDist 2 v))
        dsimp only [v]; rw [TauCeti.helmholtzResolvent1DMap_apply, realHkToTempDist_lowerOrder,
          realHkToTempDist_lowerOrder, lineDerivOp_realHkToTempDist, lineDerivOp_realHkToTempDist]
      rwa [hd2] at h2
    have hddv_eq : ∂^{fun _ : Fin 2 ↦ (1 : ℝ)} (vb : 𝓢'(ℝ, ℂ)) =
        ((vb - gb : Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) := by
      rw [Lp.toTemperedDistribution_sub, hvb_d, hgb_d, ← map_sub,
        LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
        LineDeriv.iteratedLineDerivOp_fin_zero]
      change ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ paperChi (j + 1)
          (realHkToTempDist 2 v))) =
        littlewoodPaleyBlock ℂ paperChi (j + 1) (realHkToTempDist 2 v - realHkToTempDist 2 g)
      rw [← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp,
        ← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp]
      have hsub : realHkToTempDist 2 v - realHkToTempDist 2 g =
          ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (realHkToTempDist 2 v)) := by
        rw [← hhelm_td, LineDeriv.iteratedLineDerivOp_succ_left,
          LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_fin_zero]
        change realHkToTempDist 2 v -
            (realHkToTempDist 2 v - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (realHkToTempDist 2 v))) = _
        abel
      rw [hsub]
    obtain ⟨v2, hv2_d, hv2_lo, -⟩ := hann (p := (∞ : ℝ≥0∞)) 2 (pow_pos two_pos j) vb
      (by rw [hvb_d]; exact hvan_ann j _)
    have hv2_eq : v2 = vb - gb := lp_eq_of_toDistr_eq' (hv2_d.symm.trans hddv_eq)
    rw [hv2_eq] at hv2_lo
    have hvb_le : ‖vb‖ ≤ (1 / 2 : ℝ) * ‖gb‖ := by
      have h3 : 3 * ‖vb‖ ≤ ‖vb - gb‖ := by
        calc 3 * ‖vb‖ ≤ (C_ann ^ (-(3 : ℤ)) * ((2 : ℝ) ^ j) ^ 2) * ‖vb‖ :=
              mul_le_mul_of_nonneg_right (hJ₀_bound j hj_ge) (norm_nonneg _)
          _ ≤ ‖vb - gb‖ := by simpa [show -((2 : ℕ) + 1 : ℤ) = -(3 : ℤ) by rfl] using hv2_lo
      have htri := norm_sub_le vb gb
      linarith
    have hdE_eq : ∂^{fun _ : Fin 1 ↦ (1 : ℝ)} (Eb : 𝓢'(ℝ, ℂ)) =
        (((1 / 2 : ℝ) : ℂ) • (gb - vb) : Lp ℂ (∞ : ℝ≥0∞) volume) := by
      rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_fin_zero, hEb_d,
        ← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp, lineDerivOp_realHkToTempDist,
        wkpDeriv1D_dpNonlinE, map_smul, map_sub, ← Complex.coe_smul, map_smul, map_sub,
        Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_sub, hgb_d, hvb_d]
    obtain ⟨E1, hE1_d, -, hE1_hi⟩ := hann (p := (∞ : ℝ≥0∞)) 1 (pow_pos two_pos j) Eb
      (by rw [hEb_d]; exact hvan_ann j _)
    have hE1_eq : E1 = ((1 / 2 : ℝ) : ℂ) • (gb - vb) :=
      lp_eq_of_toDistr_eq' (hE1_d.symm.trans hdE_eq)
    rw [hE1_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), pow_one] at hE1_hi
    have hlo_gb : (1 / 4 : ℝ) * ‖gb‖ ≤ (1 / 2 : ℝ) * ‖gb - vb‖ := by
      have htri := norm_sub_norm_le gb vb
      linarith
    have hpos : 0 < 4 * C_ann ^ 2 := by positivity
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    calc ‖gb‖ = 4 * ((1 / 4 : ℝ) * ‖gb‖) := by ring
      _ ≤ 4 * (C_ann ^ 2 * (2 : ℝ) ^ j * ‖Eb‖) :=
          mul_le_mul_of_nonneg_left (hlo_gb.trans hE1_hi) (by norm_num)
      _ = (2 : ℝ) ^ j * ‖Eb‖ * (4 * C_ann ^ 2) := by ring
  have hsum_ge := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← besovWindowNorm_zero_order] at hsum_ge
  calc c₀ / (4 * C_ann ^ 2) * (Real.log n) ^ 2
      = (4 * C_ann ^ 2)⁻¹ * (c₀ * (Real.log n) ^ 2) := by ring
    _ ≤ (4 * C_ann ^ 2)⁻¹ * besovWindowNorm n (rhoZeroSqBesov n) :=
        mul_le_mul_of_nonneg_left (hρsq ((le_max_left _ _).trans hn)) (by positivity)
    _ ≤ ∑ j ∈ indexSetN n, (2 : ℝ) ^ j * ‖(realHk3ToBesov1 E₀).block (j + 1)‖ := hsum_ge

/-! ### 3. `H³(ℝ)` Specializations of Lemma 2.2 for Steps 1 and 2 -/

/-- **`ℓ¹`-summable `H³(ℝ)` velocity commutator bound**:
there exists `C > 0` such that for all `u : RealHk 3`, the dyadic commutators
`[Δ_k, u ∂_x] u` (`k : ℕ`) satisfy
`∑' k, 2^k ‖[Δ_k, u ∂_x] u‖_{L^∞} ≤ C ‖∂_x u‖_{L^∞} ‖u‖_{B^1_{∞, 1}}`. -/
theorem exists_realHk_commutator_l1_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : RealHk 3),
      ∃ w : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ),
        (∀ k : ℕ, (w k : 𝓢'(ℝ, ℂ)) =
          littlewoodPaleyBlock ℂ paperChi k
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
                (realHkToLinfty (by omega) u)
                (realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 u)) :
                Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) -
            (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
              (realHkToLinfty (by omega) u)
              ((realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 u)).block k) :
              Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ))) ∧
        Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ) * ‖w k‖) ∧
        (∑' k : ℕ, (2 : ℝ) ^ (k : ℝ) * ‖w k‖) ≤
          C * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 u) * ‖realHk3ToBesov1 u‖ := by
  obtain ⟨C_cm, hCcm_pos, hcm⟩ := exists_besov_commutator_nat_le
  obtain ⟨C_der, hCder, hder⟩ := exists_besov_deriv_norm_le_uniform
  refine ⟨C_cm * (1 + C_der), by positivity, fun u ↦ ?_⟩
  set uInf : Lp ℂ (∞ : ℝ≥0∞) volume := realHkToLinfty (by omega) u
  set duInf : Lp ℂ (∞ : ℝ≥0∞) volume :=
    realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 u)
  set uB : TauCeti.BesovSpace ℂ paperChi 1 (∞ : ℝ≥0∞) 1 := realHk3ToBesov1 u
  set duB : TauCeti.BesovSpace ℂ paperChi 0 (∞ : ℝ≥0∞) 1 :=
    besovDeriv1DCLM (sub_self (1 : ℝ)).symm (∞ : ℝ≥0∞) 1 uB
  have hdu_td : ∂_{(1 : ℝ)} (uInf : 𝓢'(ℝ, ℂ)) = (duInf : 𝓢'(ℝ, ℂ)) := by
    rw [toTempDist_realHkToLinfty, toTempDist_realHkToLinfty, lineDerivOp_realHkToTempDist]
  have hduB_td : duB.toDistr = (duInf : 𝓢'(ℝ, ℂ)) := by
    dsimp only [duB, uB]
    rw [toDistr_besovDeriv1DCLM, toDistr_realHk3ToBesov1, lineDerivOp_realHkToTempDist,
      ← toTempDist_realHkToLinfty (by omega)]
  have huf_td : ∂_{(1 : ℝ)} uB.toDistr = (duInf : 𝓢'(ℝ, ℂ)) := by
    dsimp only [uB]
    rw [toDistr_realHk3ToBesov1, lineDerivOp_realHkToTempDist,
      ← toTempDist_realHkToLinfty (by omega)]
  obtain ⟨w, hw_d, seq, hseq, hseq_n⟩ := hcm uInf duInf duB uB duInf hdu_td hduB_td huf_td
  have hblk_eq (k : ℕ) :
      (besovDeriv1DCLM (sub_self (1 : ℝ)).symm (∞ : ℝ≥0∞) 1 uB).block k =
      (realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 u)).block k :=
    lp_eq_of_toDistr_eq' <| by
      rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block,
        toDistr_besovDeriv1DCLM, huf_td, toDistr_realHk2ToBesov0, toTempDist_realHkToLinfty]
  have hsum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ) * ‖w k‖) := by
    have h1 := (lp.memℓp seq).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    refine h1.congr fun k ↦ ?_
    rw [ENNReal.toReal_one, Real.rpow_one, hseq k, Real.norm_of_nonneg (by positivity)]
  have htsum_eq : ∑' k : ℕ, (2 : ℝ) ^ (k : ℝ) * ‖w k‖ = ‖seq‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    exact tsum_congr fun k ↦ by rw [hseq k, Real.norm_of_nonneg (by positivity)]
  refine ⟨w, fun k ↦ by rw [← hblk_eq k]; exact hw_d k, hsum, ?_⟩
  rw [htsum_eq]
  calc ‖seq‖ ≤ C_cm * (‖duInf‖ * ‖uB‖ + ‖duInf‖ * ‖duB‖) := hseq_n
    _ ≤ C_cm * (‖duInf‖ * ‖uB‖ + ‖duInf‖ * (C_der * ‖uB‖)) := by gcongr; exact hder uB
    _ = C_cm * (1 + C_der) * ‖duInf‖ * ‖uB‖ := by ring
    _ ≤ C_cm * (1 + C_der) * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 u) * ‖uB‖ := by
        gcongr; exact norm_realHkToLinfty_le (by omega) _

/-- **Step 2 commutator bound (`2^k ‖[Δ_k, u ∂_x] E‖_{L^∞}`)**:
there exists `C > 0` such that for all `u : RealHk 3` and `ρ : RealHk 2`, writing `E = dpNonlinE ρ`,
the dyadic commutators `[Δ_k, u ∂_x] E` (`k : ℕ`) satisfy
`2^k ‖[Δ_k, u ∂_x] E‖_{L^∞} ≤ C (‖u‖_{W^{1,∞}} + ‖ρ‖_{L^∞})³`. -/
theorem exists_realHk_commutator_dpNonlinE_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : RealHk 3) (ρ : RealHk 2),
      ∃ w : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ),
        (∀ k : ℕ, (w k : 𝓢'(ℝ, ℂ)) =
          littlewoodPaleyBlock ℂ paperChi k
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
                (realHkToLinfty (by omega) u)
                (realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ))) :
                Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ)) -
            (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
              (realHkToLinfty (by omega) u)
              ((realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ))).block k) :
              Lp ℂ (∞ : ℝ≥0∞) volume) : 𝓢'(ℝ, ℂ))) ∧
        ∀ k : ℕ, (2 : ℝ) ^ (k : ℝ) * ‖w k‖ ≤
          C * (w1InftyNormH3 u + lInftyNormHk (by omega) ρ) ^ 3 := by
  obtain ⟨C_cm, hCcm_pos, hcm⟩ := exists_besov_commutator_nat_le
  obtain ⟨C_E, hCE, hE_B⟩ := exists_besov1_inf_dpNonlinE_le
  obtain ⟨C_toB, hCtoB, htoB⟩ := exists_norm_lpToBesov0CLM_le
  set C : ℝ := C_cm * (C_E + C_toB) + 1
  refine ⟨C, by positivity, fun u ρ ↦ ?_⟩
  obtain ⟨E_B, hEB_d, hEB_n⟩ := hE_B ρ
  set uInf : Lp ℂ (∞ : ℝ≥0∞) volume := realHkToLinfty (by omega) u
  set duInf : Lp ℂ (∞ : ℝ≥0∞) volume :=
    realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 u)
  set duB : TauCeti.BesovSpace ℂ paperChi 0 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    lpToBesov0CLM (∞ : ℝ≥0∞) duInf
  set dEInf : Lp ℂ (∞ : ℝ≥0∞) volume :=
    realHkToLinfty (k := 2) (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ))
  have hdu_td : ∂_{(1 : ℝ)} (uInf : 𝓢'(ℝ, ℂ)) = (duInf : 𝓢'(ℝ, ℂ)) := by
    rw [toTempDist_realHkToLinfty, toTempDist_realHkToLinfty, lineDerivOp_realHkToTempDist]
  have hduB_td : duB.toDistr = (duInf : 𝓢'(ℝ, ℂ)) := toDistr_lpToBesov0CLM duInf
  have hdE_td : ∂_{(1 : ℝ)} E_B.toDistr = (dEInf : 𝓢'(ℝ, ℂ)) := by
    rw [hEB_d, lineDerivOp_realHkToTempDist, ← toTempDist_realHkToLinfty (by omega)]
  obtain ⟨w, hw_d, seq, hseq, hseq_n⟩ := hcm uInf duInf duB E_B dEInf hdu_td hduB_td hdE_td
  have hblk_eq (k : ℕ) :
      (besovDeriv1DCLM (sub_self (1 : ℝ)).symm (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) E_B).block k =
      (realHk2ToBesov0 (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ))).block k := lp_eq_of_toDistr_eq' <| by
    rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block,
      toDistr_besovDeriv1DCLM, hdE_td, toDistr_realHk2ToBesov0, toTempDist_realHkToLinfty]
  refine ⟨w, fun k ↦ by rw [← hblk_eq k]; exact hw_d k, fun k ↦ ?_⟩
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (by omega) ρ
  have hM_nn : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  have hdu_le : ‖duInf‖ ≤ M := (norm_realHkToLinfty_le (by omega) _).trans
    ((lInftyNormHk_deriv_le_w1InftyNormH3 u).trans
      (le_add_of_nonneg_right (lInftyNormHk_nonneg _ ρ)))
  have hρ_le : lInftyNormHk (by omega) ρ ≤ M := le_add_of_nonneg_left (w1InftyNormH3_nonneg u)
  have hEB_le : ‖E_B‖ ≤ C_E * M ^ 2 :=
    hEB_n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lInftyNormHk_nonneg _ ρ) hρ_le 2) hCE)
  have hdE_le : ‖dEInf‖ ≤ M ^ 2 := (norm_realHkToLinfty_le (by omega) _).trans
    ((lInftyNormHk_deriv_dpNonlinE_le ρ).trans (pow_le_pow_left₀ (lInftyNormHk_nonneg _ ρ) hρ_le 2))
  have hduB_le : ‖duB‖ ≤ C_toB * M := (htoB duInf).trans (mul_le_mul_of_nonneg_left hdu_le hCtoB)
  have hpt : (2 : ℝ) ^ (k : ℝ) * ‖w k‖ ≤ ‖seq‖ := by
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero seq k
    rwa [hseq k, Real.norm_of_nonneg (by positivity)] at h1
  calc (2 : ℝ) ^ (k : ℝ) * ‖w k‖ ≤ ‖seq‖ := hpt
    _ ≤ C_cm * (‖duInf‖ * ‖E_B‖ + ‖dEInf‖ * ‖duB‖) := hseq_n
    _ ≤ C_cm * (M * (C_E * M ^ 2) + M ^ 2 * (C_toB * M)) := by gcongr
    _ = C_cm * (C_E + C_toB) * M ^ 3 := by ring
    _ ≤ C * M ^ 3 := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)

end Papers.arxiv_2204_14151
