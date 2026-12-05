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

public import PaperLib.Analysis.PDE.TwoComponentDP.HelmholtzResolvent
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2204_14151.LittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Multiplication, `L^∞` / `W^{1,∞}` Norms, Helmholtz Bridges, and Besov Embeddings

This module develops the functional-analytic Sobolev, Helmholtz resolvent, and Sobolev-to-Besov
foundations in Lean for the Cauchy problem of the two-component Degasperis–Procesi system on the
real line (`arXiv:2204.14151`), reusing the canonical `PDE.TwoComponentDP` carriers and estimates:

1. **Canonical 1D Sobolev spaces, products, and `L^∞` / `W^{1,∞}` norms**:
   - `Papers.arxiv_2204_14151.RealHk`, `Papers.arxiv_2204_14151.realHkToTempDist`,
     compatibility with `TauCeti.Wkp.lowerOrder`, weak derivatives, and Fourier transforms.
   - `Papers.arxiv_2204_14151.wkpSqH1`, `Papers.arxiv_2204_14151.wkpSqH2`,
     `Papers.arxiv_2204_14151.wkpMulH1`, `Papers.arxiv_2204_14151.wkpMulH2`,
     `Papers.arxiv_2204_14151.wkpMulH1H0`, Leibniz product rules, and Fréchet chain rules.
   - `Papers.arxiv_2204_14151.lInftyNormHk` and `Papers.arxiv_2204_14151.w1InftyNormH3`.

2. **1D Helmholtz Green's kernel bridge and resolvent `L^∞` bounds**:
   - `Papers.arxiv_2204_14151.negDerivGreenKernel`,
     `Papers.arxiv_2204_14151.negDerivGreenConv`, and exact physical-space
     (`PorousMedium.expGreenConv 1`, `negDerivGreenConv`) and
     `TemperedDistribution.laplacianResolvent ℂ 1` bridges for `(1 - ∂_x²)⁻¹` and
     `-∂_x (1 - ∂_x²)⁻¹`.
   - Sharp `L^∞` contraction bounds (`lInftyNormHk_helmholtzResolvent1D_le`,
     `lInftyNormHk_helmholtzDerivResolvent1D_le`) and quadratic Helmholtz operator identities.

3. **Sobolev-to-Besov embeddings**:
   - `Papers.arxiv_2204_14151.realHkToBesselSpace`, `Papers.arxiv_2204_14151.realHkToBesovInf`,
     `Papers.arxiv_2204_14151.realHk3ToBesov1`, and `Papers.arxiv_2204_14151.realHk2ToBesov0`,
     embedding `H^3(ℝ) →L[ℝ] B^1_{∞,1}(ℝ)` and `H^2(ℝ) →L[ℝ] B^0_{∞,1}(ℝ)` while preserving
     tempered distributions.

## Main declarations

* `Papers.arxiv_2204_14151.RealHk`, `Papers.arxiv_2204_14151.realHkToTempDist`,
  `Papers.arxiv_2204_14151.wkpSqH1`, `Papers.arxiv_2204_14151.wkpSqH2`,
  `Papers.arxiv_2204_14151.wkpMulH1`, `Papers.arxiv_2204_14151.wkpMulH2`,
  `Papers.arxiv_2204_14151.wkpMulH1H0`, `Papers.arxiv_2204_14151.lInftyNormHk`,
  `Papers.arxiv_2204_14151.w1InftyNormH3`
* `Papers.arxiv_2204_14151.negDerivGreenKernel`, `Papers.arxiv_2204_14151.negDerivGreenConv`,
  `Papers.arxiv_2204_14151.wkpEval1D_helmholtzResolvent1D_eq_expGreenConv`,
  `Papers.arxiv_2204_14151.wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv`,
  `Papers.arxiv_2204_14151.realHkToTempDist_helmholtzResolvent1D`,
  `Papers.arxiv_2204_14151.realHkToTempDist_helmholtzDerivResolvent1D`,
  `Papers.arxiv_2204_14151.lInftyNormHk_helmholtzResolvent1D_le`,
  `Papers.arxiv_2204_14151.lInftyNormHk_helmholtzDerivResolvent1D_le`,
  `Papers.arxiv_2204_14151.wkpSqH2_sub_helmholtzResolvent1DMap`
* `Papers.arxiv_2204_14151.realHkToBesselSpace`, `Papers.arxiv_2204_14151.realHkToBesovInf`,
  `Papers.arxiv_2204_14151.realHk3ToBesov1`, `Papers.arxiv_2204_14151.realHk2ToBesov0`

## Source correspondence

* Supports the Cauchy formulation `\label{dp0}`–`\label{dp}` and `L^∞` / `W^{1,∞}` resolvent
  estimates in Section 1 and Section 3.2 of `arXiv:2204.14151`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal FourierTransform LineDeriv Real SchwartzMap
  Topology ZeroAtInfty

/-! ### 1. Canonical 1D Sobolev Carriers, Multiplication, and `L^∞` / `W^{1,∞}` Norms -/

/-- Canonical real whole-line `L²` Sobolev space `H^k(ℝ) = W^{k,2}(ℝ)`. -/
abbrev RealHk (k : ℕ) : Type := PDE.TwoComponentDP.RealHk k

/-- Continuous real-linear embedding `H^k(ℝ) →L[ℝ] 𝓢'(ℝ, ℂ)` into complexified tempered
distributions. -/
def realHkToTempDist (k : ℕ) : RealHk k →L[ℝ] 𝓢'(ℝ, ℂ) :=
  ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).comp (TauCeti.wkpValue1D k))

theorem realHkToTempDist_def (k : ℕ) (u : RealHk k) :
    realHkToTempDist k u =
      ((Complex.ofRealCLM.compLp (TauCeti.wkpValue1D k u) : Lp ℂ 2 (volume : Measure ℝ)) :
        𝓢'(ℝ, ℂ)) := by
  simp only [realHkToTempDist]; rfl

@[simp]
theorem realHkToTempDist_lowerOrder (k : ℕ) (u : RealHk (k + 1)) :
    realHkToTempDist k (TauCeti.Wkp.lowerOrder k u) = realHkToTempDist (k + 1) u := by
  rw [realHkToTempDist_def, realHkToTempDist_def, TauCeti.wkpValue1D_lowerOrder]

/-- Distributional derivative compatibility for `realHkToTempDist`. -/
theorem lineDerivOp_realHkToTempDist (k : ℕ) (u : RealHk (k + 1)) :
    ∂_{(1 : ℝ)} (realHkToTempDist (k + 1) u) =
      realHkToTempDist k (TauCeti.wkpDeriv1D k u) := by
  rw [realHkToTempDist_def, realHkToTempDist_def]
  exact (TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
    (TauCeti.wkpValue1D (k + 1) u) (TauCeti.wkpValue1D k (TauCeti.wkpDeriv1D k u)) 1).mp
    (TauCeti.hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D k u)

/-- Distributional Fourier transform of `realHkToTempDist k u` equals `TauCeti.wkpFourier1D k u`. -/
theorem fourier_realHkToTempDist (k : ℕ) (u : RealHk k) :
    𝓕 (realHkToTempDist k u) = (TauCeti.wkpFourier1D k u : 𝓢'(ℝ, ℂ)) := by
  rw [realHkToTempDist_def, TauCeti.wkpFourier1D_def, Lp.fourier_toTemperedDistribution_eq]; rfl

private lemma realHkToTempDist_eq_fourierMultiplierCLM {k k' : ℕ} {g : ℝ → ℂ}
    (hg : g.HasTemperateGrowth) {u : RealHk k} {v : RealHk k'}
    (hF : (TauCeti.wkpFourier1D k' v : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ g ξ * TauCeti.wkpFourier1D k u ξ) :
    realHkToTempDist k' v =
      TemperedDistribution.fourierMultiplierCLM ℂ g (realHkToTempDist k u) := by
  have hf_eq : (𝓕 (realHkToTempDist k' v) : 𝓢'(ℝ, ℂ)) =
      𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ g (realHkToTempDist k u)) := by
    ext ψ
    rw [fourier_realHkToTempDist, TemperedDistribution.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, fourier_realHkToTempDist,
      Lp.smulLeftCLM_toTemperedDistribution_apply hg, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hF.mono fun ξ hξ ↦ by simp [hξ, smul_eq_mul])
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢'(ℝ, ℂ)) (realHkToTempDist k' v), hf_eq,
    FourierTransform.fourierInv_fourier_eq]

/-- Pointwise squaring `u ↦ u²` on `H¹(ℝ)`. -/
abbrev wkpSqH1 : RealHk 1 → RealHk 1 := PDE.TwoComponentDP.wkpSqH1

theorem wkpSqH1_def (u : RealHk 1) :
    wkpSqH1 u = TauCeti.nemytskiiH1Const (f := fun s : ℝ ↦ s ^ 2) (contDiff_id.pow 2) 0 u :=
  PDE.TwoComponentDP.wkpSqH1_def u

/-- Pointwise squaring `u ↦ u²` on `H²(ℝ)`. -/
abbrev wkpSqH2 : RealHk 2 → RealHk 2 := PDE.TwoComponentDP.wkpSqH2

theorem wkpSqH2_def (u : RealHk 2) :
    wkpSqH2 u = TauCeti.nemytskiiH2Const (f := fun s : ℝ ↦ s ^ 2) (contDiff_id.pow 2) 0 u :=
  PDE.TwoComponentDP.wkpSqH2_def u

theorem wkpSqH1_zero : wkpSqH1 0 = 0 := PDE.TwoComponentDP.wkpSqH1_zero

theorem wkpSqH2_zero : wkpSqH2 0 = 0 := PDE.TwoComponentDP.wkpSqH2_zero

theorem lowerOrder_wkpSqH2 (u : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (wkpSqH2 u) = wkpSqH1 (TauCeti.Wkp.lowerOrder 1 u) :=
  PDE.TwoComponentDP.lowerOrder_wkpSqH2 u

theorem wkpEval1D_wkpSqH1 (u : RealHk 1) (x : ℝ) :
    TauCeti.wkpEval1D 1 le_rfl (wkpSqH1 u) x = (TauCeti.wkpEval1D 1 le_rfl u x) ^ 2 :=
  PDE.TwoComponentDP.wkpEval1D_wkpSqH1 u x

theorem wkpEval1D_wkpSqH2 (u : RealHk 2) (x : ℝ) :
    TauCeti.wkpEval1D 2 (by omega) (wkpSqH2 u) x = (TauCeti.wkpEval1D 2 (by omega) u x) ^ 2 :=
  PDE.TwoComponentDP.wkpEval1D_wkpSqH2 u x

/-- Local Lipschitz bound for `wkpSqH1` on `H¹(ℝ)`. -/
theorem norm_wkpSqH1_sub_le (u v : RealHk 1) :
    ‖wkpSqH1 u - wkpSqH1 v‖ ≤ 6 * max ‖u‖ ‖v‖ * ‖u - v‖ :=
  PDE.TwoComponentDP.norm_wkpSqH1_sub_le u v

/-- Quadratic norm bound `‖wkpSqH1 u‖ ≤ 6 * ‖u‖ ^ 2` on `H¹(ℝ)`. -/
theorem norm_wkpSqH1_le (u : RealHk 1) : ‖wkpSqH1 u‖ ≤ 6 * ‖u‖ ^ 2 :=
  PDE.TwoComponentDP.norm_wkpSqH1_le u

/-- Continuity of `wkpSqH1` on `H¹(ℝ)`. -/
theorem continuous_wkpSqH1 : Continuous wkpSqH1 :=
  PDE.TwoComponentDP.continuous_wkpSqH1

/-- Continuity of `wkpSqH2` on `H²(ℝ)`. -/
theorem continuous_wkpSqH2 : Continuous wkpSqH2 :=
  PDE.TwoComponentDP.continuous_wkpSqH2

/-- Pointwise multiplication `u · v` on `H¹(ℝ)` constructed by polarization. -/
abbrev wkpMulH1 : RealHk 1 → RealHk 1 → RealHk 1 := PDE.TwoComponentDP.wkpMulH1

theorem wkpMulH1_def (u v : RealHk 1) :
    wkpMulH1 u v = (2 : ℝ)⁻¹ • (wkpSqH1 (u + v) - wkpSqH1 u - wkpSqH1 v) :=
  PDE.TwoComponentDP.wkpMulH1_def u v

/-- Pointwise multiplication `u · v` on `H²(ℝ)` constructed by polarization. -/
abbrev wkpMulH2 : RealHk 2 → RealHk 2 → RealHk 2 := PDE.TwoComponentDP.wkpMulH2

theorem wkpMulH2_def (u v : RealHk 2) :
    wkpMulH2 u v = (2 : ℝ)⁻¹ • (wkpSqH2 (u + v) - wkpSqH2 u - wkpSqH2 v) :=
  PDE.TwoComponentDP.wkpMulH2_def u v

theorem wkpEval1D_wkpMulH1 (u v : RealHk 1) (x : ℝ) :
    TauCeti.wkpEval1D 1 le_rfl (wkpMulH1 u v) x =
      TauCeti.wkpEval1D 1 le_rfl u x * TauCeti.wkpEval1D 1 le_rfl v x :=
  PDE.TwoComponentDP.wkpEval1D_wkpMulH1 u v x

theorem wkpEval1D_wkpMulH2 (u v : RealHk 2) (x : ℝ) :
    TauCeti.wkpEval1D 2 (by omega) (wkpMulH2 u v) x =
      TauCeti.wkpEval1D 2 (by omega) u x * TauCeti.wkpEval1D 2 (by omega) v x :=
  PDE.TwoComponentDP.wkpEval1D_wkpMulH2 u v x

theorem lowerOrder_wkpMulH2 (u v : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (wkpMulH2 u v) =
      wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.Wkp.lowerOrder 1 v) :=
  PDE.TwoComponentDP.lowerOrder_wkpMulH2 u v

theorem wkpMulH1_self (u : RealHk 1) : wkpMulH1 u u = wkpSqH1 u :=
  PDE.TwoComponentDP.wkpMulH1_self u

theorem wkpMulH2_self (u : RealHk 2) : wkpMulH2 u u = wkpSqH2 u :=
  PDE.TwoComponentDP.wkpMulH2_self u

theorem wkpMulH1_comm (u v : RealHk 1) : wkpMulH1 u v = wkpMulH1 v u :=
  PDE.TwoComponentDP.wkpMulH1_comm u v

theorem wkpMulH2_comm (u v : RealHk 2) : wkpMulH2 u v = wkpMulH2 v u :=
  PDE.TwoComponentDP.wkpMulH2_comm u v

theorem wkpMulH1_zero_left (v : RealHk 1) : wkpMulH1 0 v = 0 :=
  PDE.TwoComponentDP.wkpMulH1_zero_left v

theorem wkpMulH1_zero_right (u : RealHk 1) : wkpMulH1 u 0 = 0 :=
  PDE.TwoComponentDP.wkpMulH1_zero_right u

theorem wkpMulH2_zero_left (v : RealHk 2) : wkpMulH2 0 v = 0 :=
  PDE.TwoComponentDP.wkpMulH2_zero_left v

theorem wkpMulH2_zero_right (u : RealHk 2) : wkpMulH2 u 0 = 0 :=
  PDE.TwoComponentDP.wkpMulH2_zero_right u

theorem wkpMulH1_add_left (u₁ u₂ v : RealHk 1) :
    wkpMulH1 (u₁ + u₂) v = wkpMulH1 u₁ v + wkpMulH1 u₂ v :=
  PDE.TwoComponentDP.wkpMulH1_add_left u₁ u₂ v

theorem wkpMulH1_add_right (u v₁ v₂ : RealHk 1) :
    wkpMulH1 u (v₁ + v₂) = wkpMulH1 u v₁ + wkpMulH1 u v₂ :=
  PDE.TwoComponentDP.wkpMulH1_add_right u v₁ v₂

theorem wkpMulH1_sub_left (u₁ u₂ v : RealHk 1) :
    wkpMulH1 (u₁ - u₂) v = wkpMulH1 u₁ v - wkpMulH1 u₂ v :=
  PDE.TwoComponentDP.wkpMulH1_sub_left u₁ u₂ v

theorem wkpMulH1_sub_right (u v₁ v₂ : RealHk 1) :
    wkpMulH1 u (v₁ - v₂) = wkpMulH1 u v₁ - wkpMulH1 u v₂ :=
  PDE.TwoComponentDP.wkpMulH1_sub_right u v₁ v₂

theorem wkpMulH1_smul_left (c : ℝ) (u v : RealHk 1) :
    wkpMulH1 (c • u) v = c • wkpMulH1 u v :=
  PDE.TwoComponentDP.wkpMulH1_smul_left c u v

theorem wkpMulH1_smul_right (c : ℝ) (u v : RealHk 1) :
    wkpMulH1 u (c • v) = c • wkpMulH1 u v :=
  PDE.TwoComponentDP.wkpMulH1_smul_right c u v

/-- Banach-algebra norm bound `‖wkpMulH1 u v‖ ≤ 18 * ‖u‖ * ‖v‖` on `H¹(ℝ)`. -/
theorem norm_wkpMulH1_le (u v : RealHk 1) : ‖wkpMulH1 u v‖ ≤ 18 * ‖u‖ * ‖v‖ :=
  PDE.TwoComponentDP.norm_wkpMulH1_le u v

/-- Continuity of `wkpMulH1` on `H¹(ℝ) × H¹(ℝ)`. -/
theorem continuous_wkpMulH1 : Continuous fun p : RealHk 1 × RealHk 1 ↦ wkpMulH1 p.1 p.2 :=
  PDE.TwoComponentDP.continuous_wkpMulH1

/-- Continuity of `wkpMulH2` on `H²(ℝ) × H²(ℝ)`. -/
theorem continuous_wkpMulH2 : Continuous fun p : RealHk 2 × RealHk 2 ↦ wkpMulH2 p.1 p.2 :=
  PDE.TwoComponentDP.continuous_wkpMulH2

/-- **Leibniz product rule for `wkpMulH2`**: for `u, v ∈ H²(ℝ)`,
`∂_x (u · v) = (∂_x u) · v + u · (∂_x v)` in `H¹(ℝ)`. -/
theorem wkpDeriv1D_wkpMulH2 (u v : RealHk 2) :
    TauCeti.wkpDeriv1D 1 (wkpMulH2 u v) =
      wkpMulH1 (TauCeti.wkpDeriv1D 1 u) (TauCeti.Wkp.lowerOrder 1 v) +
        wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.wkpDeriv1D 1 v) :=
  PDE.TwoComponentDP.wkpDeriv1D_wkpMulH2 u v

/-- Chain-rule specialization `∂_x (v²) = 2 v ∂_x v` for `v ∈ H²(ℝ)`. -/
theorem wkpDeriv1D_wkpSqH2 (v : RealHk 2) :
    TauCeti.wkpDeriv1D 1 (wkpSqH2 v) =
      (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v) :=
  PDE.TwoComponentDP.wkpDeriv1D_wkpSqH2 v

/-- Pointwise multiplication `H¹(ℝ) × L²(ℝ) → L²(ℝ)` (`RealHk 1 → RealHk 0 → RealHk 0`). -/
abbrev wkpMulH1H0 : RealHk 1 → RealHk 0 → RealHk 0 := PDE.TwoComponentDP.wkpMulH1H0

theorem wkpValue1D_wkpMulH1H0_ae (u : RealHk 1) (v : RealHk 0) :
    (TauCeti.wkpValue1D 0 (wkpMulH1H0 u v) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpEval1D 1 le_rfl u x * TauCeti.wkpValue1D 0 v x :=
  PDE.TwoComponentDP.wkpValue1D_wkpMulH1H0_ae u v

theorem norm_wkpMulH1H0_le (u : RealHk 1) (v : RealHk 0) :
    ‖wkpMulH1H0 u v‖ ≤ ‖TauCeti.wkpEval1D 1 le_rfl u‖ * ‖v‖ :=
  PDE.TwoComponentDP.norm_wkpMulH1H0_le u v

/-- Continuity of `wkpMulH1H0` on `H¹(ℝ) × H⁰(ℝ)`. -/
theorem continuous_wkpMulH1H0 : Continuous fun p : RealHk 1 × RealHk 0 ↦ wkpMulH1H0 p.1 p.2 :=
  PDE.TwoComponentDP.continuous_wkpMulH1H0

theorem wkpMulH1H0_lowerOrder (u v : RealHk 1) :
    wkpMulH1H0 u (TauCeti.Wkp.lowerOrder 0 v) = TauCeti.Wkp.lowerOrder 0 (wkpMulH1 u v) :=
  PDE.TwoComponentDP.wkpMulH1H0_lowerOrder u v

/-- Chain-rule formula `∂_x (v²) = 2 v ∂_x v` in `L²(ℝ)` (`RealHk 0`) for `v ∈ H¹(ℝ)`. -/
theorem wkpDeriv1D_wkpSqH1 (v : RealHk 1) :
    TauCeti.wkpDeriv1D 0 (wkpSqH1 v) = (2 : ℝ) • wkpMulH1H0 v (TauCeti.wkpDeriv1D 0 v) :=
  PDE.TwoComponentDP.wkpDeriv1D_wkpSqH1 v

/-- **Leibniz product rule for `wkpMulH1`**: for `u, v ∈ H¹(ℝ)`,
`∂_x (u · v) = u · (∂_x v) + v · (∂_x u)` in `L²(ℝ)` (`RealHk 0`). -/
theorem wkpDeriv1D_wkpMulH1 (u v : RealHk 1) :
    TauCeti.wkpDeriv1D 0 (wkpMulH1 u v) =
      wkpMulH1H0 u (TauCeti.wkpDeriv1D 0 v) + wkpMulH1H0 v (TauCeti.wkpDeriv1D 0 u) :=
  PDE.TwoComponentDP.wkpDeriv1D_wkpMulH1 u v

/-- Fréchet derivative of `wkpSqH1` on `H¹(ℝ)` and induced `HasDerivWithinAt` chain rule. -/
theorem hasDerivWithinAt_wkpSqH1 {g : ℝ → RealHk 1} {g' : RealHk 1} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun τ ↦ wkpSqH1 (g τ)) ((2 : ℝ) • wkpMulH1 (g t) g') s t :=
  PDE.TwoComponentDP.hasDerivWithinAt_wkpSqH1 hg

/-- Uniform `L^∞(ℝ)` norm on `H^k(ℝ)` (`1 ≤ k`), given by the `C₀(ℝ, ℝ)` supremum norm of the
canonical continuous representative `TauCeti.wkpEval1D k hk u`. -/
abbrev lInftyNormHk := @PDE.TwoComponentDP.lInftyNormHk

theorem lInftyNormHk_def {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    lInftyNormHk hk u = ‖TauCeti.wkpEval1D k hk u‖ :=
  PDE.TwoComponentDP.lInftyNormHk_def hk u

/-- `W^{1,∞}(ℝ)` norm on `H³(ℝ)`, defined as `‖u‖_{L^∞} + ‖∂_x u‖_{L^∞}`. -/
abbrev w1InftyNormH3 : RealHk 3 → ℝ := PDE.TwoComponentDP.w1InftyNormH3

theorem w1InftyNormH3_def (u : RealHk 3) :
    w1InftyNormH3 u =
      lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) u +
        lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u) :=
  PDE.TwoComponentDP.w1InftyNormH3_def u

theorem lInftyNormHk_zero {k : ℕ} (hk : 1 ≤ k) : lInftyNormHk hk 0 = 0 :=
  PDE.TwoComponentDP.lInftyNormHk_zero hk

theorem w1InftyNormH3_zero : w1InftyNormH3 0 = 0 :=
  PDE.TwoComponentDP.w1InftyNormH3_zero

theorem lInftyNormHk_neg {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    lInftyNormHk hk (-u) = lInftyNormHk hk u :=
  PDE.TwoComponentDP.lInftyNormHk_neg hk u

theorem lInftyNormHk_lowerOrder {k : ℕ} (hk : 1 ≤ k) (u : RealHk (k + 1)) :
    lInftyNormHk hk (TauCeti.Wkp.lowerOrder k u) = lInftyNormHk (by omega) u :=
  PDE.TwoComponentDP.lInftyNormHk_lowerOrder hk u

theorem lInftyNormHk_nonneg {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) : 0 ≤ lInftyNormHk hk u :=
  PDE.TwoComponentDP.lInftyNormHk_nonneg hk u

theorem w1InftyNormH3_nonneg (u : RealHk 3) : 0 ≤ w1InftyNormH3 u :=
  PDE.TwoComponentDP.w1InftyNormH3_nonneg u

theorem lInftyNormHk_le_w1InftyNormH3 (u : RealHk 3) :
    lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) u ≤ w1InftyNormH3 u :=
  PDE.TwoComponentDP.lInftyNormHk_le_w1InftyNormH3 u

theorem lInftyNormHk_deriv_le_w1InftyNormH3 (u : RealHk 3) :
    lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u) ≤ w1InftyNormH3 u :=
  PDE.TwoComponentDP.lInftyNormHk_deriv_le_w1InftyNormH3 u

theorem lInftyNormHk_add_le {k : ℕ} (hk : 1 ≤ k) (u v : RealHk k) :
    lInftyNormHk hk (u + v) ≤ lInftyNormHk hk u + lInftyNormHk hk v :=
  PDE.TwoComponentDP.lInftyNormHk_add_le hk u v

theorem lInftyNormHk_sub_le {k : ℕ} (hk : 1 ≤ k) (u v : RealHk k) :
    lInftyNormHk hk (u - v) ≤ lInftyNormHk hk u + lInftyNormHk hk v :=
  PDE.TwoComponentDP.lInftyNormHk_sub_le hk u v

theorem lInftyNormHk_smul {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (u : RealHk k) :
    lInftyNormHk hk (c • u) = |c| * lInftyNormHk hk u :=
  PDE.TwoComponentDP.lInftyNormHk_smul hk c u

theorem abs_wkpEval1D_le_lInftyNormHk {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) (x : ℝ) :
    |TauCeti.wkpEval1D k hk u x| ≤ lInftyNormHk hk u :=
  PDE.TwoComponentDP.abs_wkpEval1D_le_lInftyNormHk hk u x

theorem lInftyNormHk_le_iff {k : ℕ} (hk : 1 ≤ k) {u : RealHk k} {M : ℝ} (hM : 0 ≤ M) :
    lInftyNormHk hk u ≤ M ↔ ∀ x : ℝ, |TauCeti.wkpEval1D k hk u x| ≤ M :=
  PDE.TwoComponentDP.lInftyNormHk_le_iff hk hM

/-- Sobolev embedding `‖u‖_{L^∞} ≤ ‖u‖_{H^k}` for all `1 ≤ k`. -/
theorem lInftyNormHk_le_norm {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) : lInftyNormHk hk u ≤ ‖u‖ :=
  PDE.TwoComponentDP.lInftyNormHk_le_norm hk u

theorem continuous_lInftyNormHk {k : ℕ} (hk : 1 ≤ k) : Continuous (lInftyNormHk hk) :=
  PDE.TwoComponentDP.continuous_lInftyNormHk hk

theorem continuous_w1InftyNormH3 : Continuous w1InftyNormH3 :=
  PDE.TwoComponentDP.continuous_w1InftyNormH3

theorem lInftyNormHk_wkpMulH1_le (u v : RealHk 1) :
    lInftyNormHk le_rfl (wkpMulH1 u v) ≤ lInftyNormHk le_rfl u * lInftyNormHk le_rfl v :=
  PDE.TwoComponentDP.lInftyNormHk_wkpMulH1_le u v

theorem lInftyNormHk_wkpMulH2_le (u v : RealHk 2) :
    lInftyNormHk (Nat.le_succ 1) (wkpMulH2 u v) ≤
      lInftyNormHk (Nat.le_succ 1) u * lInftyNormHk (Nat.le_succ 1) v :=
  PDE.TwoComponentDP.lInftyNormHk_wkpMulH2_le u v

theorem lInftyNormHk_wkpSqH1 (u : RealHk 1) :
    lInftyNormHk le_rfl (wkpSqH1 u) = lInftyNormHk le_rfl u ^ 2 :=
  PDE.TwoComponentDP.lInftyNormHk_wkpSqH1 u

theorem lInftyNormHk_wkpSqH2 (u : RealHk 2) :
    lInftyNormHk (Nat.le_succ 1) (wkpSqH2 u) = lInftyNormHk (Nat.le_succ 1) u ^ 2 :=
  PDE.TwoComponentDP.lInftyNormHk_wkpSqH2 u

/-! ### 2. 1D Helmholtz Green's Kernel Bridge and Resolvent `L^∞` Bounds -/

/-- Explicit evaluation `PorousMedium.expGreenKernel 1 x = 2⁻¹ * Real.exp (-|x|)`. -/
theorem expGreenKernel_one_apply (x : ℝ) :
    PorousMedium.expGreenKernel 1 x = 2⁻¹ * Real.exp (-|x|) :=
  PDE.TwoComponentDP.expGreenKernel_one_apply x

/-- Physical-space kernel `-∂_x G(x) = 2⁻¹ * Real.sign x * Real.exp (-|x|)` of the negative
derivative Helmholtz resolvent `-∂_x (1 - ∂_x²)⁻¹`. -/
abbrev negDerivGreenKernel : ℝ → ℝ := PDE.TwoComponentDP.negDerivGreenKernel

theorem negDerivGreenKernel_def (x : ℝ) :
    negDerivGreenKernel x = 2⁻¹ * Real.sign x * Real.exp (-|x|) :=
  PDE.TwoComponentDP.negDerivGreenKernel_def x

theorem negDerivGreenKernel_zero : negDerivGreenKernel 0 = 0 :=
  PDE.TwoComponentDP.negDerivGreenKernel_zero

theorem negDerivGreenKernel_neg (x : ℝ) : negDerivGreenKernel (-x) = -negDerivGreenKernel x :=
  PDE.TwoComponentDP.negDerivGreenKernel_neg x

theorem abs_negDerivGreenKernel_le (x : ℝ) :
    |negDerivGreenKernel x| ≤ PorousMedium.expGreenKernel 1 x :=
  PDE.TwoComponentDP.abs_negDerivGreenKernel_le x

/-- Physical-space convolution `(negDerivGreenConv g)(x) = ∫ y, (-∂_x G)(x - y) g(y)` representing
`-∂_x (1 - ∂_x²)⁻¹ g`. -/
abbrev negDerivGreenConv : (ℝ → ℝ) → ℝ → ℝ := PDE.TwoComponentDP.negDerivGreenConv

theorem negDerivGreenConv_def (g : ℝ → ℝ) (x : ℝ) :
    negDerivGreenConv g x = ∫ y : ℝ, negDerivGreenKernel (x - y) * g y :=
  PDE.TwoComponentDP.negDerivGreenConv_def g x

theorem negDerivGreenConv_zero (x : ℝ) : negDerivGreenConv 0 x = 0 :=
  PDE.TwoComponentDP.negDerivGreenConv_zero x

/-- Uniform `L^∞` contraction bound for `PorousMedium.expGreenConv 1` on bounded measurable
functions (without requiring `g ∈ L¹(ℝ)`). -/
theorem abs_expGreenConv_one_le_of_bdd {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) (x : ℝ) :
    |PorousMedium.expGreenConv 1 g x| ≤ M :=
  PDE.TwoComponentDP.abs_expGreenConv_one_le_of_bdd hg_meas hg_bdd x

/-- Uniform `L^∞` contraction bound for `negDerivGreenConv` on bounded measurable functions. -/
theorem abs_negDerivGreenConv_le_of_bdd {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) (x : ℝ) :
    |negDerivGreenConv g x| ≤ M :=
  PDE.TwoComponentDP.abs_negDerivGreenConv_le_of_bdd hg_meas hg_bdd x

/-- **Physical-space Green's kernel representation of `(1 - ∂_x²)⁻¹`**: for `1 ≤ k` and
`g ∈ H^k(ℝ)`, `((1 - ∂_x²)⁻¹ g)(x) = (G * g)(x) = PorousMedium.expGreenConv 1 g x`. -/
theorem wkpEval1D_helmholtzResolvent1D_eq_expGreenConv {k : ℕ} (hk : 1 ≤ k) (g : RealHk k)
    (x : ℝ) :
    TauCeti.wkpEval1D (k + 2) (by omega) (TauCeti.helmholtzResolvent1D 1 zero_lt_one k g) x =
      PorousMedium.expGreenConv 1 (TauCeti.wkpEval1D k hk g) x :=
  PDE.TwoComponentDP.wkpEval1D_helmholtzResolvent1D_eq_expGreenConv hk g x

/-- Green's kernel representation of `TauCeti.helmholtzResolvent1DMap 1 zero_lt_one`. -/
theorem wkpEval1D_helmholtzResolvent1DMap_eq_expGreenConv {k : ℕ} (hk : 1 ≤ k) (g : RealHk k)
    (x : ℝ) :
    TauCeti.wkpEval1D k hk (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g) x =
      PorousMedium.expGreenConv 1 (TauCeti.wkpEval1D k hk g) x :=
  PDE.TwoComponentDP.wkpEval1D_helmholtzResolvent1DMap_eq_expGreenConv hk g x

/-- **Physical-space Green's kernel representation of `-∂_x (1 - ∂_x²)⁻¹`**: for `1 ≤ k` and
`g ∈ H^k(ℝ)`, `(-∂_x (1 - ∂_x²)⁻¹ g)(x) = negDerivGreenConv g x`. -/
theorem wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv {k : ℕ} (hk : 1 ≤ k)
    (g : RealHk k) (x : ℝ) :
    TauCeti.wkpEval1D (k + 1) (by omega)
        (-(TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g)) x =
      negDerivGreenConv (TauCeti.wkpEval1D k hk g) x :=
  PDE.TwoComponentDP.wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv hk g x

/-- Physical-space Green's kernel representation of `∂_x (1 - ∂_x²)⁻¹` (`-negDerivGreenConv`). -/
theorem wkpEval1D_helmholtzDerivResolvent1D_eq_neg_negDerivGreenConv {k : ℕ} (hk : 1 ≤ k)
    (g : RealHk k) (x : ℝ) :
    TauCeti.wkpEval1D (k + 1) (by omega)
        (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g) x =
      -negDerivGreenConv (TauCeti.wkpEval1D k hk g) x :=
  PDE.TwoComponentDP.wkpEval1D_helmholtzDerivResolvent1D_eq_neg_negDerivGreenConv hk g x

/-- **Bridge to `TemperedDistribution.laplacianResolvent ℂ 1`**: on complexified tempered
distributions, `TauCeti.helmholtzResolvent1D 1 zero_lt_one` agrees with
`TemperedDistribution.laplacianResolvent ℂ 1`. -/
theorem realHkToTempDist_helmholtzResolvent1D (k : ℕ) (g : RealHk k) :
    realHkToTempDist (k + 2) (TauCeti.helmholtzResolvent1D 1 zero_lt_one k g) =
      TemperedDistribution.laplacianResolvent ℂ 1 (realHkToTempDist k g) := by
  rw [TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM]
  have htg : (fun ξ : ℝ ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth := by
    have h := TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (E := ℝ) (a := (2 * π) ^ 2)
      (by positivity) zero_lt_one
    fun_prop
  refine realHkToTempDist_eq_fourierMultiplierCLM htg ?_
  filter_upwards [TauCeti.wkpFourier1D_helmholtzResolvent1D_ae 1 zero_lt_one k g] with ξ hξ
  rw [hξ, TauCeti.helmholtzSymbol_def]
  congr 1
  rw [Real.norm_eq_abs, sq_abs, one_mul, ← Complex.ofReal_inv]
  congr 2
  ring

/-- Bridge for `TauCeti.helmholtzResolvent1DMap 1 zero_lt_one` to `laplacianResolvent ℂ 1`. -/
theorem realHkToTempDist_helmholtzResolvent1DMap (k : ℕ) (g : RealHk k) :
    realHkToTempDist k (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g) =
      TemperedDistribution.laplacianResolvent ℂ 1 (realHkToTempDist k g) := by
  rw [TauCeti.helmholtzResolvent1DMap_apply, realHkToTempDist_lowerOrder,
    realHkToTempDist_lowerOrder, realHkToTempDist_helmholtzResolvent1D]

/-- **Bridge for `TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one`** to
`∂_1 (TemperedDistribution.laplacianResolvent ℂ 1 ·)`. -/
theorem realHkToTempDist_helmholtzDerivResolvent1D (k : ℕ) (g : RealHk k) :
    realHkToTempDist (k + 1) (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g) =
      ∂_{(1 : ℝ)} (TemperedDistribution.laplacianResolvent ℂ 1 (realHkToTempDist k g)) := by
  rw [TauCeti.helmholtzDerivResolvent1D_apply, ← lineDerivOp_realHkToTempDist,
    realHkToTempDist_helmholtzResolvent1D]

/-- **`L^∞` contraction for `(1 - ∂_x²)⁻¹`**:
`‖(1 - ∂_x²)⁻¹ g‖_{L^∞} ≤ ‖g‖_{L^∞}` for all `g ∈ H^k(ℝ)` (`1 ≤ k`). -/
theorem lInftyNormHk_helmholtzResolvent1D_le {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) :
    lInftyNormHk (by omega) (TauCeti.helmholtzResolvent1D 1 zero_lt_one k g) ≤
      lInftyNormHk hk g :=
  PDE.TwoComponentDP.lInftyNormHk_helmholtzResolvent1D_le hk g

/-- `L^∞` contraction `‖helmholtzResolvent1DMap 1 zero_lt_one k g‖_{L^∞} ≤ ‖g‖_{L^∞}`. -/
theorem lInftyNormHk_helmholtzResolvent1DMap_le {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) :
    lInftyNormHk hk (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g) ≤ lInftyNormHk hk g :=
  PDE.TwoComponentDP.lInftyNormHk_helmholtzResolvent1DMap_le hk g

/-- **`L^∞` contraction for `∂_x (1 - ∂_x²)⁻¹`**:
`‖∂_x (1 - ∂_x²)⁻¹ g‖_{L^∞} ≤ ‖g‖_{L^∞}` for all `g ∈ H^k(ℝ)` (`1 ≤ k`). -/
theorem lInftyNormHk_helmholtzDerivResolvent1D_le {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) :
    lInftyNormHk (by omega) (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g) ≤
      lInftyNormHk hk g :=
  PDE.TwoComponentDP.lInftyNormHk_helmholtzDerivResolvent1D_le hk g

/-- **Second-derivative Helmholtz resolvent identity**:
`-∂_x (∂_x (1 - ∂_x²)⁻¹ g) = g - (1 - ∂_x²)⁻¹ g` in `H^k(ℝ)`. -/
theorem neg_wkpDeriv1D_helmholtzDerivResolvent1D (k : ℕ) (g : RealHk k) :
    -(TauCeti.wkpDeriv1D k (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g)) =
      g - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g :=
  PDE.TwoComponentDP.neg_wkpDeriv1D_helmholtzDerivResolvent1D k g

/-- **Quadratic derivative-resolvent factorization**: for `v ∈ H²(ℝ)`,
`∂_x (1 - ∂_x²)⁻¹ (v²) = 2 (1 - ∂_x²)⁻¹ (v ∂_x v)` in `H³(ℝ)`. -/
theorem helmholtzDerivResolvent1D_wkpSqH2 (v : RealHk 2) :
    TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 v) =
      (2 : ℝ) • TauCeti.helmholtzResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v)) :=
  PDE.TwoComponentDP.helmholtzDerivResolvent1D_wkpSqH2 v

/-- **Quadratic Helmholtz commutator / difference identity in `H²(ℝ)`**: for `v ∈ H²(ℝ)`,
`v² - (1 - ∂_x²)⁻¹ (v²) = -2 ∂_x (1 - ∂_x²)⁻¹ (v ∂_x v)`. -/
theorem wkpSqH2_sub_helmholtzResolvent1DMap (v : RealHk 2) :
    wkpSqH2 v - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 v) =
      -(2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v)) :=
  PDE.TwoComponentDP.wkpSqH2_sub_helmholtzResolvent1DMap v

/-- **Quadratic Helmholtz difference identity in `H¹(ℝ)`**: for `v ∈ H²(ℝ)`,
`lowerOrder 1 (v²) - lowerOrder 1 ((1 - ∂_x²)⁻¹ (v²))` equals
`-2 lowerOrder 1 (∂_x (1 - ∂_x²)⁻¹ (v ∂_x v))`. -/
theorem lowerOrder_wkpSqH2_sub_helmholtzResolvent1DMap (v : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (wkpSqH2 v) -
        TauCeti.Wkp.lowerOrder 1 (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 v)) =
      -(2 : ℝ) • TauCeti.Wkp.lowerOrder 1 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v))) :=
  PDE.TwoComponentDP.lowerOrder_wkpSqH2_sub_helmholtzResolvent1DMap v

/-! ### 3. Sobolev-to-Besov Embeddings -/

private lemma besselWeight_meas (k : ℕ) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) volume := by
  fun_prop

private lemma besselWeight_sym (k : ℕ) :
    (fun ξ : ℝ ↦ (((1 + ‖-ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) =ᵐ[volume]
      fun ξ : ℝ ↦ star ((((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) :=
  .of_forall fun ξ ↦ by simp

private lemma besselWeight_bound (k : ℕ) :
    ∀ᵐ ξ ∂volume,
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)‖ ≤
        1 * (1 + (2 * Real.pi * ξ) ^ 2) ^ (((k : ℤ) : ℝ) / 2) :=
  .of_forall fun ξ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg ξ, show (1 : ℝ) ≤ (2 * Real.pi) ^ 2 by nlinarith [Real.pi_gt_three]]

private lemma besselWeight_hasTemperateGrowth (k : ℕ) :
    (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- Continuous real-linear embedding `H^k(ℝ) →L[ℝ] H^{k, 2}(ℝ, ℂ)` into Mathlib's complex
Bessel-potential space, preserving the underlying tempered distribution. -/
def realHkToBesselSpace (k : ℕ) : RealHk k →L[ℝ] H^{k, 2}(ℝ, ℂ) :=
  (((BesselPotentialSpace.toLpₗᵢ ℝ ℂ k 2).symm.toLinearIsometry.toContinuousLinearMap
      ).restrictScalars ℝ).comp
    (((Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).comp (TauCeti.wkpValue1D 0)).comp
      (TauCeti.wkpFourierMultiplier (k := k) (k' := 0) (d := (k : ℤ)) (by omega)
        (besselWeight_meas k) (besselWeight_sym k) zero_le_one (besselWeight_bound k)))

@[simp]
theorem toDistr_realHkToBesselSpace (k : ℕ) (u : RealHk k) :
    (realHkToBesselSpace k u).toDistr = realHkToTempDist k u := by
  set v : RealHk 0 :=
    TauCeti.wkpFourierMultiplier (k := k) (k' := 0) (d := (k : ℤ)) (by omega)
      (besselWeight_meas k) (besselWeight_sym k) zero_le_one (besselWeight_bound k) u
  have hv_td :
      realHkToTempDist 0 v =
        TemperedDistribution.besselPotential ℝ ℂ (k : ℝ) (realHkToTempDist k u) :=
    realHkToTempDist_eq_fourierMultiplierCLM (besselWeight_hasTemperateGrowth k)
      (TauCeti.wkpFourier1D_wkpFourierMultiplier_ae (k := k) (k' := 0) (d := (k : ℤ)) (by omega)
        (besselWeight_meas k) (besselWeight_sym k) zero_le_one (besselWeight_bound k) u)
  change ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ k 2).symm
      (Complex.ofRealCLM.compLp (TauCeti.wkpValue1D 0 v))).toDistr =
    realHkToTempDist k u
  rw [BesselPotentialSpace.toLpₗᵢ_symm_apply, ← realHkToTempDist_def 0 v, hv_td,
    TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]

/-- Continuous `ℂ`-linear Bessel-to-Besov embedding `H^{k, 2}(ℝ, ℂ) →L[ℂ] B^{k - 1/2}_{∞,∞}(ℝ)`
preserving the underlying tempered distribution. -/
def besselSpaceToBesovInf (k : ℕ) :
    H^{k, 2}(ℝ, ℂ) →L[ℂ] TauCeti.BesovSpace ℂ paperChi ((k : ℝ) - 1 / 2) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
  (TauCeti.BesovSpace.besselPotentialEquiv ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (0 : ℝ)
      (by simp [ENNReal.toReal_ofNat])).toContinuousLinearMap ∘L
    (TauCeti.BesovSpace.inclusionOfExponentLE ℂ paperChi (∞ : ℝ≥0∞)
        (by norm_num : (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) ∘L
      BesselPotentialSpace.toBesovSpace paperChi)

@[simp]
theorem toDistr_besselSpaceToBesovInf (k : ℕ) (w : H^{k, 2}(ℝ, ℂ)) :
    (besselSpaceToBesovInf k w).toDistr = w.toDistr := by
  change (TauCeti.BesovSpace.besselPotentialEquiv ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (0 : ℝ)
      (by simp [ENNReal.toReal_ofNat])
    (TauCeti.BesovSpace.inclusionOfExponentLE ℂ paperChi (∞ : ℝ≥0∞)
        (by norm_num : (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
      (BesselPotentialSpace.toBesovSpace paperChi w))).toDistr = w.toDistr
  rw [TauCeti.BesovSpace.toDistr_besselPotentialEquiv,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
    TauCeti.BesovSpace.toDistr_inclusionOfExponentLE,
    BesselPotentialSpace.toDistr_toBesovSpace]

/-- Continuous real-linear Sobolev-to-Besov embedding `H^k(ℝ) →L[ℝ] B^{k - 1/2}_{∞,∞}(ℝ)`
preserving the underlying tempered distribution. -/
def realHkToBesovInf (k : ℕ) :
    RealHk k →L[ℝ] TauCeti.BesovSpace ℂ paperChi ((k : ℝ) - 1 / 2) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
  ((besselSpaceToBesovInf k).restrictScalars ℝ).comp (realHkToBesselSpace k)

@[simp]
theorem toDistr_realHkToBesovInf (k : ℕ) (u : RealHk k) :
    (realHkToBesovInf k u).toDistr = realHkToTempDist k u := by
  change (besselSpaceToBesovInf k (realHkToBesselSpace k u)).toDistr = realHkToTempDist k u
  rw [toDistr_besselSpaceToBesovInf, toDistr_realHkToBesselSpace]

/-- Continuous real-linear embedding `H³(ℝ) →L[ℝ] B^1_{∞,1}(ℝ)` into the critical Besov space
for velocity `u`, preserving the underlying tempered distribution. -/
def realHk3ToBesov1 : RealHk 3 →L[ℝ] TauCeti.BesovSpace ℂ paperChi 1 (∞ : ℝ≥0∞) 1 :=
  ((TauCeti.BesovSpace.inclusionOfLT ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1
      (by norm_num : (1 : ℝ) < ((3 : ℕ) : ℝ) - 1 / 2)).restrictScalars ℝ).comp
    (realHkToBesovInf 3)

theorem toDistr_realHk3ToBesov1 (u : RealHk 3) :
    (realHk3ToBesov1 u).toDistr = realHkToTempDist 3 u := by
  change (TauCeti.BesovSpace.inclusionOfLT ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1
      (by norm_num : (1 : ℝ) < ((3 : ℕ) : ℝ) - 1 / 2) (realHkToBesovInf 3 u)).toDistr =
    realHkToTempDist 3 u
  rw [TauCeti.BesovSpace.toDistr_inclusionOfLT, toDistr_realHkToBesovInf]

/-- Continuous real-linear embedding `H²(ℝ) →L[ℝ] B^0_{∞,1}(ℝ)` into the critical Besov space
for density `ρ`, preserving the underlying tempered distribution. -/
def realHk2ToBesov0 : RealHk 2 →L[ℝ] TauCeti.BesovSpace ℂ paperChi 0 (∞ : ℝ≥0∞) 1 :=
  ((TauCeti.BesovSpace.inclusionOfLT ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1
      (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ) - 1 / 2)).restrictScalars ℝ).comp
    (realHkToBesovInf 2)

theorem toDistr_realHk2ToBesov0 (ρ : RealHk 2) :
    (realHk2ToBesov0 ρ).toDistr = realHkToTempDist 2 ρ := by
  change (TauCeti.BesovSpace.inclusionOfLT ℂ paperChi (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1
      (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ) - 1 / 2) (realHkToBesovInf 2 ρ)).toDistr =
    realHkToTempDist 2 ρ
  rw [TauCeti.BesovSpace.toDistr_inclusionOfLT, toDistr_realHkToBesovInf]

end Papers.arxiv_2204_14151
