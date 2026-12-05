module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07261.ConservationLawAFC
public import Papers.arxiv_2207_07261.LowOrder
public import Papers.arxiv_2207_07261.EntropyStability
public import Papers.arxiv_2207_07261.MonolithicLimiting
public import Papers.arxiv_2207_07261.EntropyFix
public import Papers.arxiv_2207_07261.EntropyFixAndProperties
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2207_07261.MomentumLimiting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive SSP-RK CFL Rule and Entropy-Limited Positivity Witness

Formalizes the adaptive SSP-RK CFL rule from Section 5 (`\label{sec:swe-num}`, `L997–1000`) of
`arXiv:2207.07261v1` (`iccfd11-3003.tex`) under standard Lean axioms, together with Euler, SSP2
Heun, and SSP3 Shu–Osher RK3 height preservation at `Δt = adaptiveCflDt ν S ...` and a concrete
2-node sloped-bathymetry witness.

## Source correspondence
- `iccfd11-3003.tex`, Section 5 (`L997–1000`).

## Formalization notes
None for the declarations in this module.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Adaptive SSP-RK CFL Rule (`L997–1000`) -/

section AdaptiveCFL

variable {ι : Type*} {d : ℕ}

/-- Adaptive SSP-RK CFL time step (`L998–1000`):
$\Delta t = \min_{i \in S} \frac{\nu\, m_i}{\sum_{j \in \mathcal{N}_i \setminus \{i\}}
2 d_{ij}}$. -/
def adaptiveCflDt [DecidableEq ι] (ν : ℝ) (S : Finset ι) (hne : S.Nonempty)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) : ℝ :=
  S.inf' hne fun i ↦ (ν * mLump i) / ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j

@[grind =] theorem adaptiveCflDt_apply [DecidableEq ι] (ν : ℝ) (S : Finset ι)
    (hne : S.Nonempty) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) :
    adaptiveCflDt ν S hne stencil d_coeff mLump = S.inf' hne fun i ↦
      (ν * mLump i) / ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j := by unfold adaptiveCflDt; rfl

/-- Nonnegativity of `adaptiveCflDt` for `ν ≥ 0`, `m_i ≥ 0`, and `d_{ij} ≥ 0`. -/
theorem adaptiveCflDt_nonneg [DecidableEq ι] {ν : ℝ} {S : Finset ι} (hne : S.Nonempty)
    (stencil : ι → Finset ι) {d_coeff : ι → ι → ℝ} {mLump : ι → ℝ} (hν : 0 ≤ ν)
    (hm : ∀ i ∈ S, 0 ≤ mLump i) (hd : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 ≤ d_coeff i j) :
    0 ≤ adaptiveCflDt ν S hne stencil d_coeff mLump :=
  Finset.le_inf' hne _ fun i hi ↦ div_nonneg (mul_nonneg hν (hm i hi))
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg two_pos.le (hd i hi j hj))

/-- Monotonicity of `adaptiveCflDt` with respect to the CFL parameter `ν`. -/
theorem adaptiveCflDt_mono [DecidableEq ι] {ν₁ ν₂ : ℝ} {S : Finset ι} (hne : S.Nonempty)
    (stencil : ι → Finset ι) {d_coeff : ι → ι → ℝ} {mLump : ι → ℝ} (hν : ν₁ ≤ ν₂)
    (hm : ∀ i ∈ S, 0 ≤ mLump i) (hd : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 ≤ d_coeff i j) :
    adaptiveCflDt ν₁ S hne stencil d_coeff mLump ≤
      adaptiveCflDt ν₂ S hne stencil d_coeff mLump :=
  Finset.le_inf' hne _ fun i hi ↦ (Finset.inf'_le _ hi).trans <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hν (hm i hi))
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg two_pos.le (hd i hi j hj))

/-- Verification of the algebraic CFL condition `\eqref{eq-cfl}` at every node `i ∈ S`. -/
theorem adaptiveCflDt_cfl [DecidableEq ι] {ν : ℝ} {S : Finset ι} (hne : S.Nonempty)
    (stencil : ι → Finset ι) {d_coeff : ι → ι → ℝ} {mLump : ι → ℝ} (hν : ν ≤ 1)
    (hm : ∀ i ∈ S, 0 < mLump i) (hD : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j) :
    ∀ i ∈ S, 0 ≤ 1 - (adaptiveCflDt ν S hne stencil d_coeff mLump / mLump i) *
      ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j := by
  intro i hi; have hmi := hm i hi; have hDi := hD i hi
  have hdiv : adaptiveCflDt ν S hne stencil d_coeff mLump / mLump i ≤
      ν / ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j :=
    (div_le_div_of_nonneg_right (Finset.inf'_le _ hi) hmi.le).trans_eq
      (by field_simp [hmi.ne', hDi.ne'])
  linarith [(mul_le_mul_of_nonneg_right hdiv hDi.le).trans_eq (div_mul_cancel₀ ν hDi.ne')]

/-- Forward-Euler height nonnegativity at `adaptiveCflDt ν S ...` for `0 ≤ ν ≤ 1`. -/
theorem forwardEuler_adaptiveCfl_entropyLimitedHeight_nonneg [DecidableEq ι] (g ν : ℝ)
    (S : Finset ι) (hne : S.Nonempty) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (f_h : ι → ι → ℝ)
    (fStar_hv : ι → ι → Euc[d]) {i : ι} (hi : i ∈ S) (hg : 0 ≤ g) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hm_S : ∀ k ∈ S, 0 < mLump k) (hd_S : ∀ k ∈ S, ∀ j ∈ (stencil k).erase k, 0 ≤ d_coeff k j)
    (hD_S : ∀ k ∈ S, 0 < ∑ j ∈ (stencil k).erase k, 2 * d_coeff k j)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hd_symm : ∀ j ∈ (stencil i).erase i, d_coeff i j = d_coeff j i)
    (hrus : rusanovCoeff g c h v ≤ d_coeff)
    (hsymm : ∀ j ∈ (stencil i).erase i, i ∈ (stencil j).erase j) (hh : ∀ k, 0 ≤ h k)
    (hhv : ∀ k, hv k = h k • v k)
    (htad_ij : ∀ j ∈ (stencil i).erase i, (d_coeff i j / 2) *
      tadmorEntropyP g d_coeff c h b hv v i j ≤ tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : ∀ j ∈ (stencil i).erase i, (d_coeff j i / 2) *
      tadmorEntropyP g d_coeff c h b hv v j i ≤ tadmorEntropyQ g d_coeff c h b hv v j i) :
    0 ≤ forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux
          (entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
            (tadmorEntropyQ g d_coeff c h b hv v) (tadmorEntropyR g d_coeff c h b hv v
              (limitedMassFlux stencil d_coeff c h b hv f_h) fStar_hv))
          (limitedMassFlux stencil d_coeff c w b hv f_h) k j))
      (adaptiveCflDt ν S hne stencil d_coeff mLump) h i :=
  forwardEuler_entropyLimitedHeight_nonneg_of_coeff g stencil d_coeff mLump c h b hv v f_h
    fStar_hv hg (adaptiveCflDt_nonneg hne stencil hν0 (fun k hk ↦ (hm_S k hk).le) hd_S)
    (hm_S i hi) hd hd_symm hrus (adaptiveCflDt_cfl hne stencil hν1 hm_S hD_S i hi) hsymm hh hhv
    htad_ij htad_ji

private lemma adaptiveCflDt_stage_cfl [DecidableEq ι] {ν : ℝ} {S : Finset ι} (hne : S.Nonempty)
    (stencil : ι → Finset ι) {d₀ d_s : ι → ι → ℝ} {mLump : ι → ℝ}
    (hm : ∀ i ∈ S, 0 < mLump i) (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d₀ i j)
    (hds : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 ≤ d_s i j)
    (hratio : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_s i j ≤ d₀ i j) :
    ∀ i ∈ S, 0 ≤ 1 - (adaptiveCflDt ν S hne stencil d₀ mLump / mLump i) *
      ∑ j ∈ (stencil i).erase i, 2 * d_s i j := by
  intro i hi
  have hmi := hm i hi; have hDi₀ := hD₀ i hi
  have hDis_nn : 0 ≤ ∑ j ∈ (stencil i).erase i, 2 * d_s i j :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg two_pos.le (hds i hi j hj)
  have hdiv : adaptiveCflDt ν S hne stencil d₀ mLump / mLump i ≤
      ν / ∑ j ∈ (stencil i).erase i, 2 * d₀ i j :=
    (div_le_div_of_nonneg_right (Finset.inf'_le _ hi) hmi.le).trans_eq
      (by field_simp [hmi.ne', hDi₀.ne'])
  have hprod : (adaptiveCflDt ν S hne stencil d₀ mLump / mLump i) *
      ∑ j ∈ (stencil i).erase i, 2 * d_s i j ≤
      (ν / ∑ j ∈ (stencil i).erase i, 2 * d₀ i j) *
      ∑ j ∈ (stencil i).erase i, 2 * d_s i j :=
    mul_le_mul_of_nonneg_right hdiv hDis_nn
  have hsum_le : ν * ∑ j ∈ (stencil i).erase i, 2 * d_s i j ≤
      ∑ j ∈ (stencil i).erase i, 2 * d₀ i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ by linarith [hratio i hi j hj]
  have hle1 : (ν / ∑ j ∈ (stencil i).erase i, 2 * d₀ i j) *
      ∑ j ∈ (stencil i).erase i, 2 * d_s i j ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hDi₀]; exact hsum_le
  linarith

private lemma adaptiveCflDt_cfl_lt [DecidableEq ι] {ν : ℝ} {S : Finset ι} (hne : S.Nonempty)
    (stencil : ι → Finset ι) {d₀ : ι → ι → ℝ} {mLump : ι → ℝ} (hν : ν < 1)
    (hm : ∀ i ∈ S, 0 < mLump i) (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d₀ i j) :
    ∀ i ∈ S, 0 < 1 - (adaptiveCflDt ν S hne stencil d₀ mLump / mLump i) *
      ∑ j ∈ (stencil i).erase i, 2 * d₀ i j := by
  intro i hi
  have hmi := hm i hi; have hDi₀ := hD₀ i hi
  have hdiv : adaptiveCflDt ν S hne stencil d₀ mLump / mLump i ≤
      ν / ∑ j ∈ (stencil i).erase i, 2 * d₀ i j :=
    (div_le_div_of_nonneg_right (Finset.inf'_le _ hi) hmi.le).trans_eq
      (by field_simp [hmi.ne', hDi₀.ne'])
  linarith [(mul_le_mul_of_nonneg_right hdiv hDi₀.le).trans_eq (div_mul_cancel₀ ν hDi₀.ne')]

/-- SSP2 Heun height nonnegativity for `sweEntropyLimitedRhs` at
`Δt = adaptiveCflDt ν S ...` (`ν = 0.5, 0.05` in Section 5), deriving stage-1 CFL from
`ν * d_coeff u₁ i j ≤ d_coeff u₀ i j`. -/
theorem heunStep_adaptiveCfl_sweEntropyLimited_height_nonneg [DecidableEq ι] (g ν : ℝ)
    (S : Finset ι) (hne : S.Nonempty) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    {u₀ : ι → ℝ × Euc[d]} (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hm : ∀ k ∈ S, 0 < mLump k)
    (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1)
    (hhv₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hCflRatio₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₁ i j ≤ d_coeff u₀ i j)
    (hβ₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₁ i j ∈ Set.Icc 0 1) :
    ∀ k ∈ S, 0 ≤ (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
      (adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump) u₀ k).1 :=
  heunStep_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv β
    hstencil_sub hstencil_symm hg
    (adaptiveCflDt_nonneg hne stencil hν0 (fun k hk ↦ (hm k hk).le)
      fun i hi j hj ↦ (hd₀ i hi j hj).le)
    hm hh₀ hhv₀ hd₀ hd₀_symm hrus₀ (adaptiveCflDt_cfl hne stencil hν1 hm hD₀) hβ₀ hhv₁ hd₁
    hd₁_symm hrus₁
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₁ i hi j hj).le)
      hCflRatio₁)
    hβ₁

/-- SSP2 Heun height nonnegativity for `sweStageEntropyLimiterCoeff` at
`Δt = adaptiveCflDt ν S ...` (`ν = 0.5, 0.05` in Section 5). -/
theorem heunStep_adaptiveCfl_sweEntropyLimiterCoeff_height_nonneg [DecidableEq ι] (g ν : ℝ)
    (S : Finset ι) (hne : S.Nonempty) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hm : ∀ k ∈ S, 0 < mLump k)
    (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) *
          tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2) (v u₀) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2) (v u₀) i j)
    (hhv₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hCflRatio₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₁ i j ≤ d_coeff u₀ i j)
    (htad₁ :
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j) :
    ∀ k ∈ S, 0 ≤ (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv))
      (adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump) u₀ k).1 :=
  heunStep_sweEntropyLimiterCoeff_height_nonneg g stencil d_coeff mLump c b v f_h f_hv
    hstencil_sub hstencil_symm hg
    (adaptiveCflDt_nonneg hne stencil hν0 (fun k hk ↦ (hm k hk).le)
      fun i hi j hj ↦ (hd₀ i hi j hj).le)
    hm hh₀ hhv₀ hd₀ hd₀_symm hrus₀ (adaptiveCflDt_cfl hne stencil hν1 hm hD₀) htad₀ hhv₁ hd₁
    hd₁_symm hrus₁
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₁ i hi j hj).le)
      hCflRatio₁)
    htad₁

/-- Strictly wet SSP2 Heun height positivity for `sweStageEntropyLimiterCoeff` with
`v u k = (u k).1⁻¹ • (u k).2` at `Δt = adaptiveCflDt ν S ...` (`0 ≤ ν < 1`). -/
theorem heunStep_adaptiveCfl_sweEntropyLimiterCoeff_height_pos_of_inv [DecidableEq ι] (g ν : ℝ)
    (S : Finset ι) (hne : S.Nonempty) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    {u₀ : ι → ℝ × Euc[d]} (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hm : ∀ k ∈ S, 0 < mLump k)
    (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hh₀ : ∀ k ∈ S, 0 < (u₀ k).1)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤ d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) * tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j)
    (hd₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hCflRatio₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₁ i j ≤ d_coeff u₀ i j)
    (htad₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let dt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j) :
    ∀ k ∈ S, 0 < (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
      (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv (sweStageEntropyLimiterCoeff g stencil d_coeff c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv))
      (adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump) u₀ k).1 :=
  heunStep_sweEntropyLimiterCoeff_height_pos_of_inv g stencil d_coeff mLump c b f_h f_hv
    hstencil_sub hstencil_symm hg
    (adaptiveCflDt_nonneg hne stencil hν0 (fun k hk ↦ (hm k hk).le)
      fun i hi j hj ↦ (hd₀ i hi j hj).le)
    hm hh₀ hd₀ hd₀_symm hrus₀ (adaptiveCflDt_cfl_lt hne stencil hν1 hm hD₀) htad₀ hd₁ hd₁_symm
    hrus₁
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₁ i hi j hj).le)
      hCflRatio₁)
    htad₁

/-- SSP3 Shu–Osher RK3 height nonnegativity for `sweEntropyLimitedRhs` at
`Δt = adaptiveCflDt ν S ...` (`ν = 0.67` in Section 5). -/
theorem shuOsherRK3_adaptiveCfl_sweEntropyLimited_height_nonneg [DecidableEq ι] (g ν : ℝ)
    (S : Finset ι) (hne : S.Nonempty) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    {u₀ : ι → ℝ × Euc[d]} (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hm : ∀ k ∈ S, 0 < mLump k)
    (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1)
    (hhv₁ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hCflRatio₁ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₁ i j ≤ d_coeff u₀ i j)
    (hβ₁ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₁ i j ∈ Set.Icc 0 1)
    (hhv₂ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ k ∈ S, (u₂ k).2 = (u₂ k).1 • v u₂ k)
    (hd₂ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hd₂_symm :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₂ i j = d_coeff u₂ j i)
    (hrus₂ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₂ k).1) (v u₂) i j ≤ d_coeff u₂ i j)
    (hCflRatio₂ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₂ i j ≤ d_coeff u₀ i j)
    (hβ₂ :
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₂ i j ∈ Set.Icc 0 1) :
    let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump
    let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
    (∀ s ≤ 3, ∀ k ∈ S,
      0 ≤ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s k).1) ∧
    (∀ k ∈ S, 0 ≤ (shuOsherRK3Tableau.stageOut L Δt u₀
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s) k).1) :=
  shuOsherRK3_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv β
    hstencil_sub hstencil_symm hg
    (adaptiveCflDt_nonneg hne stencil hν0 (fun k hk ↦ (hm k hk).le)
      fun i hi j hj ↦ (hd₀ i hi j hj).le)
    hm hh₀ hhv₀ hd₀ hd₀_symm hrus₀ (adaptiveCflDt_cfl hne stencil hν1 hm hD₀) hβ₀ hhv₁ hd₁
    hd₁_symm hrus₁
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₁ i hi j hj).le)
      hCflRatio₁)
    hβ₁ hhv₂ hd₂ hd₂_symm hrus₂
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₂ i hi j hj).le)
      hCflRatio₂)
    hβ₂

/-- Strictly wet SSP3 Shu–Osher RK3 height positivity for `sweStageEntropyLimiterCoeff` with
`v u k = (u k).1⁻¹ • (u k).2` at `Δt = adaptiveCflDt ν S ...` (`0 ≤ ν < 1`, e.g. `ν = 0.67`). -/
theorem shuOsherRK3_adaptiveCfl_sweEntropyLimiterCoeff_height_pos_of_inv [DecidableEq ι] (g ν : ℝ)
    (S : Finset ι) (hne : S.Nonempty) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    {u₀ : ι → ℝ × Euc[d]} (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hm : ∀ k ∈ S, 0 < mLump k)
    (hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hh₀ : ∀ k ∈ S, 0 < (u₀ k).1)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤ d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) * tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j)
    (hd₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hCflRatio₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₁ i j ≤ d_coeff u₀ i j)
    (htad₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j)
    (hd₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hd₂_symm :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₂ i j = d_coeff u₂ j i)
    (hrus₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₂ k).1) (v u₂) i j ≤ d_coeff u₂ i j)
    (hCflRatio₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, ν * d_coeff u₂ i j ≤ d_coeff u₀ i j)
    (htad₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₂ i j / 2) *
            tadmorEntropyP g (d_coeff u₂) c (fun k ↦ (u₂ k).1) b (fun k ↦ (u₂ k).2) (v u₂) i j ≤
          tadmorEntropyQ g (d_coeff u₂) c (fun k ↦ (u₂ k).1) b (fun k ↦ (u₂ k).2) (v u₂) i j) :
    let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
    let Δt := adaptiveCflDt ν S hne stencil (d_coeff u₀) mLump
    let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv)
    (∀ s ≤ 3, ∀ k ∈ S,
      0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s k).1) ∧
    (∀ k ∈ S, 0 < (shuOsherRK3Tableau.stageOut L Δt u₀
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s) k).1) :=
  shuOsherRK3_sweEntropyLimiterCoeff_height_pos_of_inv g stencil d_coeff mLump c b f_h f_hv
    hstencil_sub hstencil_symm hg
    (adaptiveCflDt_nonneg hne stencil hν0 (fun k hk ↦ (hm k hk).le)
      fun i hi j hj ↦ (hd₀ i hi j hj).le)
    hm hh₀ hd₀ hd₀_symm hrus₀ (adaptiveCflDt_cfl_lt hne stencil hν1 hm hD₀) htad₀ hd₁ hd₁_symm
    hrus₁
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₁ i hi j hj).le)
      hCflRatio₁)
    htad₁ hd₂ hd₂_symm hrus₂
    (adaptiveCflDt_stage_cfl hne stencil hm hD₀ (fun i hi j hj ↦ (hd₂ i hi j hj).le)
      hCflRatio₂)
    htad₂

private lemma norm_euc1_eq_abs (x : Euc[1]) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]

private lemma limitedMassFlux_fin2_eq_zero (d_coeff : Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → Fin 2 → Euc[1]) (h b : Fin 2 → ℝ) (hv : Fin 2 → Euc[1])
    (f_h : Fin 2 → Fin 2 → ℝ) {i j : Fin 2} (hd : 0 ≤ d_coeff i j)
    (hj : j ∈ (Finset.univ : Finset (Fin 2)).erase i) :
    limitedMassFlux (fun _ ↦ Finset.univ) d_coeff c h b hv f_h i j = 0 := by
  have hst : (Finset.univ : Finset (Fin 2)).erase i = {j} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hj (by decide) | decide
  have hstj : (Finset.univ : Finset (Fin 2)).erase j = {i} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hj (by decide) | decide
  have hbd := limitedMassFlux_bounds (fun _ ↦ Finset.univ) d_coeff c h b hv f_h hd hj
    (by rw [hstj]; exact Finset.mem_singleton_self i)
  have hmin : localHeightMin (fun _ ↦ Finset.univ) d_coeff c h b hv i =
      lowOrderHeightBarState d_coeff c h b hv i j := by
    simp [localHeightMin_apply, hst]
  have hmax : localHeightMax (fun _ ↦ Finset.univ) d_coeff c h b hv i =
      lowOrderHeightBarState d_coeff c h b hv i j := by
    simp [localHeightMax_apply, hst]
  rw [hmin, hmax, sub_self, mul_zero] at hbd
  linarith [hbd.1, hbd.2.1]

/-- Concrete sloped-bathymetry 2-node adaptive-CFL witness for SSP2 Heun applied to
`sweEntropyLimitedRhs` (`g = 9.81`, `ν = 0.5`, `v u k = (u k).1⁻¹ • (u k).2`,
`β = sweStageEntropyLimiterCoeff`). -/
theorem adaptiveCfl_heunStep_sweEntropyLimited_witness :
    let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) 1
    let S : Finset (Fin 2) := Finset.univ
    let stencil : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let m : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let mLump : Fin 2 → ℝ := fun _ ↦ 1
    let d_coeff : (Fin 2 → ℝ × Euc[1]) → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 30
    let c : Fin 2 → Fin 2 → Euc[1] := fun i j ↦ if i = j then 0 else if i = 0 then e₀ else -e₀
    let b : Fin 2 → ℝ := ![0, 0.2]
    let u₀ : Fin 2 → ℝ × Euc[1] := ![(2, 0), (1, 0)]
    let v : (Fin 2 → ℝ × Euc[1]) → Fin 2 → Euc[1] := fun u k ↦ (u k).1⁻¹ • (u k).2
    let f_h : (Fin 2 → ℝ × Euc[1]) → Fin 2 → Fin 2 → ℝ := fun u ↦
      rawMassFlux m (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (mLump k)⁻¹ *
        lowOrderMassRhs stencil (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) k)
        (fun k ↦ (u k).2)
    let f_hv : (Fin 2 → ℝ × Euc[1]) → Fin 2 → Fin 2 → Euc[1] := fun u ↦
      rawMomFlux m (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u)
        (fun k ↦ (mLump k)⁻¹ •
          lowOrderMomRhs 9.81 stencil (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2)
            (v u) k)
    let β := sweStageEntropyLimiterCoeff 9.81 stencil d_coeff c b v f_h f_hv
    let Δt := adaptiveCflDt 0.5 S Finset.univ_nonempty stencil (d_coeff u₀) mLump
    Δt = 1 / 120 ∧ ∀ k : Fin 2, 0 < (heunStep
      (sweEntropyLimitedRhs 9.81 stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ k).1 := by
  intro e₀ S stencil m mLump d_coeff c b u₀ v f_h f_hv β Δt
  have hD₀ : ∀ i ∈ S, 0 < ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j := fun i _ ↦ by
    fin_cases i <;> simp [stencil, d_coeff]
  have hsum60 : ∀ i : Fin 2, ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j = 60 := fun i ↦ by
    fin_cases i <;> simp [stencil, d_coeff] <;> norm_num
  have hdt : Δt = 1 / 120 := by
    dsimp only [Δt, adaptiveCflDt]
    have hterm : ∀ i : Fin 2,
        ((0.5 : ℝ) * mLump i) / ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j = 1 / 120 :=
      fun i ↦ by rw [hsum60 i]; norm_num [mLump]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hterm 0))
      (Finset.le_inf' _ _ fun i _ ↦ (hterm i).ge)
  have hnorm_e0 : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_c : ∀ i j, ‖c i j‖ ≤ 1 := fun i j ↦ by
    dsimp only [c]; split_ifs <;> simp [hnorm_e0]
  have hc01 : c 0 1 = e₀ := by simp [c]
  have hc10 : c 1 0 = -e₀ := by simp [c]
  have hh₀ : ∀ k ∈ S, 0 < (u₀ k).1 := fun k _ ↦ by fin_cases k <;> norm_num [u₀]
  have hhv₀ : ∀ k : Fin 2, (u₀ k).2 = 0 := fun k ↦ by fin_cases k <;> rfl
  have hv₀ : ∀ k : Fin 2, v u₀ k = 0 := fun k ↦ by simp [v, hhv₀ k]
  have hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff 9.81 c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤
        d_coeff u₀ i j := by
    intro i _ j _
    have hle : ∀ a b' : Fin 2, rusanovWaveSpeed 9.81 ((u₀ a).1) ((u₀ b').1)
        ((u₀ a).1⁻¹ • (u₀ a).2) ((u₀ b').1⁻¹ • (u₀ b').2) (c a b') * ‖c a b'‖ ≤ 30 := by
      intro a b'
      have hvw : ∀ x : Fin 2, (u₀ x).1⁻¹ • (u₀ x).2 = 0 := fun x ↦ by fin_cases x <;> simp [u₀]
      rw [hvw a, hvw b', rusanovWaveSpeed_apply]
      simp only [inner_zero_left, abs_zero, zero_add]
      have hs1 : Real.sqrt (9.81 * (u₀ a).1) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
        fin_cases a <;> norm_num [u₀]⟩
      have hs2 : Real.sqrt (9.81 * (u₀ b').1) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
        fin_cases b' <;> norm_num [u₀]⟩
      have hmx : max (Real.sqrt (9.81 * (u₀ a).1)) (Real.sqrt (9.81 * (u₀ b').1)) ≤ 5 :=
        max_le hs1 hs2
      exact (mul_le_mul hmx (hnorm_c a b') (norm_nonneg _) (by norm_num)).trans (by norm_num)
    rw [rusanovCoeff_apply]
    exact max_le (hle i j) (hle j i)
  have htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) * tadmorEntropyP 9.81 (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤
        tadmorEntropyQ 9.81 (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j := by
    intro i _ j _
    have hvw : ∀ x : Fin 2, (u₀ x).1⁻¹ • (u₀ x).2 = 0 := fun x ↦ by fin_cases x <;> simp [u₀]
    rw [tadmorEntropyP_apply, tadmorEntropyQ_apply,
      tadmorEntropyQ_of_alpha_eq_zero_of_eq 9.81 _ (b i) (b j)
        (by simp [hhv₀]) (by simp [hhv₀]) (c i j)
        (Or.inr (by rw [hvw i, hvw j]))]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num [d_coeff])
      (tadmorEntropyP_of_alpha_nonpos (by norm_num) _ (hh₀ i (Finset.mem_univ _)).le
        (hh₀ j (Finset.mem_univ _)).le (b i) (b j)
        (by simp [hhv₀]) (by simp [hhv₀]))
  let L := sweEntropyLimitedRhs 9.81 stencil d_coeff mLump c b v f_h f_hv β
  let u₁ := forwardEulerStep L Δt u₀
  have hsub : ∀ k ∈ S, stencil k ⊆ S := fun _ _ ↦ Finset.subset_univ _
  have hsymm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k := fun _ _ _ _ ↦ by
    simp [stencil]
  have hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1 :=
    sweStageEntropyLimiterCoeff_mem_Icc 9.81 stencil d_coeff c b v f_h f_hv hsub hsymm
      (fun _ _ _ _ ↦ rfl) (fun k hk ↦ by rw [hhv₀ k, hv₀ k, smul_zero]) htad₀
  have hα₀_01 : bathymetryLimiter (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
      0 1 = 1 := by
    have ha01 : alfHeightBarState (d_coeff u₀) c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).2) 0 1 =
        3 / 2 := by simp [alfHeightBarState_apply, u₀, hhv₀]; norm_num
    have ha10 : alfHeightBarState (d_coeff u₀) c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).2) 1 0 =
        3 / 2 := by simp [alfHeightBarState_apply, u₀, hhv₀]; norm_num
    rw [bathymetryLimiter_apply, ha10]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hα₀_10 : bathymetryLimiter (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
      1 0 = 1 := (bathymetryLimiter_symm _ _ _ _ _ _ _).symm.trans hα₀_01
  have hf_h₀_zero : ∀ i : Fin 2, ∀ j ∈ (stencil i).erase i,
      limitedMassFlux stencil (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
        (f_h u₀) i j = 0 := fun i j hj ↦
    limitedMassFlux_fin2_eq_zero (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
      (f_h u₀) (by norm_num [d_coeff]) hj
  have hu₁_h0 : (u₁ 0).1 = 9 / 5 := by
    have hm0 : lowOrderMassRhs stencil (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
        0 = -24 := by
      have her0 : (stencil 0).erase 0 = {1} := by decide
      rw [lowOrderMassRhs_apply, her0, Finset.sum_singleton, hα₀_01]
      simp only [u₀, b, hhv₀, sub_self, inner_zero_left, sub_zero, d_coeff]
      norm_num
    have hsum0 : ∑ j ∈ (stencil 0).erase 0, entropyLimitedMassFlux (β u₀)
        (limitedMassFlux stencil (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
          (f_h u₀)) 0 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [entropyLimitedMassFlux_apply, hf_h₀_zero 0 j hj, mul_zero]
    dsimp only [u₁, L]
    rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, sweEntropyLimitedRhs_apply]
    dsimp only
    rw [hdt, hm0, hsum0]
    norm_num [mLump, u₀]
  have hu₁_h1 : (u₁ 1).1 = 6 / 5 := by
    have hm1 : lowOrderMassRhs stencil (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
        1 = 24 := by
      have her1 : (stencil 1).erase 1 = {0} := by decide
      rw [lowOrderMassRhs_apply, her1, Finset.sum_singleton, hα₀_10]
      simp only [u₀, b, hhv₀, sub_self, inner_zero_left, sub_zero, d_coeff]
      norm_num
    have hsum1 : ∑ j ∈ (stencil 1).erase 1, entropyLimitedMassFlux (β u₀)
        (limitedMassFlux stencil (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2)
          (f_h u₀)) 1 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [entropyLimitedMassFlux_apply, hf_h₀_zero 1 j hj, mul_zero]
    dsimp only [u₁, L]
    rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, sweEntropyLimitedRhs_apply]
    dsimp only
    rw [hdt, hm1, hsum1]
    norm_num [mLump, u₀]
  have hmomBar01 : lowOrderMomBarState 9.81 (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
      (fun k ↦ (u₀ k).2) (v u₀) 0 1 = (0.1962 : ℝ) • e₀ := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hα₀_01, hc01]
    simp only [hhv₀, hv₀, add_zero, smul_zero, zero_sub, sweMomFlux_apply, inner_zero_left]
    simp only [u₀, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ext k; fin_cases k; simp [e₀]; norm_num
  have hmomBar10 : lowOrderMomBarState 9.81 (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
      (fun k ↦ (u₀ k).2) (v u₀) 1 0 = (0.1962 : ℝ) • e₀ := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hα₀_10, hc10]
    simp only [hhv₀, hv₀, add_zero, smul_zero, zero_sub, sweMomFlux_apply, inner_zero_left]
    simp only [u₀, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ext k; fin_cases k; simp [e₀]; norm_num
  have hbarH01 : lowOrderHeightBarState (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
      (fun k ↦ (u₀ k).2) 0 1 = 1.6 := by
    rw [lowOrderHeightBarState_apply, alfHeightBarState_apply, hα₀_01]
    simp only [hhv₀, sub_self, inner_zero_left, zero_div, sub_zero, u₀, b]
    norm_num
  have hbarH10 : lowOrderHeightBarState (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
      (fun k ↦ (u₀ k).2) 1 0 = 1.4 := by
    rw [lowOrderHeightBarState_apply, alfHeightBarState_apply, hα₀_10]
    simp only [hhv₀, sub_self, inner_zero_left, zero_div, sub_zero, u₀, b]
    norm_num
  have hvelBar01 : velocityBarState 9.81 (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
      (fun k ↦ (u₀ k).2) (v u₀) 0 1 = (0.1308 : ℝ) • e₀ := by
    rw [velocityBarState_apply, hmomBar01, hmomBar10, hbarH01, hbarH10, ← add_smul, smul_smul]
    congr 1; norm_num
  have hvelBar10 : velocityBarState 9.81 (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
      (fun k ↦ (u₀ k).2) (v u₀) 1 0 = (0.1308 : ℝ) • e₀ :=
    (velocityBarState_symm _ _ _ _ _ _ _ _ _).trans hvelBar01
  have hu₁_hv_bd : ∀ k : Fin 2, ‖(u₁ k).2‖ ≤ 0.11 := by
    intro k
    have hre : ∀ i : Fin 2, (u₁ i).2 =
        ∑ j ∈ (stencil i).erase i, (1 / 2 : ℝ) • entropyLimitedMomBarState 9.81 (d_coeff u₀) c
          (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2) (v u₀) (β u₀)
          (limitedMomFlux 9.81 (d_coeff u₀) c (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2) (v u₀)
            (localVelMin 9.81 stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2)
              (v u₀))
            (localVelMax 9.81 stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2)
              (v u₀))
            (limitedMassFlux stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2)
              (f_h u₀))
            (f_hv u₀)) i j := fun i ↦ by
      dsimp only [u₁, L, mLump]
      rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
        sweEntropyLimitedRhs_apply, sweStageLimitedMomFlux_apply]
      dsimp only
      rw [hhv₀ i, zero_add, smul_smul, inv_one, mul_one, hdt,
        entropyLimitedMomRhs_eq_sum_barState 9.81 stencil (d_coeff u₀) c _ b _ (v u₀) (β u₀) _ i
          (fun _ _ ↦ by norm_num [d_coeff]), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hhv₀ i, sub_zero, smul_smul]; congr 1; norm_num [d_coeff]
    have hnot01 : ¬ lowOrderHeightBarState (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
        (fun m ↦ (u₀ m).2) 0 1 ≤ 0 := by rw [hbarH01]; norm_num
    have hnot10 : ¬ lowOrderHeightBarState (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
        (fun m ↦ (u₀ m).2) 1 0 ≤ 0 := by rw [hbarH10]; norm_num
    have hbound_01 : ‖(u₁ 0).2‖ ≤ 0.11 := by
      have her0 : (stencil 0).erase 0 = {1} := by decide
      have hmom := entropyLimitedMomBarState_mem_velBounds 9.81 stencil (d_coeff u₀) c
        (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2) (v u₀) (β u₀)
        (limitedMassFlux stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2)
          (f_h u₀))
        (f_hv u₀) (i := 0) (j := 1) (by norm_num [d_coeff]) (by decide) (by decide)
        (by rw [hbarH01]; norm_num)
        (by rw [limitedLowOrderHeightBarState_apply, hf_h₀_zero 0 1 (by decide), hbarH01]; norm_num)
        (by rw [limitedLowOrderHeightBarState_apply, hf_h₀_zero 1 0 (by decide), hbarH10]; norm_num)
        (hβ₀ 0 (Finset.mem_univ _) 1 (by decide)) 0
      have hhlim : entropyLimitedHeightBarState (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
          (fun m ↦ (u₀ m).2) (β u₀) (limitedMassFlux stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1)
            b (fun m ↦ (u₀ m).2) (f_h u₀)) 0 1 = 1.6 := by
        rw [entropyLimitedHeightBarState_apply, hf_h₀_zero 0 1 (by decide), hbarH01]; norm_num
      have hmin0 : (localVelMin 9.81 stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
          (fun m ↦ (u₀ m).2) (v u₀) 0).ofLp 0 = (1.6 : ℝ)⁻¹ * 0.1962 := by
        rw [localVelMin_apply, WithLp.ofLp_toLp]; dsimp only
        split_ifs with hne
        · simp only [stencil, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
            Finset.inf'_singleton, hvelBar01, localVelElem_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot01), hbarH01, hmomBar01]
          simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_eq_same, mul_one]
          refine min_eq_right ?_; norm_num
        · exact absurd ⟨1, by decide⟩ hne
      have hmax0 : (localVelMax 9.81 stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
          (fun m ↦ (u₀ m).2) (v u₀) 0).ofLp 0 = 0.1308 := by
        rw [localVelMax_apply, WithLp.ofLp_toLp]; dsimp only
        split_ifs with hne
        · simp only [stencil, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
            Finset.sup'_singleton, hvelBar01, localVelElem_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot01), hbarH01, hmomBar01]
          simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_eq_same, mul_one]
          refine max_eq_left ?_; norm_num
        · exact absurd ⟨1, by decide⟩ hne
      rw [hhlim, hmin0, hmax0, show (1.6 : ℝ) * ((1.6 : ℝ)⁻¹ * 0.1962) = 0.1962 by
        norm_num, show (1.6 : ℝ) * 0.1308 = 0.20928 by norm_num] at hmom
      rw [norm_euc1_eq_abs, hre 0, her0, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul]
      rw [abs_le]; constructor <;> linarith [hmom.1, hmom.2]
    have hbound_10 : ‖(u₁ 1).2‖ ≤ 0.11 := by
      have her1 : (stencil 1).erase 1 = {0} := by decide
      have hmom := entropyLimitedMomBarState_mem_velBounds 9.81 stencil (d_coeff u₀) c
        (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2) (v u₀) (β u₀)
        (limitedMassFlux stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b (fun m ↦ (u₀ m).2)
          (f_h u₀))
        (f_hv u₀) (i := 1) (j := 0) (by norm_num [d_coeff]) (by decide) (by decide)
        (by rw [hbarH10]; norm_num)
        (by rw [limitedLowOrderHeightBarState_apply, hf_h₀_zero 1 0 (by decide), hbarH10]; norm_num)
        (by rw [limitedLowOrderHeightBarState_apply, hf_h₀_zero 0 1 (by decide), hbarH01]; norm_num)
        (hβ₀ 1 (Finset.mem_univ _) 0 (by decide)) 0
      have hhlim : entropyLimitedHeightBarState (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
          (fun m ↦ (u₀ m).2) (β u₀) (limitedMassFlux stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1)
            b (fun m ↦ (u₀ m).2) (f_h u₀)) 1 0 = 1.4 := by
        rw [entropyLimitedHeightBarState_apply, hf_h₀_zero 1 0 (by decide), hbarH10]; norm_num
      have hmin1 : (localVelMin 9.81 stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
          (fun m ↦ (u₀ m).2) (v u₀) 1).ofLp 0 = 0.1308 := by
        rw [localVelMin_apply, WithLp.ofLp_toLp]; dsimp only
        split_ifs with hne
        · simp only [stencil, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
            Finset.inf'_singleton, hvelBar10, localVelElem_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot10), hbarH10, hmomBar10]
          simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_eq_same, mul_one]
          refine min_eq_left ?_; norm_num
        · exact absurd ⟨0, by decide⟩ hne
      have hmax1 : (localVelMax 9.81 stencil (d_coeff u₀) c (fun m ↦ (u₀ m).1) b
          (fun m ↦ (u₀ m).2) (v u₀) 1).ofLp 0 = (1.4 : ℝ)⁻¹ * 0.1962 := by
        rw [localVelMax_apply, WithLp.ofLp_toLp]; dsimp only
        split_ifs with hne
        · simp only [stencil, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
            Finset.sup'_singleton, hvelBar10, localVelElem_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot10), hbarH10, hmomBar10]
          simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_eq_same, mul_one]
          refine max_eq_right ?_; norm_num
        · exact absurd ⟨0, by decide⟩ hne
      rw [hhlim, hmin1, hmax1, show (1.4 : ℝ) * 0.1308 = 0.18312 by norm_num,
        show (1.4 : ℝ) * ((1.4 : ℝ)⁻¹ * 0.1962) = 0.1962 by norm_num] at hmom
      rw [norm_euc1_eq_abs, hre 1, her1, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul]
      rw [abs_le]; constructor <;> linarith [hmom.1, hmom.2]
    fin_cases k <;> [exact hbound_01; exact hbound_10]
  have hu₁_h_ge : ∀ k : Fin 2, 6 / 5 ≤ (u₁ k).1 := fun k ↦ by
    fin_cases k <;> dsimp
    · rw [hu₁_h0]; norm_num
    · rw [hu₁_h1]
  have hu₁_h_le : ∀ k : Fin 2, (u₁ k).1 ≤ 9 / 5 := fun k ↦ by
    fin_cases k <;> dsimp
    · rw [hu₁_h0]
    · rw [hu₁_h1]; norm_num
  have hu₁_v_bd : ∀ k : Fin 2, ‖v u₁ k‖ ≤ 0.1 := fun k ↦ by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hu₁_h_ge k]))]
    have hinv : (u₁ k).1⁻¹ ≤ 5 / 6 := by
      rw [inv_le_comm₀ (by linarith [hu₁_h_ge k]) (by norm_num)]
      linarith [hu₁_h_ge k]
    exact (mul_le_mul hinv (hu₁_hv_bd k) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hrus₁ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff 9.81 c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j := by
    intro i _ j _
    have hle : ∀ a b' : Fin 2, rusanovWaveSpeed 9.81 ((u₁ a).1) ((u₁ b').1)
        (v u₁ a) (v u₁ b') (c a b') * ‖c a b'‖ ≤ 30 := fun a b' ↦ by
      have hterm : ∀ x : Fin 2,
          |⟪v u₁ x, (‖c a b'‖)⁻¹ • c a b'⟫| + Real.sqrt (9.81 * (u₁ x).1) ≤ 5.1 := fun x ↦ by
        have hin : |⟪v u₁ x, (‖c a b'‖)⁻¹ • c a b'⟫| ≤ 0.1 := by
          by_cases hc0 : c a b' = 0
          · simp [hc0]; norm_num
          · refine (abs_real_inner_le_norm _ _).trans ?_
            have hc1 : ‖(‖c a b'‖)⁻¹ • c a b'‖ = 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hc0)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
            rw [hc1, mul_one]; exact hu₁_v_bd x
        have hsq : Real.sqrt (9.81 * (u₁ x).1) ≤ 5 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hu₁_h_le x]⟩
        linarith
      rw [rusanovWaveSpeed_apply]
      exact (mul_le_mul (max_le (hterm a) (hterm b')) (hnorm_c a b') (norm_nonneg _)
        (by norm_num)).trans (by norm_num)
    rw [rusanovCoeff_apply]
    exact max_le (hle i j) (hle j i)
  have htad₁ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₁ i j / 2) *
          tadmorEntropyP 9.81 (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
        tadmorEntropyQ 9.81 (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j := by
    intro i hi j hj
    have hhv₁ : ∀ k : Fin 2, (u₁ k).2 = (u₁ k).1 • v u₁ k := fun k ↦ by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (by linarith [hu₁_h_ge k]), one_smul]
    have half_pos : ∀ a b' : Fin 2, a ≠ b' →
        1.4 ≤ alfHeightBarState (d_coeff u₁) c (fun k ↦ (u₁ k).1) (fun k ↦ (u₁ k).2) a b' := by
      intro a b' hab
      rw [alfHeightBarState_apply]
      have hhavg : (3 / 2 : ℝ) ≤ ((u₁ b').1 + (u₁ a).1) / 2 := by
        fin_cases a <;> fin_cases b' <;> first
          | exact absurd rfl hab
          | (dsimp; rw [hu₁_h0, hu₁_h1]; norm_num)
      have hsub_bd : ‖(u₁ b').2 - (u₁ a).2‖ ≤ 0.22 :=
        (norm_sub_le _ _).trans (by linarith [hu₁_hv_bd b', hu₁_hv_bd a])
      have hin : |⟪(u₁ b').2 - (u₁ a).2, c a b'⟫| ≤ 0.22 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hsub_bd (hnorm_c a b') (norm_nonneg _) (by norm_num)).trans (by norm_num))
      have hdiv : ⟪(u₁ b').2 - (u₁ a).2, c a b'⟫ / (2 * d_coeff u₁ a b') ≤ 0.1 := by
        have := (abs_le.mp hin).2
        rw [show (2 : ℝ) * d_coeff u₁ a b' = 60 by norm_num [d_coeff]]
        linarith
      linarith
    have hα₁ : bathymetryLimiter (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) i j =
        1 := by
      rw [bathymetryLimiter_apply]
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first
        | exact absurd hj (by decide)
        | (simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
           split_ifs <;> try linarith
           exact min_eq_left ((one_le_div (by norm_num)).mpr
             (by linarith [half_pos 1 0 (by decide)])))
    have hP_le : tadmorEntropyP 9.81 (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2)
        (v u₁) i j ≤ -1.5696 := by
      rw [tadmorEntropyP_apply, tadmorEntropyP_of_alpha_eq (hhv₁ i) (hhv₁ j), hα₁]
      have hjump : ((u₁ j).1 - (u₁ i).1 + 1 * (b j - b i)) ^ 2 = 0.16 := by
        fin_cases i <;> fin_cases j <;> dsimp <;>
          first | exact absurd hj (by decide) | (simp [hu₁_h0, hu₁_h1, b]; norm_num)
      have hkin : 0 ≤ ((u₁ i).1 + (u₁ j).1) / 2 * ‖v u₁ i - v u₁ j‖ ^ 2 :=
        mul_nonneg (by linarith [hu₁_h_ge i, hu₁_h_ge j]) (sq_nonneg _)
      rw [hjump]; linarith
    have hQ_ge : -16 ≤ tadmorEntropyQ 9.81 (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2)
        (v u₁) i j := by
      rw [tadmorEntropyQ_apply, tadmorEntropyQ_of_alpha_apply, hα₁]
      have hpot : ∀ x : Fin 2, ‖sweEntropyPotential 9.81 (u₁ x).1 (v u₁ x)‖ ≤ 2 := fun x ↦ by
        rw [sweEntropyPotential_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq1 : (u₁ x).1 ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := by
          rw [sq, sq]
          exact mul_le_mul (hu₁_h_le x) (hu₁_h_le x) (by linarith [hu₁_h_ge x]) (by norm_num)
        have hsq : (9.81 / 2 : ℝ) * (u₁ x).1 ^ 2 ≤ 20 := by linarith [hsq1]
        exact (mul_le_mul hsq (hu₁_v_bd x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
      have ht1 : -4 ≤ ⟪sweEntropyPotential 9.81 (u₁ j).1 (v u₁ j) -
          sweEntropyPotential 9.81 (u₁ i).1 (v u₁ i), c i j⟫ := by
        have hdiff : ‖sweEntropyPotential 9.81 (u₁ j).1 (v u₁ j) -
            sweEntropyPotential 9.81 (u₁ i).1 (v u₁ i)‖ ≤ 4 :=
          (norm_sub_le _ _).trans (by linarith [hpot j, hpot i])
        have h1 : |⟪sweEntropyPotential 9.81 (u₁ j).1 (v u₁ j) -
            sweEntropyPotential 9.81 (u₁ i).1 (v u₁ i), c i j⟫| ≤ 4 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hdiff (hnorm_c i j) (norm_nonneg _) (by norm_num)).trans
              (by norm_num))
        exact (abs_le.mp h1).1
      have ht2 : -4 ≤ 1 / 2 * ((sweEntropyVar 9.81 (u₁ i).1 0 (v u₁ i)).1 -
          (sweEntropyVar 9.81 (u₁ j).1 0 (v u₁ j)).1) * ⟪(u₁ j).2 + (u₁ i).2, c i j⟫ := by
        have hvdiff : |(sweEntropyVar 9.81 (u₁ i).1 0 (v u₁ i)).1 -
            (sweEntropyVar 9.81 (u₁ j).1 0 (v u₁ j)).1| ≤ 20 := by
          simp only [sweEntropyVar_apply, add_zero]
          have h1 : |9.81 * (u₁ i).1 - 9.81 * (u₁ j).1| ≤ 10 := by
            rw [abs_le]; constructor <;> linarith [hu₁_h_ge i, hu₁_h_le i, hu₁_h_ge j, hu₁_h_le j]
          have hvi2 : ‖v u₁ i‖ ^ 2 ≤ 0.01 := by
            rw [sq]
            exact (mul_le_mul (hu₁_v_bd i) (hu₁_v_bd i) (norm_nonneg _) (by norm_num)).trans
              (by norm_num)
          have hvj2 : ‖v u₁ j‖ ^ 2 ≤ 0.01 := by
            rw [sq]
            exact (mul_le_mul (hu₁_v_bd j) (hu₁_v_bd j) (norm_nonneg _) (by norm_num)).trans
              (by norm_num)
          have h2 : |1 / 2 * ‖v u₁ j‖ ^ 2 - 1 / 2 * ‖v u₁ i‖ ^ 2| ≤ 1 := by
            rw [abs_le]; constructor <;>
              linarith [hvi2, hvj2, sq_nonneg ‖v u₁ i‖, sq_nonneg ‖v u₁ j‖]
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have hsum_bd : ‖(u₁ j).2 + (u₁ i).2‖ ≤ 0.4 :=
          (norm_add_le _ _).trans (by linarith [hu₁_hv_bd j, hu₁_hv_bd i])
        have hin : |⟪(u₁ j).2 + (u₁ i).2, c i j⟫| ≤ 0.4 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hsum_bd (hnorm_c i j) (norm_nonneg _) (by norm_num)).trans (by norm_num))
        have hpr : |((sweEntropyVar 9.81 (u₁ i).1 0 (v u₁ i)).1 -
            (sweEntropyVar 9.81 (u₁ j).1 0 (v u₁ j)).1) * ⟪(u₁ j).2 + (u₁ i).2, c i j⟫| ≤ 8 := by
          rw [abs_mul]
          exact (mul_le_mul hvdiff hin (abs_nonneg _) (by norm_num)).trans (by norm_num)
        linarith [(abs_le.mp hpr).1]
      have ht3 : -4 ≤ 1 / 2 * ⟪(sweEntropyVar 9.81 (u₁ i).1 0 (v u₁ i)).2 -
          (sweEntropyVar 9.81 (u₁ j).1 0 (v u₁ j)).2,
          sweMomFlux 9.81 (u₁ j).1 (u₁ j).2 (c i j) +
            sweMomFlux 9.81 (u₁ i).1 (u₁ i).2 (c i j)⟫ := by
        have hmom : ∀ x : Fin 2, ‖sweMomFlux 9.81 (u₁ x).1 (u₁ x).2 (c i j)‖ ≤ 20 := fun x ↦ by
          rw [sweMomFlux_eq_of_eq_smul (hhv₁ x) (c i j)]
          have h1 : ‖((u₁ x).1 * ⟪v u₁ x, c i j⟫) • v u₁ x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs]
            have hin : |⟪v u₁ x, c i j⟫| ≤ 0.1 := (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul (hu₁_v_bd x) (hnorm_c i j) (norm_nonneg _)
                (by norm_num)).trans (by norm_num))
            have h2 : |(u₁ x).1 * ⟪v u₁ x, c i j⟫| ≤ 0.2 := by
              rw [abs_mul, abs_of_pos (by linarith [hu₁_h_ge x])]
              exact (mul_le_mul (hu₁_h_le x) hin (abs_nonneg _) (by norm_num)).trans
                (by norm_num)
            exact (mul_le_mul h2 (hu₁_v_bd x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
          have h2 : ‖(9.81 / 2 * (u₁ x).1 ^ 2) • c i j‖ ≤ 19 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hsq : (u₁ x).1 ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := by
              rw [sq, sq]
              exact mul_le_mul (hu₁_h_le x) (hu₁_h_le x)
                (by linarith [hu₁_h_ge x]) (by norm_num)
            have ha : 9.81 / 2 * (u₁ x).1 ^ 2 ≤ 19 := by linarith [hsq]
            exact (mul_le_mul ha (hnorm_c i j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
          exact (norm_add_le _ _).trans (by linarith [h1, h2])
        have hdv : ‖(sweEntropyVar 9.81 (u₁ i).1 0 (v u₁ i)).2 -
            (sweEntropyVar 9.81 (u₁ j).1 0 (v u₁ j)).2‖ ≤ 0.2 := by
          simp only [sweEntropyVar_apply]
          exact (norm_sub_le _ _).trans (by linarith [hu₁_v_bd i, hu₁_v_bd j])
        have hflx : ‖sweMomFlux 9.81 (u₁ j).1 (u₁ j).2 (c i j) +
            sweMomFlux 9.81 (u₁ i).1 (u₁ i).2 (c i j)‖ ≤ 40 :=
          (norm_add_le _ _).trans (by linarith [hmom j, hmom i])
        have hin : |⟪(sweEntropyVar 9.81 (u₁ i).1 0 (v u₁ i)).2 -
            (sweEntropyVar 9.81 (u₁ j).1 0 (v u₁ j)).2,
            sweMomFlux 9.81 (u₁ j).1 (u₁ j).2 (c i j) +
              sweMomFlux 9.81 (u₁ i).1 (u₁ i).2 (c i j)⟫| ≤ 8 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hdv hflx (norm_nonneg _) (by norm_num)).trans (by norm_num))
        linarith [(abs_le.mp hin).1]
      have ht4 : -4 ≤ 9.81 * ⟪(((u₁ i).1 + (u₁ j).1) / 2) • ((1 / 2 : ℝ) • (v u₁ i + v u₁ j)) -
          (1 / 2 : ℝ) • ((u₁ i).2 + (u₁ j).2), c i j⟫ * (1 * (b j - b i)) := by
        have hvec : ‖(((u₁ i).1 + (u₁ j).1) / 2) • ((1 / 2 : ℝ) • (v u₁ i + v u₁ j)) -
            (1 / 2 : ℝ) • ((u₁ i).2 + (u₁ j).2)‖ ≤ 0.4 := by
          have hsum1 : ‖v u₁ i + v u₁ j‖ ≤ 0.2 :=
            (norm_add_le _ _).trans (by linarith [hu₁_v_bd i, hu₁_v_bd j])
          have hsum2 : ‖(u₁ i).2 + (u₁ j).2‖ ≤ 0.22 :=
            (norm_add_le _ _).trans (by linarith [hu₁_hv_bd i, hu₁_hv_bd j])
          have hhavg : ((u₁ i).1 + (u₁ j).1) / 2 ≤ 2 := by linarith [hu₁_h_le i, hu₁_h_le j]
          have hhavg0 : 0 ≤ ((u₁ i).1 + (u₁ j).1) / 2 := by linarith [hu₁_h_ge i, hu₁_h_ge j]
          have hhalf : (1 / 2 : ℝ) * ‖v u₁ i + v u₁ j‖ ≤ 0.1 := by linarith [hsum1]
          have htA :
              ‖(((u₁ i).1 + (u₁ j).1) / 2) • ((1 / 2 : ℝ) • (v u₁ i + v u₁ j))‖ ≤ 0.2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hhavg0, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by norm_num)]
            exact (mul_le_mul hhavg hhalf (mul_nonneg (by norm_num) (norm_nonneg _))
              (by norm_num)).trans (by norm_num)
          have htB : ‖(1 / 2 : ℝ) • ((u₁ i).2 + (u₁ j).2)‖ ≤ 0.11 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
            linarith [hsum2]
          exact (norm_sub_le _ _).trans (by linarith [htA, htB])
        have hin : |⟪(((u₁ i).1 + (u₁ j).1) / 2) • ((1 / 2 : ℝ) • (v u₁ i + v u₁ j)) -
            (1 / 2 : ℝ) • ((u₁ i).2 + (u₁ j).2), c i j⟫| ≤ 0.4 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hvec (hnorm_c i j) (norm_nonneg _) (by norm_num)).trans (by norm_num))
        have hb : |1 * (b j - b i)| ≤ 0.2 := by
          fin_cases i <;> fin_cases j <;> simp [b] <;> norm_num
        have hpr : |9.81 * ⟪(((u₁ i).1 + (u₁ j).1) / 2) • ((1 / 2 : ℝ) • (v u₁ i + v u₁ j)) -
            (1 / 2 : ℝ) • ((u₁ i).2 + (u₁ j).2), c i j⟫ * (1 * (b j - b i))| ≤ 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hin (by norm_num)) hb (abs_nonneg _)
            (by norm_num)).trans (by norm_num)
        exact (abs_le.mp hpr).1
      linarith [ht1, ht2, ht3, ht4]
    have hmul : (d_coeff u₁ i j / 2) * tadmorEntropyP 9.81 (d_coeff u₁) c (fun k ↦ (u₁ k).1) b
        (fun k ↦ (u₁ k).2) (v u₁) i j ≤ -23 := by
      rw [show d_coeff u₁ i j / 2 = 15 by norm_num [d_coeff]]; linarith [hP_le]
    linarith [hmul, hQ_ge]
  exact ⟨hdt, fun k ↦ heunStep_adaptiveCfl_sweEntropyLimiterCoeff_height_pos_of_inv 9.81 0.5 S
    Finset.univ_nonempty stencil d_coeff mLump c b f_h f_hv hsub hsymm (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ ↦ by norm_num [mLump]) hD₀ hh₀ (fun _ _ _ _ ↦ by norm_num [d_coeff])
    (fun _ _ _ _ ↦ rfl) hrus₀ htad₀ (fun _ _ _ _ ↦ by norm_num [d_coeff]) (fun _ _ _ _ ↦ rfl)
    hrus₁ (fun _ _ _ _ ↦ by norm_num [d_coeff]) htad₁ k (Finset.mem_univ k)⟩

end AdaptiveCFL

end Papers.arxiv_2207_07261

end
