/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AlphaFairness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# System Model and $\alpha$-Fair Hybrid Precoding Problem Formulation

Formalization of Sections II and III of
Asil Koc and Tho Le-Ngoc, *Nature-Inspired Intelligent $\alpha$-Fair Hybrid Precoding in
Multiuser Massive Multiple-Input Multiple-Output Systems* (`arXiv:2207.08588v1`).

## Main declarations

- `Papers.arxiv_2207_08588.ulaPhaseVec`, `Papers.arxiv_2207_08588.phaseResponseVec`,
  `Papers.arxiv_2207_08588.steeringVec`: 3D URA phase response vector `\eqref{eq_phase_vector}`
  via Kronecker product (`Matrix.kronecker`) and constant-modulus unit-power steering vector
  `\eqref{eq_steering_vec}`.
- `Papers.arxiv_2207_08588.pathChannelVec`, `Papers.arxiv_2207_08588.channelMatrix`:
  multi-path 3D mmWave channel `\eqref{eq_h_k}`.
- `Papers.arxiv_2207_08588.effectiveChannelVec`, `Papers.arxiv_2207_08588.gramChannelMatrix`,
  `Papers.arxiv_2207_08588.precoderMatrix`, `Papers.arxiv_2207_08588.sinr`,
  `Papers.arxiv_2207_08588.ueRate`, `Papers.arxiv_2207_08588.sumRate`:
  effective baseband channel vectors, rank-1 matrices `A_k`, instantaneous SINR `\eqref{eq_SINR}`,
  UE rate `\eqref{eq_Rk}`, and sum-rate.
- `Papers.arxiv_2207_08588.transmitPower`,
  `Papers.arxiv_2207_08588.integral_norm_sq_signal_eq_transmitPower`,
  `Papers.arxiv_2207_08588.transmitPower_eq_sum_norm_sq_of_semiUnitary`:
  expectation identity for uncorrelated unit-variance data symbols and semi-unitary power
  simplification (`C_3`).
- `Papers.arxiv_2207_08588.hpAlphaFairObj`, `Papers.arxiv_2207_08588.IsFeasibleHP`,
  `Papers.arxiv_2207_08588.IsFeasibleBB`:
  `\alpha`-fairness hybrid precoding optimization problems `\eqref{eq_obj_1}` and
  `\eqref{eq_obj_2_BB}` using `Optimization.alphaFairnessObj`.

## Source correspondence

- `\label{eq_h_k}`: `pathChannelVec`, `channelMatrix`.
- `\label{eq_phase_vector}`: `ulaPhaseVec`, `phaseResponseVec`.
- `\label{eq_steering_vec}`: `steeringVec`.
- `\label{eq_SINR}`: `sinr`, `sinr_eq_norm_inner_sq`.
- `\label{eq_Rk}`: `ueRate`, `sumRate`.
- `\label{eq_alpha_fair}` & `\label{eq_obj_1}`: `hpAlphaFairObj`, `IsFeasibleHP`.
- `\label{eq_obj_2_BB}`: `IsFeasibleBB`.

## Formalization Notes

None in the definitions of Sections II–III (`\eqref{eq_h_k}`–`\eqref{eq_obj_1}`); in
Section II text (`L386`), the last index of `z_k` reads `z_{k_K}` instead of `z_{k_L}`, which
does not affect `\eqref{eq_h_k}` (`\sum_{l=1}^L`).
-/

public section

namespace Papers.arxiv_2207_08588

open Complex Matrix MeasureTheory Optimization
open scoped InnerProductSpace Kronecker

/-! ### Uniform rectangular array phase response and steering vectors -/

section URAVectors

/-- 1D uniform linear array phase response column vector
`[1, exp(-I * 2π d γ), ..., exp(-I * 2π d (N - 1) γ)]ᵀ`. -/
noncomputable def ulaPhaseVec (N : ℕ) (d γ : ℝ) : Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.of fun (m : Fin N) (_ : Fin 1) ↦
    Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γ : ℝ) : ℂ))

/-- Definitional unfolding of `ulaPhaseVec`. -/
theorem ulaPhaseVec_def (N : ℕ) (d γ : ℝ) :
    ulaPhaseVec N d γ =
      Matrix.of fun (m : Fin N) (_ : Fin 1) ↦
        Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γ : ℝ) : ℂ)) := by
  rw [ulaPhaseVec]

/-- Coordinate evaluation of `ulaPhaseVec`. -/
@[simp]
theorem ulaPhaseVec_apply (N : ℕ) (d γ : ℝ) (m : Fin N) (j : Fin 1) :
    ulaPhaseVec N d γ m j =
      Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γ : ℝ) : ℂ)) := by
  rw [ulaPhaseVec_def, Matrix.of_apply]

/-- URA 3D phase response vector `\bm{φ}(γ_x, γ_y) ∈ ℂ^(Mx * My)` (`\eqref{eq_phase_vector}`),
defined as the Kronecker product of the `x`-axis and `y`-axis ULA phase response vectors. -/
noncomputable def phaseResponseVec (Mx My : ℕ) (d γx γy : ℝ) : Fin (Mx * My) → ℂ :=
  fun idx ↦ (ulaPhaseVec Mx d γx ⊗ₖ ulaPhaseVec My d γy) (finProdFinEquiv.symm idx) (0, 0)

/-- Definitional unfolding of `phaseResponseVec`. -/
theorem phaseResponseVec_def (Mx My : ℕ) (d γx γy : ℝ) :
    phaseResponseVec Mx My d γx γy =
      fun idx ↦ (ulaPhaseVec Mx d γx ⊗ₖ ulaPhaseVec My d γy) (finProdFinEquiv.symm idx) (0, 0) := by
  funext idx
  rw [phaseResponseVec]

/-- Coordinate evaluation of `phaseResponseVec` at `finProdFinEquiv (m, n)`. -/
@[simp]
theorem phaseResponseVec_apply_pair (Mx My : ℕ) (d γx γy : ℝ) (m : Fin Mx) (n : Fin My) :
    phaseResponseVec Mx My d γx γy (finProdFinEquiv (m, n)) =
      Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ)) := by
  rw [phaseResponseVec_def]
  simp [Matrix.kroneckerMap_apply]

/-- Directional cosine coefficient `γ_x(θ, ψ) = sin θ * cos ψ` (`\eqref{eq_h_k}`). -/
noncomputable def dirCosX (θ ψ : ℝ) : ℝ := Real.sin θ * Real.cos ψ

/-- Directional cosine coefficient `γ_y(θ, ψ) = sin θ * sin ψ` (`\eqref{eq_h_k}`). -/
noncomputable def dirCosY (θ ψ : ℝ) : ℝ := Real.sin θ * Real.sin ψ

/-- Definitional unfolding of `dirCosX`. -/
theorem dirCosX_def (θ ψ : ℝ) : dirCosX θ ψ = Real.sin θ * Real.cos ψ := by rw [dirCosX]

/-- Definitional unfolding of `dirCosY`. -/
theorem dirCosY_def (θ ψ : ℝ) : dirCosY θ ψ = Real.sin θ * Real.sin ψ := by rw [dirCosY]

/-- Both directional cosine coefficients lie in `[-1, 1]`. -/
theorem dirCos_mem_Icc (θ ψ : ℝ) :
    dirCosX θ ψ ∈ Set.Icc (-1 : ℝ) 1 ∧ dirCosY θ ψ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx : |dirCosX θ ψ| ≤ 1 := by
    rw [dirCosX_def, abs_mul]
    calc |Real.sin θ| * |Real.cos ψ|
      _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one ψ)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hy : |dirCosY θ ψ| ≤ 1 := by
    rw [dirCosY_def, abs_mul]
    calc |Real.sin θ| * |Real.sin ψ|
      _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_sin_le_one ψ)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

/-- Analog RF steering vector `e(γ_x, γ_y) = M^(-1/2) φ*(γ_x, γ_y)` (`\eqref{eq_steering_vec}`). -/
noncomputable def steeringVec (Mx My : ℕ) (d γx γy : ℝ) : Fin (Mx * My) → ℂ :=
  ((Real.sqrt (Mx * My) : ℂ)⁻¹) • star (phaseResponseVec Mx My d γx γy)

/-- Definitional unfolding of `steeringVec`. -/
theorem steeringVec_def (Mx My : ℕ) (d γx γy : ℝ) :
    steeringVec Mx My d γx γy =
      ((Real.sqrt (Mx * My) : ℂ)⁻¹) • star (phaseResponseVec Mx My d γx γy) := by
  rw [steeringVec]

/-- Coordinate evaluation of `steeringVec` at `finProdFinEquiv (m, n)`. -/
@[simp]
theorem steeringVec_apply_pair (Mx My : ℕ) (d γx γy : ℝ) (m : Fin Mx) (n : Fin My) :
    steeringVec Mx My d γx γy (finProdFinEquiv (m, n)) =
      (Real.sqrt (Mx * My) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ))) := by
  rw [steeringVec_def, Pi.smul_apply, smul_eq_mul, Pi.star_apply, phaseResponseVec_apply_pair]
  simp only [star_mul, Complex.star_def]
  rw [← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  ring

end URAVectors

/-! ### Multi-path channel model, effective channels, SINR, and UE rates -/

section ChannelAndRates

/-- Multi-path geometry-based channel vector `h_k = ∑ l, τ_{k_l}^(-η) * z_{k_l} * φ(γ_x, γ_y)`
(`\eqref{eq_h_k}`). -/
noncomputable def pathChannelVec {L : ℕ} (Mx My : ℕ) (d η : ℝ)
    (τ : Fin L → ℝ) (z : Fin L → ℂ) (γx γy : Fin L → ℝ) : Fin (Mx * My) → ℂ :=
  ∑ l : Fin L, ((τ l ^ (-η) : ℝ) : ℂ) • (z l • phaseResponseVec Mx My d (γx l) (γy l))

/-- Definitional unfolding of `pathChannelVec`. -/
theorem pathChannelVec_def {L : ℕ} (Mx My : ℕ) (d η : ℝ)
    (τ : Fin L → ℝ) (z : Fin L → ℂ) (γx γy : Fin L → ℝ) :
    pathChannelVec Mx My d η τ z γx γy =
      ∑ l : Fin L, ((τ l ^ (-η) : ℝ) : ℂ) • (z l • phaseResponseVec Mx My d (γx l) (γy l)) := by
  rw [pathChannelVec]

/-- Factorization `h_k = Φ_kᵀ *ᵥ z̃_k` (`\eqref{eq_h_k}`) where row `l` of `Φ_k` is the phase
response vector of path `l` and `z̃_k l = τ_l^(-η) * z_l`. -/
theorem pathChannelVec_eq_transpose_mulVec {L : ℕ} (Mx My : ℕ) (d η : ℝ)
    (τ : Fin L → ℝ) (z : Fin L → ℂ) (γx γy : Fin L → ℝ) :
    pathChannelVec Mx My d η τ z γx γy =
      (Matrix.of (fun l : Fin L ↦ phaseResponseVec Mx My d (γx l) (γy l)))ᵀ *ᵥ
        (fun l : Fin L ↦ ((τ l ^ (-η) : ℝ) : ℂ) * z l) := by
  ext m
  simp only [pathChannelVec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Downlink channel matrix `H = [h_1, ..., h_K]ᵀ ∈ ℂ^(K × M)` with row `k` equal to `h k`. -/
def channelMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) : Matrix (Fin K) (Fin M) ℂ :=
  Matrix.of h

/-- Definitional unfolding of `channelMatrix`. -/
theorem channelMatrix_def {K M : ℕ} (h : Fin K → Fin M → ℂ) :
    channelMatrix h = Matrix.of h := by rw [channelMatrix]

@[simp]
theorem channelMatrix_apply {K M : ℕ} (h : Fin K → Fin M → ℂ) (k : Fin K) (m : Fin M) :
    channelMatrix h k m = h k m := by
  rw [channelMatrix_def, Matrix.of_apply]

/-- Digital BB precoder matrix `B = [b_1, ..., b_K] ∈ ℂ^(N_RF × K)`. -/
def precoderMatrix {N_RF K : ℕ} (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    Matrix (Fin N_RF) (Fin K) ℂ :=
  Matrix.of fun i k ↦ B k i

/-- Definitional unfolding of `precoderMatrix`. -/
theorem precoderMatrix_def {N_RF K : ℕ} (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    precoderMatrix B = Matrix.of fun i k ↦ B k i := by rw [precoderMatrix]

@[simp]
theorem precoderMatrix_apply {N_RF K : ℕ} (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (i : Fin N_RF) (k : Fin K) :
    precoderMatrix B i k = B k i := by
  rw [precoderMatrix_def, Matrix.of_apply]

/-- Effective channel vector `h̃_k = Fᴴ *ᵥ h_k* ∈ EuclideanSpace ℂ (Fin N_RF)`. -/
noncomputable def effectiveChannelVec {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) : EuclideanSpace ℂ (Fin N_RF) :=
  WithLp.toLp 2 (Fᴴ *ᵥ star hk)

/-- Definitional unfolding of `effectiveChannelVec`. -/
theorem effectiveChannelVec_def {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) :
    effectiveChannelVec F hk = WithLp.toLp 2 (Fᴴ *ᵥ star hk) := by
  rw [effectiveChannelVec]

@[simp]
theorem effectiveChannelVec_apply {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) (i : Fin N_RF) :
    effectiveChannelVec F hk i = (Fᴴ *ᵥ star hk) i := by
  rw [effectiveChannelVec_def]

/-- Rank-1 effective channel Gram matrix `A_k = Fᴴ h_k* h_kᵀ F` (used in Proposition 1). -/
noncomputable def gramChannelMatrix {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) : Matrix (Fin N_RF) (Fin N_RF) ℂ :=
  Matrix.vecMulVec (Fᴴ *ᵥ star hk) (star (Fᴴ *ᵥ star hk))

/-- Definitional unfolding of `gramChannelMatrix`. -/
theorem gramChannelMatrix_def {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) :
    gramChannelMatrix F hk = Matrix.vecMulVec (Fᴴ *ᵥ star hk) (star (Fᴴ *ᵥ star hk)) := by
  rw [gramChannelMatrix]

/-- Inner product identity `⟪effectiveChannelVec F hk, b⟫_ℂ = hk ⬝ᵥ (F *ᵥ b)` (`h_kᵀ F b`). -/
theorem inner_effectiveChannelVec_eq {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) (b : EuclideanSpace ℂ (Fin N_RF)) :
    ⟪effectiveChannelVec F hk, b⟫_ℂ = hk ⬝ᵥ (F *ᵥ WithLp.ofLp b) := by
  rw [effectiveChannelVec_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul, star_star]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `gramChannelMatrix F hk *ᵥ v = ⟪effectiveChannelVec F hk, v⟫_ℂ • effectiveChannelVec F hk`. -/
theorem gramChannelMatrix_mulVec_eq {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ)
    (v : EuclideanSpace ℂ (Fin N_RF)) :
    gramChannelMatrix F hk *ᵥ WithLp.ofLp v =
      WithLp.ofLp (⟪effectiveChannelVec F hk, v⟫_ℂ • effectiveChannelVec F hk) := by
  ext i
  rw [gramChannelMatrix_def, PiLp.smul_apply, smul_eq_mul, effectiveChannelVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, effectiveChannelVec_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Instantaneous SINR `\mathrm{SINR}_k(F, B)` at the `k`-th UE (`\eqref{eq_SINR}`). -/
noncomputable def sinr {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (k : Fin K) : ℝ :=
  ‖h k ⬝ᵥ (F *ᵥ WithLp.ofLp (B k))‖ ^ 2 /
    ((∑ u ∈ Finset.univ.erase k, ‖h k ⬝ᵥ (F *ᵥ WithLp.ofLp (B u))‖ ^ 2) + σSq)

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (k : Fin K) :
    sinr h F B σSq k =
      ‖h k ⬝ᵥ (F *ᵥ WithLp.ofLp (B k))‖ ^ 2 /
        ((∑ u ∈ Finset.univ.erase k, ‖h k ⬝ᵥ (F *ᵥ WithLp.ofLp (B u))‖ ^ 2) + σSq) := by
  rw [sinr]

/-- Reformulation of `sinr` in terms of `effectiveChannelVec F (h k)`. -/
theorem sinr_eq_norm_inner_sq {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (k : Fin K) :
    sinr h F B σSq k =
      ‖⟪effectiveChannelVec F (h k), B k⟫_ℂ‖ ^ 2 /
        ((∑ u ∈ Finset.univ.erase k, ‖⟪effectiveChannelVec F (h k), B u⟫_ℂ‖ ^ 2) + σSq) := by
  simp only [sinr_def, inner_effectiveChannelVec_eq]

/-- Nonnegativity of `sinr` whenever `0 ≤ σSq`. -/
theorem sinr_nonneg {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 ≤ σSq) (k : Fin K) :
    0 ≤ sinr h F B σSq k := by
  rw [sinr_def]
  exact div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ)

/-- Achievable rate `R_k(F, B) = \log_2(1 + \mathrm{SINR}_k(F, B))` (`\eqref{eq_Rk}`). -/
noncomputable def ueRate {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sinr h F B σSq k)

/-- Definitional unfolding of `ueRate`. -/
theorem ueRate_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (k : Fin K) :
    ueRate h F B σSq k = Real.logb 2 (1 + sinr h F B σSq k) := by
  rw [ueRate]

/-- Nonnegativity of `ueRate` whenever `0 ≤ σSq`. -/
theorem ueRate_nonneg {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 ≤ σSq) (k : Fin K) :
    0 ≤ ueRate h F B σSq k := by
  rw [ueRate_def]
  exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (sinr_nonneg h F B hσ k))

/-- Total sum-rate `R_{sum}(F, B) = \sum_{k=1}^K R_k(F, B)`. -/
noncomputable def sumRate {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) : ℝ :=
  ∑ k : Fin K, ueRate h F B σSq k

/-- Definitional unfolding of `sumRate`. -/
theorem sumRate_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) :
    sumRate h F B σSq = ∑ k : Fin K, ueRate h F B σSq k := by
  rw [sumRate]

end ChannelAndRates

/-! ### Transmit power identities and $\alpha$-fairness problem formulation -/

section PowerAndProblem

/-- Total allocated hybrid precoding transmit power `\sum_k b_kᴴ Fᴴ F b_k`. -/
noncomputable def transmitPower {M N_RF K : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ‖(F *ᵥ WithLp.ofLp (B k)) m‖ ^ 2

/-- Definitional unfolding of `transmitPower`. -/
theorem transmitPower_def {M N_RF K : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    transmitPower F B = ∑ k : Fin K, ∑ m : Fin M, ‖(F *ᵥ WithLp.ofLp (B k)) m‖ ^ 2 := by
  rw [transmitPower]

/-- Complex quadratic-form representation of `transmitPower`:
`(transmitPower F B : ℂ) = ∑ k, star (B k) ⬝ᵥ ((Fᴴ * F) *ᵥ B k)`. -/
theorem coe_transmitPower_eq_sum_quadratic {M N_RF K : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    (transmitPower F B : ℂ) =
      ∑ k : Fin K, star (WithLp.ofLp (B k)) ⬝ᵥ ((Fᴴ * F) *ᵥ WithLp.ofLp (B k)) := by
  rw [transmitPower_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum]
  have h1 : (∑ m : Fin M, ((‖(F *ᵥ WithLp.ofLp (B k)) m‖ ^ 2 : ℝ) : ℂ)) =
      star (F *ᵥ WithLp.ofLp (B k)) ⬝ᵥ (F *ᵥ WithLp.ofLp (B k)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

/-- Frobenius trace identity:
`(transmitPower F B : ℂ) = Matrix.trace ((F * precoderMatrix B) * (F * precoderMatrix B)ᴴ)`. -/
theorem coe_transmitPower_eq_trace {M N_RF K : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    (transmitPower F B : ℂ) =
      Matrix.trace ((F * precoderMatrix B) * (F * precoderMatrix B)ᴴ) := by
  rw [transmitPower_def, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    precoderMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul : (∑ x : Fin N_RF, F m x * B k x) = (F *ᵥ WithLp.ofLp (B k)) m := rfl
  rw [hmul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

private lemma norm_sq_mulVec_eq_re_triple_sum {M K : ℕ}
    (S : Matrix (Fin M) (Fin K) ℂ) (v : Fin K → ℂ) :
    ∑ m : Fin M, ‖(S *ᵥ v) m‖ ^ 2 =
      Complex.re (∑ m : Fin M, ∑ u : Fin K, ∑ v' : Fin K,
        (star (S m u) * S m v') * (star (v u) * v v')) := by
  have hsum_eq : (∑ m : Fin M, ((‖(S *ᵥ v) m‖ ^ 2 : ℝ) : ℂ)) =
      ∑ m : Fin M, ∑ u : Fin K, ∑ v' : Fin K,
        (star (S m u) * S m v') * (star (v u) * v v') := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [Matrix.mulVec, dotProduct]
    rw [starRingEnd_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [star_mul]
    ring
  have hre := congrArg Complex.re hsum_eq
  rw [Complex.re_sum] at hre
  simp_rw [Complex.ofReal_re] at hre
  exact hre

private lemma integrable_and_integral_finset_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} (s : Finset α) (f : α → Ω → ℂ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ ∧
      ∫ ω, ∑ a ∈ s, f a ω ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact ha_int.add hint_s
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int hint_s, heq_s]

private lemma integral_norm_sq_mulVec_of_orth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} (S : Matrix (Fin M) (Fin K) ℂ) (d : Fin K → Ω → ℂ)
    (hint : ∀ u v : Fin K, Integrable (fun ω ↦ star (d u ω) * d v ω) μ)
    (horth : ∀ u v : Fin K, ∫ ω, star (d u ω) * d v ω ∂μ = if u = v then 1 else 0) :
    ∫ ω, ∑ m : Fin M, ‖(S *ᵥ (fun k ↦ d k ω)) m‖ ^ 2 ∂μ =
      (∑ k : Fin K, ∑ m : Fin M, (star (S m k) * S m k)).re := by
  simp_rw [norm_sq_mulVec_eq_re_triple_sum S]
  have hint_all : ∀ (m : Fin M) (u v : Fin K),
      Integrable (fun ω ↦ (star (S m u) * S m v) * (star (d u ω) * d v ω)) μ :=
    fun m u v ↦ (hint u v).const_mul _
  have hint_v : ∀ m u, Integrable
      (fun ω ↦ ∑ v : Fin K, (star (S m u) * S m v) * (star (d u ω) * d v ω)) μ :=
    fun m u ↦ (integrable_and_integral_finset_sum Finset.univ _ fun v _ ↦ hint_all m u v).1
  have hint_uv : ∀ m, Integrable (fun ω ↦ ∑ u : Fin K, ∑ v : Fin K,
      (star (S m u) * S m v) * (star (d u ω) * d v ω)) μ :=
    fun m ↦ (integrable_and_integral_finset_sum Finset.univ _ fun u _ ↦ hint_v m u).1
  have hint_sum : Integrable (fun ω ↦ ∑ m : Fin M, ∑ u : Fin K, ∑ v : Fin K,
      (star (S m u) * S m v) * (star (d u ω) * d v ω)) μ :=
    (integrable_and_integral_finset_sum Finset.univ _ fun m _ ↦ hint_uv m).1
  change ∫ ω, Complex.reCLM (∑ m : Fin M, ∑ u : Fin K, ∑ v : Fin K,
    (star (S m u) * S m v) * (star (d u ω) * d v ω)) ∂μ = _
  rw [Complex.reCLM.integral_comp_comm hint_sum]
  change (∫ ω, ∑ m : Fin M, ∑ u : Fin K, ∑ v : Fin K,
      (star (S m u) * S m v) * (star (d u ω) * d v ω) ∂μ).re = _
  congr 1
  rw [(integrable_and_integral_finset_sum Finset.univ (fun m ω ↦ ∑ u : Fin K, ∑ v : Fin K,
    (star (S m u) * S m v) * (star (d u ω) * d v ω)) fun m _ ↦ hint_uv m).2]
  calc
    _ = ∑ m : Fin M, ∑ u : Fin K, ∑ v : Fin K,
          (star (S m u) * S m v) * ∫ ω, star (d u ω) * d v ω ∂μ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [(integrable_and_integral_finset_sum Finset.univ (fun u ω ↦ ∑ v : Fin K,
          (star (S m u) * S m v) * (star (d u ω) * d v ω)) fun u _ ↦ hint_v m u).2]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [(integrable_and_integral_finset_sum Finset.univ (fun v ω ↦
          (star (S m u) * S m v) * (star (d u ω) * d v ω)) fun v _ ↦ hint_all m u v).2]
        refine Finset.sum_congr rfl fun v _ ↦ integral_const_mul _ _
    _ = ∑ m : Fin M, ∑ k : Fin K, (star (S m k) * S m k) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
    _ = ∑ k : Fin K, ∑ m : Fin M, (star (S m k) * S m k) := Finset.sum_comm

/-- Probabilistic transmit-power identity: for uncorrelated unit-variance data symbols
`d_u : Ω → ℂ` with `∫ ω, conj (d u ω) * d v ω ∂μ = δ_{uv}`,
`∫ ω, ∑ m, ‖((F * precoderMatrix B) *ᵥ d · ω) m‖² ∂μ = transmitPower F B`. -/
theorem integral_norm_sq_signal_eq_transmitPower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N_RF K : ℕ} (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) (d : Fin K → Ω → ℂ)
    (hint : ∀ u v : Fin K, Integrable (fun ω ↦ star (d u ω) * d v ω) μ)
    (horth : ∀ u v : Fin K,
      ∫ ω, star (d u ω) * d v ω ∂μ = if u = v then 1 else 0) :
    ∫ ω, ∑ m : Fin M, ‖((F * precoderMatrix B) *ᵥ (fun k ↦ d k ω)) m‖ ^ 2 ∂μ =
      transmitPower F B := by
  rw [integral_norm_sq_mulVec_of_orth (F * precoderMatrix B) d hint horth, transmitPower_def]
  have hcol : ∀ (k : Fin K) (m : Fin M),
      star ((F * precoderMatrix B) m k) * (F * precoderMatrix B) m k =
        ((‖(F *ᵥ WithLp.ofLp (B k)) m‖ ^ 2 : ℝ) : ℂ) := by
    intro k m
    have hSkm : (F * precoderMatrix B) m k = (F *ᵥ WithLp.ofLp (B k)) m := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hSkm, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  simp_rw [hcol, Complex.re_sum, Complex.ofReal_re]

/-- When `Fᴴ * F = 1` (`semi-unitary`), `transmitPower F B = ∑ k, ‖B k‖ ^ 2`
(`C_3` in `\eqref{eq_obj_2_BB}`). -/
theorem transmitPower_eq_sum_norm_sq_of_semiUnitary {M N_RF K : ℕ}
    {F : Matrix (Fin M) (Fin N_RF) ℂ} (hF : Fᴴ * F = 1)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    transmitPower F B = ∑ k : Fin K, ‖B k‖ ^ 2 := by
  have hc := coe_transmitPower_eq_sum_quadratic F B
  simp_rw [hF, Matrix.one_mulVec] at hc
  have hsum : (∑ k : Fin K, star (WithLp.ofLp (B k)) ⬝ᵥ WithLp.ofLp (B k)) =
      ∑ k : Fin K, ((‖B k‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre := congrArg Complex.re (hc.trans hsum)
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

/-- `\alpha`-fairness hybrid precoding objective `\sum_k U_α(R_k(F, B))` (`\eqref{eq_obj_1}`)
built on `Optimization.alphaFairnessObj`. -/
noncomputable def hpAlphaFairObj {M N_RF K : ℕ} (α : ℝ) (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) : EReal :=
  alphaFairnessObj α (ueRate h F B σSq)

/-- Definitional unfolding of `hpAlphaFairObj`. -/
theorem hpAlphaFairObj_def {M N_RF K : ℕ} (α : ℝ) (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) :
    hpAlphaFairObj α h F B σSq = alphaFairnessObj α (ueRate h F B σSq) := by
  rw [hpAlphaFairObj]

/-- Constant-modulus constraint `C_5`: `‖F i j‖ = 1 / √M` for every entry `(i, j)`. -/
def IsConstantModulus {M N_RF : ℕ} (F : Matrix (Fin M) (Fin N_RF) ℂ) : Prop :=
  ∀ (i : Fin M) (j : Fin N_RF), ‖F i j‖ = (Real.sqrt M)⁻¹

/-- Definitional unfolding of `IsConstantModulus`. -/
theorem isConstantModulus_def {M N_RF : ℕ} (F : Matrix (Fin M) (Fin N_RF) ℂ) :
    IsConstantModulus F = (∀ (i : Fin M) (j : Fin N_RF), ‖F i j‖ = (Real.sqrt M)⁻¹) := by
  rw [IsConstantModulus]

/-- Feasibility predicate for the joint `\alpha`-fair hybrid precoding problem `\eqref{eq_obj_1}`:
transmit power `≤ P_T` (`C_3`) and constant-modulus RF matrix `F` (`C_5`). -/
def IsFeasibleHP {M N_RF K : ℕ} (P_T : ℝ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) : Prop :=
  transmitPower F B ≤ P_T ∧ IsConstantModulus F

/-- Equivalence for `IsFeasibleHP`. -/
theorem isFeasibleHP_iff {M N_RF K : ℕ} (P_T : ℝ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    IsFeasibleHP P_T F B ↔ transmitPower F B ≤ P_T ∧ IsConstantModulus F := by
  rw [IsFeasibleHP]

/-- Feasibility predicate for the digital BB subproblem `\eqref{eq_obj_2_BB}` with fixed RF
beamformer `F`, SINR targets `μ`, and power budget `P_T` (`C_2`, `C_3`, `C_4`). -/
def IsFeasibleBB {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq P_T : ℝ) (μ : Fin K → ℝ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) : Prop :=
  (∀ k : Fin K, μ k ≤ sinr h F B σSq k) ∧ ∑ k : Fin K, ‖B k‖ ^ 2 ≤ P_T

/-- Equivalence for `IsFeasibleBB`. -/
theorem isFeasibleBB_iff {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq P_T : ℝ) (μ : Fin K → ℝ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    IsFeasibleBB h F σSq P_T μ B ↔
      (∀ k : Fin K, μ k ≤ sinr h F B σSq k) ∧ ∑ k : Fin K, ‖B k‖ ^ 2 ≤ P_T := by
  rw [IsFeasibleBB]

end PowerAndProblem

end Papers.arxiv_2207_08588
