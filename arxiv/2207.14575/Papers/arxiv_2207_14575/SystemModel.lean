module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Bai, Hui-Ming Wang, Peng Liu, "Robust
   IRS-aided Secrecy Transmission with Location Optimization", arXiv:2207.14575 (v1),
   https://arxiv.org/abs/2207.14575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# IRS-Aided MISO Secrecy System Model, Rician Channels, and Rate Reformulations

This module formalizes Section II of Jiale Bai, Hui-Ming Wang, and Peng Liu, *Robust IRS-aided
Secrecy Transmission with Location Optimization* (`arXiv:2207.14575v1`):

* Planar geometry in `EuclideanSpace ℝ (Fin 2)` for Alice at the origin, the IRS deployment box
  $\Omega_I$, Bob, and Eve (or suspicious box $\Omega_E$), together with Euclidean distances and
  large-scale path loss $L_{IJ} = L_0 d_{IJ}^{-\rho_{IJ}}$.
* Uniform linear array (ULA) steering vectors $\boldsymbol{\alpha}_A(\varphi_{AI})$ and
  $\boldsymbol{\alpha}_I(\theta_{AI}), \boldsymbol{\alpha}_I(\varphi_{IJ})$ for half-wavelength
  spacing $d_a = d_r = \lambda_c / 2$, LoS channel matrices, and angle-domain Rician fading
  decompositions before and after IRS deployment.
* Equivalent cascaded channel identity $\mathbf{h}_{IJ}^H \boldsymbol{\Phi} \mathbf{H}_{AI}
  \mathbf{f} = \boldsymbol{\phi}^H \mathbf{G}_{AJ} \mathbf{f}$ with
  $\mathbf{G}_{AJ} = \mathrm{diag}(\mathbf{h}_{IJ}^*) \mathbf{H}_{AI}$ (resolving the entrywise
  conjugation convention in eq. (2)), outer-product rank-one matrices
  $\mathbf{F} = \mathbf{f}\mathbf{f}^H$ and $\mathbf{Q} = \boldsymbol{\phi}\boldsymbol{\phi}^H$,
  and the quadratic trace reformulation of the secrecy rate constraint.

## Main declarations

* `Papers.arxiv_2207_14575.planarPoint`, `Papers.arxiv_2207_14575.planarBox`,
  `Papers.arxiv_2207_14575.euclideanDist`, `Papers.arxiv_2207_14575.pathLoss`.
* `Papers.arxiv_2207_14575.cosAod`, `Papers.arxiv_2207_14575.ulaResponse`,
  `Papers.arxiv_2207_14575.losChannelAI`, `Papers.arxiv_2207_14575.losChannelIJ`.
* `Papers.arxiv_2207_14575.ricianChannelAI`, `Papers.arxiv_2207_14575.ricianChannelIJ`,
  `Papers.arxiv_2207_14575.detCascaded`, `Papers.arxiv_2207_14575.randCascaded`,
  `Papers.arxiv_2207_14575.smallRandCascaded`.
* `Papers.arxiv_2207_14575.cascadedChannel`,
  `Papers.arxiv_2207_14575.received_signal_eq_cascaded`,
  `Papers.arxiv_2207_14575.outerSelf`, `Papers.arxiv_2207_14575.norm_sq_cascaded_eq_re_trace`,
  `Papers.arxiv_2207_14575.achievableRate`, `Papers.arxiv_2207_14575.secrecyRate`,
  `Papers.arxiv_2207_14575.secrecyRate_ge_iff_trace`.

## Source correspondence

* `FINAL_VERSION.tex` (`arXiv:2207.14575v1`):
  * Section II.A (`FINAL_VERSION.tex`, lines 133–168, eq. (2)): `planarPoint`, `planarBox`,
    `cascadedChannel`, `received_signal_eq_cascaded`.
  * Section II.B (`FINAL_VERSION.tex`, lines 169–256, eqs. (3)–(4)): `euclideanDist`,
    `pathLoss`, `cosAod`, `ulaResponse`, `losChannelAI`, `losChannelIJ`, `ricianChannelAI`,
    `ricianChannelIJ`, `detCascaded`, `randCascaded`, `smallRandCascaded`.
  * Section II.C & Section III.B (`FINAL_VERSION.tex`, lines 262, 481, eqs. (5), (21)):
    `outerSelf`, `norm_sq_cascaded_eq_re_trace`, `achievableRate`, `secrecyRate`,
    `secrecyRate_ge_iff_trace`.

## Formalization Notes

* Equation (2) (`FINAL_VERSION.tex`, line 159) writes
  $\mathbf{h}_{IJ}^H \boldsymbol{\Phi} \mathbf{H}_{AI} \mathbf{f} = \boldsymbol{\phi}^H
  \mathrm{diag}(\mathbf{h}_{IJ}) \mathbf{H}_{AI} \mathbf{f}$ with
  $\boldsymbol{\phi} = (e^{j\theta_1}, \dots, e^{j\theta_M})^T$ and
  $\boldsymbol{\Phi} = \mathrm{diag}(\boldsymbol{\phi})$; because $(\boldsymbol{\phi}^H)_m =
  \phi_m^*$ while $(\mathbf{h}_{IJ}^H)_m = h_m^*$, the exact identity uses
  $\mathrm{diag}(\mathbf{h}_{IJ}^*)$ (formalized in `cascadedChannel` and
  `received_signal_eq_cascaded`).
-/

public section

open Complex Matrix Real Set
open scoped BigOperators ComplexConjugate ComplexOrder

namespace Papers.arxiv_2207_14575

/-! ### 1. Planar Geometry, Deployment Regions, and Large-Scale Path Loss -/

section Geometry

/-- Construct a planar coordinate `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `planarPoint`. -/
theorem planarPoint_def (x y : ℝ) : planarPoint x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp, grind =]
theorem planarPoint_ofLp_zero (x y : ℝ) : (planarPoint x y).ofLp 0 = x := by rfl

@[simp, grind =]
theorem planarPoint_ofLp_one (x y : ℝ) : (planarPoint x y).ofLp 1 = y := by rfl

/-- Closed rectangular region `[xMin, xMax] × [yMin, yMax]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarBox (xMin xMax yMin yMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ω | ω.ofLp 0 ∈ Icc xMin xMax ∧ ω.ofLp 1 ∈ Icc yMin yMax}

/-- Definitional unfolding of `planarBox`. -/
theorem planarBox_def (xMin xMax yMin yMax : ℝ) :
    planarBox xMin xMax yMin yMax =
      {ω | ω.ofLp 0 ∈ Icc xMin xMax ∧ ω.ofLp 1 ∈ Icc yMin yMax} := by rfl

theorem mem_planarBox_iff {xMin xMax yMin yMax : ℝ} {ω : EuclideanSpace ℝ (Fin 2)} :
    ω ∈ planarBox xMin xMax yMin yMax ↔
      ω.ofLp 0 ∈ Icc xMin xMax ∧ ω.ofLp 1 ∈ Icc yMin yMax := by rfl

/-- `planarBox` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_planarBox (xMin xMax yMin yMax : ℝ) :
    Convex ℝ (planarBox xMin xMax yMin yMax) := by
  intro u hu v hv a b ha hb hab
  simp only [mem_planarBox_iff, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hu hv ⊢
  exact ⟨convex_Icc xMin xMax hu.1 hv.1 ha hb hab, convex_Icc yMin yMax hu.2 hv.2 ha hb hab⟩

/-- `planarBox` is nonempty whenever `xMin ≤ xMax` and `yMin ≤ yMax`. -/
theorem nonempty_planarBox {xMin xMax yMin yMax : ℝ} (hx : xMin ≤ xMax) (hy : yMin ≤ yMax) :
    (planarBox xMin xMax yMin yMax).Nonempty :=
  ⟨planarPoint xMin yMin, ⟨left_mem_Icc.mpr hx, left_mem_Icc.mpr hy⟩⟩

/-- Euclidean distance `‖ω₁ - ω₂‖` between two planar locations. -/
noncomputable def euclideanDist (ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖ω₁ - ω₂‖

/-- Definitional unfolding of `euclideanDist`. -/
theorem euclideanDist_def (ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)) :
    euclideanDist ω₁ ω₂ = ‖ω₁ - ω₂‖ := by rfl

@[simp]
theorem euclideanDist_nonneg (ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ euclideanDist ω₁ ω₂ := norm_nonneg _

theorem euclideanDist_comm (ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)) :
    euclideanDist ω₁ ω₂ = euclideanDist ω₂ ω₁ := norm_sub_rev ω₁ ω₂

theorem euclideanDist_pos_of_ne {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)} (h : ω₁ ≠ ω₂) :
    0 < euclideanDist ω₁ ω₂ := norm_sub_pos_iff.mpr h

/-- Squared Euclidean distance expanded in planar coordinates. -/
theorem euclideanDist_sq_eq (ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)) :
    euclideanDist ω₁ ω₂ ^ 2 =
      (ω₁.ofLp 0 - ω₂.ofLp 0) ^ 2 + (ω₁.ofLp 1 - ω₂.ofLp 1) ^ 2 := by
  rw [euclideanDist_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Large-scale path-loss factor `L(d) = L₀ * d ^ (-ρ)` at distance `d` and exponent `ρ`. -/
noncomputable def pathLoss (L₀ d ρ : ℝ) : ℝ :=
  L₀ * d ^ (-ρ)

/-- Definitional unfolding of `pathLoss`. -/
theorem pathLoss_def (L₀ d ρ : ℝ) : pathLoss L₀ d ρ = L₀ * d ^ (-ρ) := by rfl

/-- Positivity of `pathLoss` for positive reference gain `L₀` and positive distance `d`. -/
theorem pathLoss_pos {L₀ d : ℝ} (hL₀ : 0 < L₀) (hd : 0 < d) (ρ : ℝ) :
    0 < pathLoss L₀ d ρ :=
  mul_pos hL₀ (Real.rpow_pos_of_pos hd (-ρ))

end Geometry

/-! ### 2. ULA Array Response Vectors and LoS Channel Matrices -/

section ArrayResponse

/-- Cosine of the angle of departure `(x_dst - x_src) / ‖ω_dst - ω_src‖` along the x-axis. -/
noncomputable def cosAod (ω_src ω_dst : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ω_dst.ofLp 0 - ω_src.ofLp 0) / ‖ω_dst - ω_src‖

/-- Definitional unfolding of `cosAod`. -/
theorem cosAod_def (ω_src ω_dst : EuclideanSpace ℝ (Fin 2)) :
    cosAod ω_src ω_dst = (ω_dst.ofLp 0 - ω_src.ofLp 0) / ‖ω_dst - ω_src‖ := by rfl

/-- `|cosAod ω_src ω_dst| ≤ 1` for distinct planar locations. -/
theorem abs_cosAod_le_one {ω_src ω_dst : EuclideanSpace ℝ (Fin 2)} (hne : ω_src ≠ ω_dst) :
    |cosAod ω_src ω_dst| ≤ 1 := by
  have hd : 0 < ‖ω_dst - ω_src‖ := norm_sub_pos_iff.mpr hne.symm
  rw [cosAod_def, abs_div, abs_of_pos hd, div_le_one hd]
  have h0 : |ω_dst.ofLp 0 - ω_src.ofLp 0| = ‖(ω_dst - ω_src).ofLp 0‖ := by
    simp [Real.norm_eq_abs]
  rw [h0]
  exact PiLp.norm_apply_le (ω_dst - ω_src) 0

/-- Cosine of `arccos (cosAod ω_src ω_dst)` recovers `cosAod ω_src ω_dst` for distinct nodes. -/
theorem cos_arccos_cosAod {ω_src ω_dst : EuclideanSpace ℝ (Fin 2)} (hne : ω_src ≠ ω_dst) :
    Real.cos (Real.arccos (cosAod ω_src ω_dst)) = cosAod ω_src ω_dst := by
  have h := abs_le.mp (abs_cosAod_le_one hne)
  exact Real.cos_arccos h.1 h.2

/-- Uniform linear array (ULA) steering vector with half-wavelength element spacing
`d = λ_c / 2` and cosine of effective angle `cosAngle`:
`k ↦ exp(-j * k * π * cosAngle)`. -/
noncomputable def ulaResponse (K : ℕ) (cosAngle : ℝ) : Fin K → ℂ :=
  fun k ↦ Complex.exp (-Complex.I * ((k : ℕ) : ℝ) * Real.pi * cosAngle)

/-- Definitional unfolding of `ulaResponse`. -/
theorem ulaResponse_def (K : ℕ) (cosAngle : ℝ) (k : Fin K) :
    ulaResponse K cosAngle k =
      Complex.exp (-Complex.I * ((k : ℕ) : ℝ) * Real.pi * cosAngle) := by rfl

/-- Every entry of `ulaResponse` has unit modulus. -/
@[simp]
theorem norm_ulaResponse_apply (K : ℕ) (cosAngle : ℝ) (k : Fin K) :
    ‖ulaResponse K cosAngle k‖ = 1 := by
  rw [ulaResponse_def]
  have harg : -Complex.I * ((k : ℕ) : ℝ) * Real.pi * (cosAngle : ℂ) =
      (((-((k : ℕ) : ℝ) * Real.pi * cosAngle) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The Hermitian inner product of `ulaResponse K c` with itself equals `K`. -/
@[simp]
theorem star_dotProduct_ulaResponse_self (K : ℕ) (cosAngle : ℝ) :
    star (ulaResponse K cosAngle) ⬝ᵥ ulaResponse K cosAngle = (K : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  have hterm : ∀ k : Fin K,
      starRingEnd ℂ (ulaResponse K cosAngle k) * ulaResponse K cosAngle k = 1 := fun k ↦ by
    rw [Complex.conj_mul', norm_ulaResponse_apply]
    norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The squared Euclidean norm of `ulaResponse K c` equals `K`. -/
theorem sum_norm_sq_ulaResponse (K : ℕ) (cosAngle : ℝ) :
    (∑ k : Fin K, ‖ulaResponse K cosAngle k‖ ^ 2) = (K : ℝ) := by
  simp [norm_ulaResponse_apply]

/-- Line-of-sight Alice-to-IRS channel matrix
`H_{AI}^{LoS} = α_I(θ_{AI}) α_A^H(φ_{AI})` with `θ_{AI} = π - φ_{AI}` (`cos θ_{AI} = -cos φ_{AI}`).
-/
noncomputable def losChannelAI (M N_t : ℕ) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin N_t) ℂ :=
  Matrix.of fun m n ↦
    ulaResponse M (-cosAod 0 ω_I) m * star (ulaResponse N_t (cosAod 0 ω_I) n)

/-- Definitional unfolding of `losChannelAI`. -/
theorem losChannelAI_def (M N_t : ℕ) (ω_I : EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N_t) :
    losChannelAI M N_t ω_I m n =
      ulaResponse M (-cosAod 0 ω_I) m * star (ulaResponse N_t (cosAod 0 ω_I) n) := by rfl

/-- Every entry of `losChannelAI` has unit modulus. -/
@[simp]
theorem norm_losChannelAI_apply (M N_t : ℕ) (ω_I : EuclideanSpace ℝ (Fin 2))
    (m : Fin M) (n : Fin N_t) :
    ‖losChannelAI M N_t ω_I m n‖ = 1 := by
  rw [losChannelAI_def, norm_mul, norm_star, norm_ulaResponse_apply, norm_ulaResponse_apply,
    mul_one]

/-- Line-of-sight IRS-to-user steering vector `h_{IJ}^{LoS} = α_I(φ_{IJ})`. -/
noncomputable def losChannelIJ (M : ℕ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  ulaResponse M (cosAod ω_I ω_J)

/-- Definitional unfolding of `losChannelIJ`. -/
theorem losChannelIJ_def (M : ℕ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    losChannelIJ M ω_I ω_J = ulaResponse M (cosAod ω_I ω_J) := by rfl

/-- Every entry of `losChannelIJ` has unit modulus. -/
@[simp]
theorem norm_losChannelIJ_apply (M : ℕ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    ‖losChannelIJ M ω_I ω_J m‖ = 1 :=
  norm_ulaResponse_apply M (cosAod ω_I ω_J) m

end ArrayResponse

/-! ### 3. Rician Fading Channels and Cascaded Channel Decompositions -/

section RicianChannels

/-- Deterministic LoS component `\overline{H}_{AI} = √(κ L_{AI} / (κ + 1)) H_{AI}^{LoS}`. -/
noncomputable def detChannelAI (M N_t : ℕ) (L_AI κ : ℝ) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin N_t) ℂ :=
  (√(κ * L_AI / (κ + 1)) : ℂ) • losChannelAI M N_t ω_I

/-- Definitional unfolding of `detChannelAI`. -/
theorem detChannelAI_def (M N_t : ℕ) (L_AI κ : ℝ) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    detChannelAI M N_t L_AI κ ω_I = (√(κ * L_AI / (κ + 1)) : ℂ) • losChannelAI M N_t ω_I := by rfl

/-- Random NLoS component `\widetilde{H}_{AI} = √(L_{AI} / (κ + 1)) H_{AI}^{NLoS}`. -/
noncomputable def randChannelAI {M N_t : ℕ} (L_AI κ : ℝ)
    (H_nlos : Matrix (Fin M) (Fin N_t) ℂ) : Matrix (Fin M) (Fin N_t) ℂ :=
  (√(L_AI / (κ + 1)) : ℂ) • H_nlos

/-- Definitional unfolding of `randChannelAI`. -/
theorem randChannelAI_def {M N_t : ℕ} (L_AI κ : ℝ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ) :
    randChannelAI L_AI κ H_nlos = (√(L_AI / (κ + 1)) : ℂ) • H_nlos := by rfl

/-- Full Rician Alice-to-IRS channel
`H_{AI} = √L_{AI} (√(κ / (κ + 1)) H_{AI}^{LoS} + √(1 / (κ + 1)) H_{AI}^{NLoS})`. -/
noncomputable def ricianChannelAI {M N_t : ℕ} (L_AI κ : ℝ)
    (H_nlos : Matrix (Fin M) (Fin N_t) ℂ) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin N_t) ℂ :=
  (√L_AI : ℂ) • ((√(κ / (κ + 1)) : ℂ) • losChannelAI M N_t ω_I +
    (√(1 / (κ + 1)) : ℂ) • H_nlos)

/-- Additive Rician splitting `H_{AI} = \overline{H}_{AI} + \widetilde{H}_{AI}`. -/
theorem ricianChannelAI_eq_det_add_rand {M N_t : ℕ} {L_AI : ℝ}
    (hL : 0 ≤ L_AI) (κ : ℝ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I : EuclideanSpace ℝ (Fin 2)) :
    ricianChannelAI L_AI κ H_nlos ω_I =
      detChannelAI M N_t L_AI κ ω_I + randChannelAI L_AI κ H_nlos := by
  have h1 : √L_AI * √(κ / (κ + 1)) = √(κ * L_AI / (κ + 1)) := by
    rw [← Real.sqrt_mul hL]
    congr 1
    ring
  have h2 : √L_AI * √(1 / (κ + 1)) = √(L_AI / (κ + 1)) := by
    rw [← Real.sqrt_mul hL]
    congr 1
    ring
  simp only [ricianChannelAI, detChannelAI, randChannelAI, smul_add, smul_smul]
  norm_cast
  rw [h1, h2]

/-- Deterministic LoS component `\overline{h}_{IJ} = √(κ L_{IJ} / (κ + 1)) h_{IJ}^{LoS}`. -/
noncomputable def detChannelIJ (M : ℕ) (L_IJ κ : ℝ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    Fin M → ℂ :=
  (√(κ * L_IJ / (κ + 1)) : ℂ) • losChannelIJ M ω_I ω_J

/-- Definitional unfolding of `detChannelIJ`. -/
theorem detChannelIJ_def (M : ℕ) (L_IJ κ : ℝ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    detChannelIJ M L_IJ κ ω_I ω_J = (√(κ * L_IJ / (κ + 1)) : ℂ) • losChannelIJ M ω_I ω_J := by rfl

/-- Random NLoS component `\widetilde{h}_{IJ} = √(L_{IJ} / (κ + 1)) h_{IJ}^{NLoS}`. -/
noncomputable def randChannelIJ {M : ℕ} (L_IJ κ : ℝ) (h_nlos : Fin M → ℂ) : Fin M → ℂ :=
  (√(L_IJ / (κ + 1)) : ℂ) • h_nlos

/-- Definitional unfolding of `randChannelIJ`. -/
theorem randChannelIJ_def {M : ℕ} (L_IJ κ : ℝ) (h_nlos : Fin M → ℂ) :
    randChannelIJ L_IJ κ h_nlos = (√(L_IJ / (κ + 1)) : ℂ) • h_nlos := by rfl

/-- Full Rician IRS-to-user channel
`h_{IJ} = √L_{IJ} (√(κ / (κ + 1)) h_{IJ}^{LoS} + √(1 / (κ + 1)) h_{IJ}^{NLoS})`. -/
noncomputable def ricianChannelIJ {M : ℕ} (L_IJ κ : ℝ) (h_nlos : Fin M → ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  (√L_IJ : ℂ) • ((√(κ / (κ + 1)) : ℂ) • losChannelIJ M ω_I ω_J +
    (√(1 / (κ + 1)) : ℂ) • h_nlos)

/-- Additive Rician splitting `h_{IJ} = \overline{h}_{IJ} + \widetilde{h}_{IJ}`. -/
theorem ricianChannelIJ_eq_det_add_rand {M : ℕ} {L_IJ : ℝ}
    (hL : 0 ≤ L_IJ) (κ : ℝ) (h_nlos : Fin M → ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    ricianChannelIJ L_IJ κ h_nlos ω_I ω_J =
      detChannelIJ M L_IJ κ ω_I ω_J + randChannelIJ L_IJ κ h_nlos := by
  have h1 : √L_IJ * √(κ / (κ + 1)) = √(κ * L_IJ / (κ + 1)) := by
    rw [← Real.sqrt_mul hL]
    congr 1
    ring
  have h2 : √L_IJ * √(1 / (κ + 1)) = √(L_IJ / (κ + 1)) := by
    rw [← Real.sqrt_mul hL]
    congr 1
    ring
  simp only [ricianChannelIJ, detChannelIJ, randChannelIJ, smul_add, smul_smul]
  norm_cast
  rw [h1, h2]

/-- Equivalent cascaded channel `G_{AJ} = diag(h_{IJ}^*) H_{AI}` so that
`h_{IJ}^H diag(ϕ^*) H_{AI} f = ϕ^H G_{AJ} f` and `h_{IJ}^H diag(ϕ) H_{AI} f = ϕ^T G_{AJ} f`. -/
noncomputable def cascadedChannel {M N_t : ℕ} (h_IJ : Fin M → ℂ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ) : Matrix (Fin M) (Fin N_t) ℂ :=
  Matrix.diagonal (star h_IJ) * H_AI

/-- Definitional unfolding of `cascadedChannel`. -/
theorem cascadedChannel_def {M N_t : ℕ} (h_IJ : Fin M → ℂ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ) :
    cascadedChannel h_IJ H_AI = Matrix.diagonal (star h_IJ) * H_AI := by rfl

/-- Exact equivalent cascaded channel identity:
`h_{IJ}^H diag(ϕ^*) H_{AI} f = ϕ^H (diag(h_{IJ}^*) H_{AI}) f`. -/
theorem received_signal_eq_cascaded {M N_t : ℕ} (h_IJ ϕ : Fin M → ℂ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ) (f : Fin N_t → ℂ) :
    star h_IJ ⬝ᵥ (Matrix.diagonal (star ϕ) *ᵥ (H_AI *ᵥ f)) =
      star ϕ ⬝ᵥ (cascadedChannel h_IJ H_AI *ᵥ f) := by
  rw [cascadedChannel_def, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Transpose form of the cascaded channel identity:
`h_{IJ}^H diag(ϕ) H_{AI} f = ϕ^T (diag(h_{IJ}^*) H_{AI}) f`. -/
theorem received_signal_eq_transpose_cascaded {M N_t : ℕ} (h_IJ ϕ : Fin M → ℂ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ) (f : Fin N_t → ℂ) :
    star h_IJ ⬝ᵥ (Matrix.diagonal ϕ *ᵥ (H_AI *ᵥ f)) =
      ϕ ⬝ᵥ (cascadedChannel h_IJ H_AI *ᵥ f) := by
  simpa only [star_star] using received_signal_eq_cascaded h_IJ (star ϕ) H_AI f

/-- Deterministic cascaded LoS channel
`\overline{G}_{AJ} = diag(\overline{h}_{IJ}^*) \overline{H}_{AI}`. -/
noncomputable def detCascaded (M N_t : ℕ) (L_AI L_IJ κ : ℝ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin M) (Fin N_t) ℂ :=
  Matrix.diagonal (star (detChannelIJ M L_IJ κ ω_I ω_J)) * detChannelAI M N_t L_AI κ ω_I

/-- Definitional unfolding of `detCascaded`. -/
theorem detCascaded_def (M N_t : ℕ) (L_AI L_IJ κ : ℝ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    detCascaded M N_t L_AI L_IJ κ ω_I ω_J =
      Matrix.diagonal (star (detChannelIJ M L_IJ κ ω_I ω_J)) * detChannelAI M N_t L_AI κ ω_I := by
  rfl

/-- First-order random cascaded channel
`\widetilde{G}_{AJ} = diag(\widetilde{h}_{IJ}^*) \overline{H}_{AI} +
diag(\overline{h}_{IJ}^*) \widetilde{H}_{AI}`. -/
noncomputable def randCascaded {M N_t : ℕ} (L_AI L_IJ κ : ℝ)
    (h_nlos : Fin M → ℂ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin M) (Fin N_t) ℂ :=
  Matrix.diagonal (star (randChannelIJ L_IJ κ h_nlos)) * detChannelAI M N_t L_AI κ ω_I +
    Matrix.diagonal (star (detChannelIJ M L_IJ κ ω_I ω_J)) * randChannelAI L_AI κ H_nlos

/-- Definitional unfolding of `randCascaded`. -/
theorem randCascaded_def {M N_t : ℕ} (L_AI L_IJ κ : ℝ)
    (h_nlos : Fin M → ℂ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    randCascaded L_AI L_IJ κ h_nlos H_nlos ω_I ω_J =
      Matrix.diagonal (star (randChannelIJ L_IJ κ h_nlos)) * detChannelAI M N_t L_AI κ ω_I +
        Matrix.diagonal (star (detChannelIJ M L_IJ κ ω_I ω_J)) *
          randChannelAI L_AI κ H_nlos := by
  rfl

/-- Normalized small-scale random cascaded channel
`\widetilde{G}_{AJ}^{small} = (√κ / (κ + 1)) (diag((h_{IJ}^{NLoS})^*) H_{AI}^{LoS} +
diag((h_{IJ}^{LoS})^*) H_{AI}^{NLoS})`. -/
noncomputable def smallRandCascaded {M N_t : ℕ} (κ : ℝ)
    (h_nlos : Fin M → ℂ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin M) (Fin N_t) ℂ :=
  (√κ / (κ + 1) : ℂ) •
    (Matrix.diagonal (star h_nlos) * losChannelAI M N_t ω_I +
      Matrix.diagonal (star (losChannelIJ M ω_I ω_J)) * H_nlos)

/-- Definitional unfolding of `smallRandCascaded`. -/
theorem smallRandCascaded_def {M N_t : ℕ} (κ : ℝ)
    (h_nlos : Fin M → ℂ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    smallRandCascaded κ h_nlos H_nlos ω_I ω_J =
      (√κ / (κ + 1) : ℂ) •
        (Matrix.diagonal (star h_nlos) * losChannelAI M N_t ω_I +
          Matrix.diagonal (star (losChannelIJ M ω_I ω_J)) * H_nlos) := by rfl

/-- Exact bilinear expansion of the full cascaded channel showing the second-order NLoS remainder.
-/
theorem cascadedChannel_rician_expansion {M N_t : ℕ} {L_AI L_IJ : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (κ : ℝ)
    (h_nlos : Fin M → ℂ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    cascadedChannel (ricianChannelIJ L_IJ κ h_nlos ω_I ω_J)
        (ricianChannelAI L_AI κ H_nlos ω_I) =
      detCascaded M N_t L_AI L_IJ κ ω_I ω_J +
        randCascaded L_AI L_IJ κ h_nlos H_nlos ω_I ω_J +
        Matrix.diagonal (star (randChannelIJ L_IJ κ h_nlos)) * randChannelAI L_AI κ H_nlos := by
  rw [ricianChannelIJ_eq_det_add_rand hL_IJ κ, ricianChannelAI_eq_det_add_rand hL_AI κ]
  ext m n
  simp only [cascadedChannel_def, detCascaded, randCascaded, Matrix.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Pi.add_apply, Pi.star_apply, star_add, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Scaling relation `\widetilde{G}_{AJ} = √(L_{AI} L_{IJ}) \widetilde{G}_{AJ}^{small}`. -/
theorem randCascaded_eq_sqrt_mul_smallRandCascaded {M N_t : ℕ} {L_AI L_IJ κ : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ)
    (h_nlos : Fin M → ℂ) (H_nlos : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    randCascaded L_AI L_IJ κ h_nlos H_nlos ω_I ω_J =
      (√(L_AI * L_IJ) : ℂ) • smallRandCascaded κ h_nlos H_nlos ω_I ω_J := by
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hc1 : √(L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) =
      √(L_AI * L_IJ) * (√κ / (κ + 1)) := by
    rw [Real.sqrt_div hL_IJ, Real.sqrt_div (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt hκ1.le, ← Real.sqrt_mul hL_IJ,
      show L_IJ * (κ * L_AI) = (L_AI * L_IJ) * κ by ring,
      Real.sqrt_mul (by positivity), mul_div_assoc]
  have hc2 : √(κ * L_IJ / (κ + 1)) * √(L_AI / (κ + 1)) =
      √(L_AI * L_IJ) * (√κ / (κ + 1)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div hL_AI, div_mul_div_comm,
      Real.mul_self_sqrt hκ1.le, ← Real.sqrt_mul (by positivity),
      show κ * L_IJ * L_AI = (L_AI * L_IJ) * κ by ring,
      Real.sqrt_mul (by positivity), mul_div_assoc]
  ext m n
  simp only [randCascaded, smallRandCascaded, detChannelIJ, randChannelIJ, detChannelAI,
    randChannelAI, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal]
  have hmul1 : (√(L_IJ / (κ + 1)) : ℂ) * starRingEnd ℂ (h_nlos m) *
        ((√(κ * L_AI / (κ + 1)) : ℂ) * losChannelAI M N_t ω_I m n) =
      ((√(L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) : ℝ) : ℂ) *
        (starRingEnd ℂ (h_nlos m) * losChannelAI M N_t ω_I m n) := by push_cast; ring
  have hmul2 : (√(κ * L_IJ / (κ + 1)) : ℂ) * starRingEnd ℂ (losChannelIJ M ω_I ω_J m) *
        ((√(L_AI / (κ + 1)) : ℂ) * H_nlos m n) =
      ((√(κ * L_IJ / (κ + 1)) * √(L_AI / (κ + 1)) : ℝ) : ℂ) *
        (starRingEnd ℂ (losChannelIJ M ω_I ω_J m) * H_nlos m n) := by push_cast; ring
  rw [hmul1, hmul2, hc1, hc2]
  push_cast
  ring

/-- Constant modulus `κ √(L_{AI} L_{IJ}) / (κ + 1)` of every entry of `\overline{G}_{AJ}`. -/
theorem norm_detCascaded_apply {M N_t : ℕ} {L_AI L_IJ κ : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N_t) :
    ‖detCascaded M N_t L_AI L_IJ κ ω_I ω_J m n‖ = κ * √(L_AI * L_IJ) / (κ + 1) := by
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  simp only [detCascaded, detChannelIJ, detChannelAI, Matrix.mul_apply, Matrix.diagonal_apply,
    Pi.star_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_losChannelIJ_apply, norm_losChannelAI_apply,
    mul_one]
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt hκ1.le, ← Real.sqrt_mul (by positivity),
    show κ * L_IJ * (κ * L_AI) = κ ^ 2 * (L_AI * L_IJ) by ring,
    Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]

end RicianChannels

/-! ### 4. Rank-One Outer Products, Achievable Rates, and Trace Reformulation -/

section RatesAndTraces

/-- Rank-one Hermitian outer product `v v^H` of a complex vector `v : Fin K → ℂ`. -/
def outerSelf {K : ℕ} (v : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

/-- Definitional unfolding of `outerSelf`. -/
theorem outerSelf_def {K : ℕ} (v : Fin K → ℂ) (i j : Fin K) :
    outerSelf v i j = v i * star (v j) := by rfl

/-- `outerSelf v` is Hermitian. -/
theorem isHermitian_outerSelf {K : ℕ} (v : Fin K → ℂ) :
    (outerSelf v).IsHermitian := by
  ext i j
  simp [outerSelf_def, mul_comm]

/-- `outerSelf v` is positive semidefinite. -/
theorem posSemidef_outerSelf {K : ℕ} (v : Fin K → ℂ) :
    (outerSelf v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_outerSelf v) fun x ↦ ?_
  have heq : star x ⬝ᵥ (outerSelf v *ᵥ x) =
      ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : star x ⬝ᵥ (outerSelf v *ᵥ x) = (star x ⬝ᵥ v) * star (star x ⬝ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, outerSelf_def, Pi.star_apply, star_sum, star_mul',
        star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, RCLike.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [heq]
  exact_mod_cast sq_nonneg ‖star x ⬝ᵥ v‖

/-- Trace of `outerSelf v` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem re_trace_outerSelf {K : ℕ} (v : Fin K → ℂ) :
    (outerSelf v).trace.re = ∑ i : Fin K, ‖v i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, outerSelf_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj']
  norm_cast

/-- Diagonal entries of `outerSelf ϕ` equal `1` when `∀ i, ‖ϕ i‖ = 1`. -/
theorem diag_outerSelf_eq_one {M : ℕ} {ϕ : Fin M → ℂ} (hϕ : ∀ i, ‖ϕ i‖ = 1) (i : Fin M) :
    outerSelf ϕ i i = 1 := by
  rw [outerSelf_def, RCLike.star_def, Complex.mul_conj', hϕ i]
  norm_num

/-- Quadratic trace identity `‖ϕ^H G f‖ ^ 2 = Re Tr(G (f f^H) G^H (ϕ ϕ^H))`. -/
theorem norm_sq_cascaded_eq_re_trace {M N_t : ℕ} (G : Matrix (Fin M) (Fin N_t) ℂ)
    (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    ‖star ϕ ⬝ᵥ (G *ᵥ f)‖ ^ 2 =
      ((G * outerSelf f * Gᴴ * outerSelf ϕ).trace).re := by
  have htr_outer : ∀ (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) (v : Fin K → ℂ),
      (A * outerSelf v).trace = star v ⬝ᵥ (A *ᵥ v) := fun K A v ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerSelf_def, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hmul_outer : ∀ (K : ℕ) (v w : Fin K → ℂ),
      outerSelf v *ᵥ w = (star v ⬝ᵥ w) • v := fun K v w ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, outerSelf_def, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htr : (G * outerSelf f * Gᴴ * outerSelf ϕ).trace =
      (star ϕ ⬝ᵥ (G *ᵥ f)) * star (star ϕ ⬝ᵥ (G *ᵥ f)) := by
    rw [htr_outer, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul_outer,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dotProduct]
  rw [htr, RCLike.star_def, Complex.mul_conj']
  norm_cast

/-- Achievable rate `C_J(ω_I, f, ϕ) = log₂(1 + |ϕ^H G_{AJ} f|^2 / σ^2)`. -/
noncomputable def achievableRate {M N_t : ℕ} (σ_sq : ℝ)
    (G : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) : ℝ :=
  Real.logb 2 (1 + ‖star ϕ ⬝ᵥ (G *ᵥ f)‖ ^ 2 / σ_sq)

/-- Definitional unfolding of `achievableRate`. -/
theorem achievableRate_def {M N_t : ℕ} (σ_sq : ℝ)
    (G : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    achievableRate σ_sq G ϕ f = Real.logb 2 (1 + ‖star ϕ ⬝ᵥ (G *ᵥ f)‖ ^ 2 / σ_sq) := by rfl

/-- Achievable secrecy rate `R_s = C_B - C_E`. -/
noncomputable def secrecyRate {M N_t : ℕ} (σ_sq : ℝ)
    (G_AB G_AE : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) : ℝ :=
  achievableRate σ_sq G_AB ϕ f - achievableRate σ_sq G_AE ϕ f

/-- Definitional unfolding of `secrecyRate`. -/
theorem secrecyRate_def {M N_t : ℕ} (σ_sq : ℝ)
    (G_AB G_AE : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    secrecyRate σ_sq G_AB G_AE ϕ f =
      achievableRate σ_sq G_AB ϕ f - achievableRate σ_sq G_AE ϕ f := by rfl

/-- Equivalent trace formulation of `R_s ≥ R`:
`C_B - C_E ≥ R ↔ Re Tr(G_{AE} F G_{AE}^H Q) ≤ 2^{-R} (σ^2 + Re Tr(G_{AB} F G_{AB}^H Q)) - σ^2`. -/
theorem secrecyRate_ge_iff_trace {M N_t : ℕ} {σ_sq R : ℝ} (hσ : 0 < σ_sq)
    (G_AB G_AE : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    R ≤ secrecyRate σ_sq G_AB G_AE ϕ f ↔
      ((G_AE * outerSelf f * G_AEᴴ * outerSelf ϕ).trace).re ≤
        (2 : ℝ) ^ (-R) *
          (σ_sq + ((G_AB * outerSelf f * G_ABᴴ * outerSelf ϕ).trace).re) - σ_sq := by
  have hb_pos : 0 < 1 + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2 / σ_sq := by positivity
  have he_pos : 0 < 1 + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2 / σ_sq := by positivity
  rw [secrecyRate_def, achievableRate_def, achievableRate_def,
    ← Real.logb_div hb_pos.ne' he_pos.ne',
    Real.le_logb_iff_rpow_le (by norm_num) (div_pos hb_pos he_pos),
    le_div_iff₀ he_pos, ← norm_sq_cascaded_eq_re_trace G_AE ϕ f,
    ← norm_sq_cascaded_eq_re_trace G_AB ϕ f]
  have hrpow : (2 : ℝ) ^ R * (2 : ℝ) ^ (-R) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos zero_lt_two R
  constructor
  · intro h
    have hmul : (2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2) ≤
        σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2 := by
      have h1 : (2 : ℝ) ^ R * (1 + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2 / σ_sq) * σ_sq ≤
          (1 + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2 / σ_sq) * σ_sq :=
        mul_le_mul_of_nonneg_right h hσ.le
      have heq1 : (2 : ℝ) ^ R * (1 + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2 / σ_sq) * σ_sq =
          (2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2) := by
        field_simp [hσ.ne']
      have heq2 : (1 + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2 / σ_sq) * σ_sq =
          σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2 := by
        field_simp [hσ.ne']
      linarith
    have h2 : (2 : ℝ) ^ (-R) * ((2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2)) ≤
        (2 : ℝ) ^ (-R) * (σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos zero_lt_two (-R)).le
    have hcancel : (2 : ℝ) ^ (-R) * ((2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2)) =
        σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2 := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-R)), hrpow, one_mul]
    linarith
  · intro h
    have h1 : σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2 ≤
        (2 : ℝ) ^ (-R) * (σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2) := by linarith
    have h2 : (2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2) ≤
        (2 : ℝ) ^ R * ((2 : ℝ) ^ (-R) * (σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 h2R.le
    rw [← mul_assoc, hrpow, one_mul] at h2
    have hdiv : (2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2) / σ_sq ≤
        (σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2) / σ_sq :=
      div_le_div_of_nonneg_right h2 hσ.le
    have heq1 : (2 : ℝ) ^ R * (σ_sq + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2) / σ_sq =
        (2 : ℝ) ^ R * (1 + ‖star ϕ ⬝ᵥ (G_AE *ᵥ f)‖ ^ 2 / σ_sq) := by
      field_simp [hσ.ne']
    have heq2 : (σ_sq + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2) / σ_sq =
        1 + ‖star ϕ ⬝ᵥ (G_AB *ᵥ f)‖ ^ 2 / σ_sq := by
      field_simp [hσ.ne']
    linarith

/-- Counterexample showing that the unconjugated form in eq. (2) (`ϕ^T diag(h) H f` and
`ϕ^H diag(h) H f`) differs from the Hermitian cascaded form `h^H diag(ϕ) H f` whenever `ϕ` and
`h` have non-real entries (such as unit-modulus IRS phase shifts `ϕ_m = e^{j θ_m}`). -/
theorem erratum_received_signal_unconjugated_phi_transpose :
    ∃ (ϕ h : Fin 1 → ℂ) (H : Matrix (Fin 1) (Fin 1) ℂ) (f : Fin 1 → ℂ),
      (∀ m, ‖ϕ m‖ = 1) ∧
      star h ⬝ᵥ ((Matrix.diagonal ϕ * H) *ᵥ f) ≠ ϕ ⬝ᵥ ((Matrix.diagonal h * H) *ᵥ f) := by
  refine ⟨![Complex.I], ![1 + Complex.I], 1, ![1], fun m ↦ ?_, ?_⟩
  · fin_cases m; simp
  · intro heq
    have hre := congrArg Complex.re heq
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal] at hre
    norm_num at hre

/-- Counterexample showing that the literal eq. (2) RHS `ϕ^H diag(h) H f` (without conjugating
`h`) differs from `h^H diag(ϕ) H f` even at `M = N_t = 1`. -/
theorem erratum_received_signal_unconjugated_phi_conjTranspose :
    ∃ (ϕ h : Fin 1 → ℂ) (H : Matrix (Fin 1) (Fin 1) ℂ) (f : Fin 1 → ℂ),
      (∀ m, ‖ϕ m‖ = 1) ∧
      star h ⬝ᵥ ((Matrix.diagonal ϕ * H) *ᵥ f) ≠
        star ϕ ⬝ᵥ ((Matrix.diagonal h * H) *ᵥ f) := by
  refine ⟨![Complex.I], ![1 + Complex.I], 1, ![1], fun m ↦ ?_, ?_⟩
  · fin_cases m; simp
  · intro heq
    have him := congrArg Complex.im heq
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal] at him
    norm_num at him

/-- Counterexample showing that for `M = 2`, the unconjugated form `ϕ^H diag(h) H f` in eq. (2)
can even differ in modulus from `h^H diag(ϕ) H f` (and hence alter achievable rates). -/
theorem erratum_received_signal_unconjugated_norm_ne :
    ∃ (ϕ h : Fin 2 → ℂ) (H : Matrix (Fin 2) (Fin 1) ℂ) (f : Fin 1 → ℂ),
      (∀ m, ‖ϕ m‖ = 1) ∧
      ‖star h ⬝ᵥ ((Matrix.diagonal ϕ * H) *ᵥ f)‖ ≠
        ‖star ϕ ⬝ᵥ ((Matrix.diagonal h * H) *ᵥ f)‖ := by
  refine ⟨![1, Complex.I], ![1, 1], Matrix.of ![![1], ![Complex.I]], ![1], fun m ↦ ?_, ?_⟩
  · fin_cases m <;> simp
  · intro heq
    have h0 : star ![1, (1 : ℂ)] ⬝ᵥ
        ((Matrix.diagonal ![1, Complex.I] * Matrix.of ![![1], ![Complex.I]]) *ᵥ ![1]) = 0 := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
    have h2 : star ![1, Complex.I] ⬝ᵥ
        ((Matrix.diagonal ![1, (1 : ℂ)] * Matrix.of ![![1], ![Complex.I]]) *ᵥ ![1]) = 2 := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
      ring
    rw [h0, h2, norm_zero, Complex.norm_ofNat] at heq
    norm_num at heq

end RatesAndTraces

end Papers.arxiv_2207_14575
