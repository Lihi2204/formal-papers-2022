module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01935.ParameterEstimation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 Angular Pairing, Subspace Estimators, and Channel Reconstruction

This module formalizes Section III.C (`sec:parameter pairing`, Eqs. `Mapping_matrix`–
`Estimation_Doppler`, Algorithm 3) of `arXiv:2208.01935v1`: L1 angular pairing uniqueness
(`optimalPairing_unique_eq_perm`), Doppler frequency recovery (`pairing_recovers_doppler`),
oracle-free subspace parameter and least-squares gain estimators, and the reconstructed channel
identity `reconstructedChannelMat_eq_channelMat_of_perm`.
-/

public section

open Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2208_01935

/-! ### Section 1: Algorithm 3 L1 Angular Pairing and Doppler Recovery -/

/-- L1 angular pairing distance `|θ₁ - θ₂| + |φ₁ - φ₂|` (Eq. `Pairing_matrix`, L1244). -/
@[expose] def anglePairCost (θ₁ φ₁ θ₂ φ₂ : ℝ) : ℝ :=
  |θ₁ - θ₂| + |φ₁ - φ₂|

/-- Definitional expansion of `anglePairCost`. -/
theorem anglePairCost_def (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    anglePairCost θ₁ φ₁ θ₂ φ₂ = |θ₁ - θ₂| + |φ₁ - φ₂| :=
  rfl

/-- Optimality predicate for an assignment `σ : Fin P → Fin P` minimizing the L1 angular distance
between each candidate angle pair `(θ_ω p, φ_ω p)` and reference pair `(θ (σ p), φ (σ p))`
(Eq. `Pairing_matrix`, L1244). -/
@[expose] def IsOptimalPairing {P : ℕ} (θ φ θ_ω φ_ω : Fin P → ℝ) (σ : Fin P → Fin P) : Prop :=
  ∀ p q : Fin P,
    anglePairCost (θ_ω p) (φ_ω p) (θ (σ p)) (φ (σ p)) ≤
      anglePairCost (θ_ω p) (φ_ω p) (θ q) (φ q)

/-- Existence of an optimal L1 angular pairing for any finite set of angle pairs. -/
theorem exists_optimalPairing {P : ℕ} (θ φ θ_ω φ_ω : Fin P → ℝ) :
    ∃ σ : Fin P → Fin P, IsOptimalPairing θ φ θ_ω φ_ω σ := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact ⟨fun p ↦ p, fun p _ ↦ False.elim (Nat.not_lt_zero _ p.isLt)⟩
  · have hmem : ∀ p : Fin P, ∃ q ∈ (Finset.univ : Finset (Fin P)),
        ∀ r ∈ (Finset.univ : Finset (Fin P)),
          anglePairCost (θ_ω p) (φ_ω p) (θ q) (φ q) ≤
            anglePairCost (θ_ω p) (φ_ω p) (θ r) (φ r) := fun p ↦
      Finset.exists_min_image Finset.univ (fun q ↦ anglePairCost (θ_ω p) (φ_ω p) (θ q) (φ q))
        ⟨⟨0, hP⟩, Finset.mem_univ _⟩
    exact ⟨fun p ↦ (hmem p).choose, fun p q ↦ (hmem p).choose_spec.2 q (Finset.mem_univ q)⟩

/-- Pairing permutation matrix `[s_{pair, 1}, ..., s_{pair, P}]` whose `(i, p)` entry is `1` when
`i = σ p` and `0` otherwise (Eq. `Mapping_matrix`, L1239). -/
@[expose] def pairingMatrix {P : ℕ} (σ : Fin P → Fin P) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i p ↦ if i = σ p then 1 else 0

/-- Entrywise evaluation of `pairingMatrix`. -/
@[simp, grind =]
theorem pairingMatrix_apply {P : ℕ} (σ : Fin P → Fin P) (i p : Fin P) :
    pairingMatrix σ i p = if i = σ p then 1 else 0 :=
  rfl

/-- Uniqueness of optimal angular pairing (Algorithm 3): when `(θ, φ)` has pairwise distinct
pairs and `(θ_ω, φ_ω) = (θ ∘ π, φ ∘ π)` for a permutation `π`, every optimal pairing `σ`
coincides identically with `π`. -/
theorem optimalPairing_unique_eq_perm {P : ℕ} {θ φ θ_ω φ_ω : Fin P → ℝ}
    (hdistinct : Function.Injective fun p ↦ (θ p, φ p))
    (π : Equiv.Perm (Fin P))
    (hmatch : ∀ p : Fin P, θ_ω p = θ (π p) ∧ φ_ω p = φ (π p))
    {σ : Fin P → Fin P} (hopt : IsOptimalPairing θ φ θ_ω φ_ω σ) :
    σ = π := by
  ext p
  have hle := hopt p (π p)
  rw [anglePairCost_def, anglePairCost_def, (hmatch p).1, (hmatch p).2, sub_self, sub_self,
    abs_zero, add_zero] at hle
  have h1 : 0 ≤ |θ (π p) - θ (σ p)| := abs_nonneg _
  have h2 : 0 ≤ |φ (π p) - φ (σ p)| := abs_nonneg _
  have hθ0 : |θ (π p) - θ (σ p)| = 0 := by linarith
  have hφ0 : |φ (π p) - φ (σ p)| = 0 := by linarith
  exact congrArg Fin.val
    (hdistinct (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hθ0)).symm
      (sub_eq_zero.mp (abs_eq_zero.mp hφ0)).symm))

/-- Doppler frequency recovery via `ω̂ = [s_{pair, 1}, ..., s_{pair, P}] ω̂_τ + f_1 k̂_τ`
(Eq. `Estimation_Doppler`, L1256). -/
theorem pairing_recovers_doppler {P : ℕ} (π : Equiv.Perm (Fin P))
    (ω ω_τ k_τ : Fin P → ℝ) (f₁ : ℝ)
    (hω_τ : ∀ p : Fin P, ω_τ p = ω (π p) - f₁ * k_τ (π p)) :
    (pairingMatrix π *ᵥ ω_τ) + f₁ • k_τ = ω := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    pairingMatrix_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · simp [hω_τ (π.symm i)]
  · intro p _ hp
    have hne : i ≠ π p := fun h ↦ hp (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 2: Oracle-Free Subspace Estimators and Channel Reconstruction -/

/-- Estimated path delays extracted from `W⁻¹ * Ψ_τ * W` using any diagonalizer `W`. -/
@[expose] noncomputable def estSubspaceDelay {L R K P : ℕ} (arr : WidebandMimoArray)
    (W : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) : Fin P → ℝ :=
  fun p ↦ estDelay arr.subcarrierSpacing ((W⁻¹ * psiDelay L R K U_s * W) p p).re

/-- Definitional expansion of `estSubspaceDelay`. -/
theorem estSubspaceDelay_def {L R K P : ℕ} (arr : WidebandMimoArray)
    (W : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) :
    estSubspaceDelay arr W U_s =
      fun p ↦ estDelay arr.subcarrierSpacing ((W⁻¹ * psiDelay L R K U_s * W) p p).re :=
  rfl

/-- Estimated EOD angles extracted from `W⁻¹ * Ψ_θ * W` using any diagonalizer `W`. -/
@[expose] noncomputable def estSubspaceEod {L R K P : ℕ} (arr : WidebandMimoArray)
    (W : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) : Fin P → ℝ :=
  fun p ↦ estEod arr.wavelength arr.vertSpacing ((W⁻¹ * psiVert L R K U_s * W) p p).re

/-- Definitional expansion of `estSubspaceEod`. -/
theorem estSubspaceEod_def {L R K P : ℕ} (arr : WidebandMimoArray)
    (W : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) :
    estSubspaceEod arr W U_s =
      fun p ↦ estEod arr.wavelength arr.vertSpacing ((W⁻¹ * psiVert L R K U_s * W) p p).re :=
  rfl

/-- Estimated AOD angles extracted from `W⁻¹ * Ψ_φ * W` and `W⁻¹ * Ψ_θ * W`. -/
@[expose] noncomputable def estSubspaceAod {L R K P : ℕ} (arr : WidebandMimoArray)
    (W : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) : Fin P → ℝ :=
  fun p ↦ estAod arr.wavelength arr.horizSpacing arr.vertSpacing
    ((W⁻¹ * psiHoriz L R K U_s * W) p p).re ((W⁻¹ * psiVert L R K U_s * W) p p).re

/-- Definitional expansion of `estSubspaceAod`. -/
theorem estSubspaceAod_def {L R K P : ℕ} (arr : WidebandMimoArray)
    (W : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) :
    estSubspaceAod arr W U_s =
      fun p ↦ estAod arr.wavelength arr.horizSpacing arr.vertSpacing
        ((W⁻¹ * psiHoriz L R K U_s * W) p p).re ((W⁻¹ * psiVert L R K U_s * W) p p).re :=
  rfl

/-- Estimated effective Doppler shifts extracted from `W_ω⁻¹ * Ψ_{ω_τ} * W_ω`. -/
@[expose] noncomputable def estSubspaceDoppler {L R Q P : ℕ} (arr : WidebandMimoArray)
    (W_ω : Matrix (Fin P) (Fin P) ℂ) (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) : Fin P → ℝ :=
  fun p ↦ estDopplerShift arr.samplePeriod ((W_ω⁻¹ * psiDoppler L R Q U_ωs * W_ω) p p).re

/-- Definitional expansion of `estSubspaceDoppler`. -/
theorem estSubspaceDoppler_def {L R Q P : ℕ} (arr : WidebandMimoArray)
    (W_ω : Matrix (Fin P) (Fin P) ℂ) (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) :
    estSubspaceDoppler arr W_ω U_ωs =
      fun p ↦ estDopplerShift arr.samplePeriod ((W_ω⁻¹ * psiDoppler L R Q U_ωs * W_ω) p p).re :=
  rfl

/-- Steering matrix `Â_u^{tx}(θ̂, φ̂)` constructed solely from estimated EOD/AOD angles. -/
@[expose] noncomputable def estSteeringMatrix {P : ℕ} (arr : WidebandMimoArray)
    (θ_hat φ_hat : Fin P → ℝ) :
    Matrix (Fin arr.numHoriz × Fin arr.numVert) (Fin P) ℂ :=
  Matrix.of fun s p ↦
    Complex.exp (Complex.I * (2 * Real.pi *
      (arr.horizSpacing * Real.cos (θ_hat p) * Real.sin (φ_hat p)) / arr.wavelength : ℝ)) ^
        (s.1 : ℕ) *
    Complex.exp (Complex.I * (2 * Real.pi *
      (arr.vertSpacing * Real.sin (θ_hat p)) / arr.wavelength : ℝ)) ^ (s.2 : ℕ)

/-- Entrywise evaluation of `estSteeringMatrix`. -/
@[simp, grind =]
theorem estSteeringMatrix_apply {P : ℕ} (arr : WidebandMimoArray)
    (θ_hat φ_hat : Fin P → ℝ) (s : Fin arr.numHoriz × Fin arr.numVert) (p : Fin P) :
    estSteeringMatrix arr θ_hat φ_hat s p =
      Complex.exp (Complex.I * (2 * Real.pi *
        (arr.horizSpacing * Real.cos (θ_hat p) * Real.sin (φ_hat p)) / arr.wavelength : ℝ)) ^
          (s.1 : ℕ) *
      Complex.exp (Complex.I * (2 * Real.pi *
        (arr.vertSpacing * Real.sin (θ_hat p)) / arr.wavelength : ℝ)) ^ (s.2 : ℕ) :=
  rfl

/-- Least-squares complex path gain estimator `(Â_u^{tx})^\dag h_obs` from estimated angles
`(θ̂, φ̂)` and the observed first-subcarrier channel vector `h_obs = h_u(t₁, f_1)`. -/
@[expose] noncomputable def estLeastSquaresGain {P : ℕ} (arr : WidebandMimoArray)
    (θ_hat φ_hat : Fin P → ℝ) (h_obs : Fin arr.numHoriz × Fin arr.numVert → ℂ) : Fin P → ℂ :=
  (estSteeringMatrix arr θ_hat φ_hat).pinv *ᵥ h_obs

/-- Definitional expansion of `estLeastSquaresGain`. -/
theorem estLeastSquaresGain_def {P : ℕ} (arr : WidebandMimoArray)
    (θ_hat φ_hat : Fin P → ℝ) (h_obs : Fin arr.numHoriz × Fin arr.numVert → ℂ) :
    estLeastSquaresGain arr θ_hat φ_hat h_obs = (estSteeringMatrix arr θ_hat φ_hat).pinv *ᵥ h_obs :=
  rfl

/-- Reconstructed wideband MIMO channel matrix `Ĥ_u(t₁ + t_τ)` at arbitrary CSI delay `t_τ`
from the estimated parameters `(θ, φ, τ_ref, k_τ, ω)` and reference-time complex path gains
`c_ref` at `(t₁, f_1)`. -/
@[expose] noncomputable def reconstructedChannelMat {P : ℕ} (arr : WidebandMimoArray)
    (θ φ τ_ref k_τ ω : Fin P → ℝ) (c_ref : Fin P → ℂ) (t_τ : ℝ) :
    Matrix (Fin arr.numHoriz × Fin arr.numVert) (Fin arr.numSubcarriers) ℂ :=
  Matrix.of fun s n_f ↦
    ∑ p : Fin P,
      c_ref p *
        Complex.exp (Complex.I * (2 * Real.pi *
          (arr.horizSpacing * Real.cos (θ p) * Real.sin (φ p)) / arr.wavelength : ℝ)) ^
            (s.1 : ℕ) *
        Complex.exp (Complex.I * (2 * Real.pi *
          (arr.vertSpacing * Real.sin (θ p)) / arr.wavelength : ℝ)) ^ (s.2 : ℕ) *
        Complex.exp (Complex.I * (2 * Real.pi * ω p * t_τ : ℝ)) *
        Complex.exp (-Complex.I * (2 * Real.pi *
          (arr.subcarrierFreq n_f * (τ_ref p + k_τ p * t_τ) -
            arr.firstSubcarrier * τ_ref p) : ℝ))

/-- Entrywise evaluation of `reconstructedChannelMat`. -/
@[simp, grind =]
theorem reconstructedChannelMat_apply {P : ℕ} (arr : WidebandMimoArray)
    (θ φ τ_ref k_τ ω : Fin P → ℝ) (c_ref : Fin P → ℂ) (t_τ : ℝ)
    (s : Fin arr.numHoriz × Fin arr.numVert) (n_f : Fin arr.numSubcarriers) :
    reconstructedChannelMat arr θ φ τ_ref k_τ ω c_ref t_τ s n_f =
      ∑ p : Fin P,
        c_ref p *
          Complex.exp (Complex.I * (2 * Real.pi *
            (arr.horizSpacing * Real.cos (θ p) * Real.sin (φ p)) / arr.wavelength : ℝ)) ^
              (s.1 : ℕ) *
          Complex.exp (Complex.I * (2 * Real.pi *
            (arr.vertSpacing * Real.sin (θ p)) / arr.wavelength : ℝ)) ^ (s.2 : ℕ) *
          Complex.exp (Complex.I * (2 * Real.pi * ω p * t_τ : ℝ)) *
          Complex.exp (-Complex.I * (2 * Real.pi *
            (arr.subcarrierFreq n_f * (τ_ref p + k_τ p * t_τ) -
              arr.firstSubcarrier * τ_ref p) : ℝ)) :=
  rfl

/-! ### Section 3: Automatic Signature Injectivity and End-to-End Recovery Theorem -/

private lemma exp_two_pi_mul_inj_of_abs_lt_half {a b : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2)
    (hexp : Complex.exp (Complex.I * (2 * Real.pi * a : ℝ)) =
      Complex.exp (Complex.I * (2 * Real.pi * b : ℝ))) : a = b := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨n, hn⟩ := hexp
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, one_mul, mul_one, mul_zero, add_zero, sub_zero, Complex.add_im, zero_add] at him
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hn_eq : (n : ℝ) = a - b := mul_right_cancel₀ hpi (by linarith)
  rw [abs_lt] at ha hb
  have hlt1 : |(n : ℝ)| < 1 := by rw [hn_eq, abs_lt]; constructor <;> linarith
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
  subst hn0; simp only [Int.cast_zero] at hn_eq; linarith

/-- Under Nyquist spatial-spacing bounds and `(θ, φ) ∈ (-π/2, π/2) × [-π/2, π/2]`, distinct
`(eod, aod)` pairs automatically induce distinct spatial signature pairs `(a_h, a_v)`. -/
theorem horiz_vert_signature_injective_of_angles {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath)
    (hlam : 0 < arr.wavelength) (hdh : 0 < arr.horizSpacing) (hdv : 0 < arr.vertSpacing)
    (hang_distinct : Function.Injective fun p : Fin P ↦ ((paths p).eod, (paths p).aod))
    (hangle_range : ∀ p : Fin P,
      (paths p).eod ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      (paths p).aod ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hvert_alias : ∀ p : Fin P,
      |arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength| < 1 / 2)
    (hhoriz_alias : ∀ p : Fin P,
      |arr.horizSpacing * Real.cos (paths p).eod * Real.sin (paths p).aod / arr.wavelength| <
        1 / 2) :
    Function.Injective fun p : Fin P ↦
      (horizSignature arr (paths p), vertSignature arr (paths p)) := by
  intro p q hpq
  have hv_eq : vertSignature arr (paths p) = vertSignature arr (paths q) := congrArg Prod.snd hpq
  rw [vertSignature_def, vertSignature_def,
    show (2 * Real.pi * (arr.vertSpacing * Real.sin (paths p).eod) / arr.wavelength : ℝ) =
      2 * Real.pi * (arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) by ring,
    show (2 * Real.pi * (arr.vertSpacing * Real.sin (paths q).eod) / arr.wavelength : ℝ) =
      2 * Real.pi * (arr.vertSpacing * Real.sin (paths q).eod / arr.wavelength) by ring] at hv_eq
  have hsin_v : arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength =
      arr.vertSpacing * Real.sin (paths q).eod / arr.wavelength :=
    exp_two_pi_mul_inj_of_abs_lt_half (hvert_alias p) (hvert_alias q) hv_eq
  have hdv_pos : 0 < arr.vertSpacing / arr.wavelength := div_pos hdv hlam
  have hsin_eod : Real.sin (paths p).eod = Real.sin (paths q).eod :=
    mul_left_cancel₀ (ne_of_gt hdv_pos) (by linear_combination hsin_v)
  have heod : (paths p).eod = (paths q).eod :=
    Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self (hangle_range p).1)
      (Set.Ioo_subset_Icc_self (hangle_range q).1) hsin_eod
  have hh_eq : horizSignature arr (paths p) = horizSignature arr (paths q) := congrArg Prod.fst hpq
  rw [horizSignature_def, horizSignature_def,
    show (2 * Real.pi * (arr.horizSpacing * Real.cos (paths p).eod * Real.sin (paths p).aod) /
      arr.wavelength : ℝ) = 2 * Real.pi * (arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength) by ring,
    show (2 * Real.pi * (arr.horizSpacing * Real.cos (paths q).eod * Real.sin (paths q).aod) /
      arr.wavelength : ℝ) = 2 * Real.pi * (arr.horizSpacing * Real.cos (paths q).eod *
      Real.sin (paths q).aod / arr.wavelength) by ring] at hh_eq
  have hsin_h : arr.horizSpacing * Real.cos (paths p).eod * Real.sin (paths p).aod /
      arr.wavelength = arr.horizSpacing * Real.cos (paths q).eod * Real.sin (paths q).aod /
      arr.wavelength :=
    exp_two_pi_mul_inj_of_abs_lt_half (hhoriz_alias p) (hhoriz_alias q) hh_eq
  have hcos_pos : 0 < Real.cos (paths p).eod := Real.cos_pos_of_mem_Ioo (hangle_range p).1
  have hcoeff_pos : 0 < arr.horizSpacing * Real.cos (paths p).eod / arr.wavelength :=
    div_pos (mul_pos hdh hcos_pos) hlam
  have hsin_aod : Real.sin (paths p).aod = Real.sin (paths q).aod := by
    rw [heod] at hsin_h hcoeff_pos
    exact mul_left_cancel₀ (ne_of_gt hcoeff_pos) (by linear_combination hsin_h)
  have haod : (paths p).aod = (paths q).aod :=
    Real.strictMonoOn_sin.injOn (hangle_range p).2 (hangle_range q).2 hsin_aod
  exact hang_distinct (Prod.ext heod haod)

/-- Subblock shift of a `vandermondeBlock` preserves `mulVec` injectivity for `M ≥ 2`. -/
theorem mulVec_vandermondeBlock_sub_injective {M B P : ℕ} (hM : 2 ≤ M)
    (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ)
    (hE : Function.Injective E_inner.mulVec) :
    Function.Injective (selLeftBlock M B * vandermondeBlock M B E_inner α).mulVec := by
  intro x y hxy
  apply hE
  ext b
  have hb : (b : ℕ) < (M - 1) * B := by
    have : 1 ≤ M - 1 := by omega
    calc (b : ℕ) < B := b.isLt
      _ = 1 * B := (one_mul B).symm
      _ ≤ (M - 1) * B := Nat.mul_le_mul_right B this
  have hrow := congr_fun hxy ⟨(b : ℕ), hb⟩
  simpa [Matrix.mulVec, dotProduct, Matrix.selLeftBlock_mul_apply, vandermondeBlock_apply,
    Nat.mod_eq_of_lt b.isLt, Nat.div_eq_of_lt b.isLt] using hrow

/-- Flattened Khatri-Rao Vandermonde matrices preserve `mulVec` injectivity. -/
theorem mulVec_khatriRao_reindex_injective {m n P : ℕ} {a b : Fin P → ℂ}
    (hm : P ≤ m) (hn : P ≤ n) (hab : Function.Injective fun p ↦ (a p, b p))
    (M : Matrix (Fin (m * n)) (Fin P) ℂ)
    (hM : ∀ (idx : Fin (m * n)) (p : Fin P),
      M idx p = b p ^ ((idx : ℕ) % n) * a p ^ ((idx : ℕ) / n)) :
    Function.Injective M.mulVec := by
  have hkr := mulVec_khatriRaoVandermonde_injective hm hn hab
  intro x y hxy
  apply hkr
  ext ⟨i, j⟩
  have hij : (i : ℕ) * n + (j : ℕ) < m * n := by
    have : ((i : ℕ) + 1) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    nlinarith [j.isLt]
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hij)
  have hrow := congr_fun hxy ⟨(i : ℕ) * n + (j : ℕ), hij⟩
  simp only [Matrix.mulVec, dotProduct, hM, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    at hrow
  have hdiv : ((i : ℕ) * n + (j : ℕ)) / n = (i : ℕ) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt, zero_add]
  simp only [hdiv] at hrow
  simpa only [Matrix.mulVec, dotProduct, khatriRaoVandermonde_apply, mul_comm (a _ ^ _)] using hrow

/-- Outer Khatri-Rao Vandermonde subblock shift preserves `mulVec` injectivity. -/
theorem mulVec_vandermondeBlock_outer_khatriRao_injective {M₁ M₂ M₃ P : ℕ}
    (h1 : P ≤ M₁ - 1) (h2 : 1 ≤ M₂) (h3 : P ≤ M₃)
    (E_inner : Matrix (Fin (M₂ * M₃)) (Fin P) ℂ) (α : Fin P → ℝ)
    (z₁ z₃ : Fin P → ℂ) (hinj : Function.Injective fun p ↦ (z₁ p, z₃ p))
    (hinner : ∀ (m₃ : Fin M₃) (p : Fin P),
      E_inner ⟨(m₃ : ℕ), Nat.lt_of_lt_of_le m₃.isLt (by nlinarith)⟩ p = z₃ p ^ (m₃ : ℕ))
    (hexp : ∀ (m₁ : Fin (M₁ - 1)) (p : Fin P),
      Complex.exp (Complex.I * ((m₁ : ℕ) : ℝ) * α p) = z₁ p ^ (m₁ : ℕ)) :
    Function.Injective
      (selLeftBlock M₁ (M₂ * M₃) * vandermondeBlock M₁ (M₂ * M₃) E_inner α).mulVec := by
  have hkr := mulVec_khatriRaoVandermonde_injective h1 h3 hinj
  intro x y hxy
  apply hkr
  ext ⟨m₁, m₃⟩
  have hm₃_lt : (m₃ : ℕ) < M₂ * M₃ := Nat.lt_of_lt_of_le m₃.isLt (by nlinarith)
  have hrow_lt : (m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ) < (M₁ - 1) * (M₂ * M₃) := by
    have hle : ((m₁ : ℕ) + 1) * (M₂ * M₃) ≤ (M₁ - 1) * (M₂ * M₃) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt m₁.isLt)
    rw [add_mul, one_mul] at hle
    omega
  have hM₂₃_pos : 0 < M₂ * M₃ := lt_of_le_of_lt (Nat.zero_le _) hm₃_lt
  have hrow := congr_fun hxy ⟨(m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ), hrow_lt⟩
  have hmod : ((m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ)) % (M₂ * M₃) = (m₃ : ℕ) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm₃_lt]
  have hdiv : ((m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ)) / (M₂ * M₃) = (m₁ : ℕ) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM₂₃_pos, Nat.div_eq_of_lt hm₃_lt, zero_add]
  simp only [Matrix.mulVec, dotProduct, Matrix.selLeftBlock_mul_apply, vandermondeBlock_apply]
    at hrow
  have hE_eq : ∀ p : Fin P,
      E_inner ⟨((m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ)) % (M₂ * M₃),
        Nat.mod_lt _ (Nat.pos_of_mul_pos_left
          (Nat.zero_lt_of_lt (lt_of_lt_of_le hrow_lt
            (Nat.mul_le_mul_right _ (Nat.sub_le M₁ 1)))))⟩ p = z₃ p ^ (m₃ : ℕ) := fun p ↦ by
    have hfin : (⟨((m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ)) % (M₂ * M₃),
        Nat.mod_lt _ (Nat.pos_of_mul_pos_left
          (Nat.zero_lt_of_lt (lt_of_lt_of_le hrow_lt
            (Nat.mul_le_mul_right _ (Nat.sub_le M₁ 1)))))⟩ : Fin (M₂ * M₃)) =
        ⟨(m₃ : ℕ), hm₃_lt⟩ := Fin.ext hmod
    rw [hfin]; exact hinner m₃ p
  simp only [Matrix.mulVec, dotProduct, khatriRaoVandermonde_apply]
  have hsum_eq : ∀ v : Fin P → ℂ,
      (∑ p : Fin P, E_inner ⟨((m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ)) % (M₂ * M₃),
        Nat.mod_lt _ (Nat.pos_of_mul_pos_left
          (Nat.zero_lt_of_lt (lt_of_lt_of_le hrow_lt
            (Nat.mul_le_mul_right _ (Nat.sub_le M₁ 1)))))⟩ p *
        Complex.exp (Complex.I * (((((m₁ : ℕ) * (M₂ * M₃) + (m₃ : ℕ)) / (M₂ * M₃) : ℕ) : ℝ)) *
          α p) * v p) =
      ∑ p : Fin P, z₁ p ^ (m₁ : ℕ) * z₃ p ^ (m₃ : ℕ) * v p := fun v ↦
    Finset.sum_congr rfl fun p _ ↦ by rw [hE_eq p, hdiv, hexp m₁ p]; ring
  rw [hsum_eq x, hsum_eq y] at hrow
  exact hrow

private lemma mulVec_injective_of_rank_eq {m : Type*} [Finite m] {P : ℕ}
    {A : Matrix m (Fin P) ℂ} (hr : A.rank = P) : Function.Injective A.mulVec := by
  have := Fintype.ofFinite m
  change Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot]
  have hfin : Module.finrank ℂ (LinearMap.range A.mulVecLin) = Module.finrank ℂ (Fin P → ℂ) := by
    rw [Module.finrank_pi, Fintype.card_fin]; exact hr
  have hker := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hfin] at hker
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Left inverse property `A.pinv * A = 1` for a full-column-rank complex matrix (`A.rank = P`). -/
theorem pinv_mul_self_of_rank_eq {m : Type*} [Fintype m] {P : ℕ}
    {A : Matrix m (Fin P) ℂ} (hr : A.rank = P) : A.pinv * A = 1 := by
  have hinj := mulVec_injective_of_rank_eq hr
  have hapa : A * (A.pinv * A) = A * (1 : Matrix (Fin P) (Fin P) ℂ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, Matrix.mul_one]
  ext i j
  have hcol : (A * (A.pinv * A)).mulVec (Pi.single j 1) =
      (A * (1 : Matrix (Fin P) (Fin P) ℂ)).mulVec (Pi.single j 1) := by
    rw [hapa]
  simp only [← Matrix.mulVec_mulVec] at hcol
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using
    congr_fun (hinj hcol) i

/-- Non-vanishing of `cos(π x)` under `|x| < 1 / 2`. -/
theorem cos_pi_mul_ne_zero_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    Real.cos (Real.pi * x) ≠ 0 := by
  rw [abs_lt] at hx; have hpi := Real.pi_pos
  exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)

/-- Injectivity of `p ↦ (tan(π f p) : ℂ)` under `|f p| < 1 / 2`. -/
theorem real_tan_pi_mul_inj_of_abs_lt_half {P : ℕ} {f : Fin P → ℝ}
    (hf : Function.Injective f) (halias : ∀ p, |f p| < 1 / 2) :
    Function.Injective (fun p ↦ (Real.tan (Real.pi * f p) : ℂ)) := by
  intro p q hpq
  have hre : Real.tan (Real.pi * f p) = Real.tan (Real.pi * f q) :=
    Complex.ofReal_injective hpq
  have hatan := congrArg Real.arctan hre
  have h1 := (abs_lt.mp (halias p))
  have h2 := (abs_lt.mp (halias q))
  have hpi := Real.pi_pos
  rw [Real.arctan_tan (by nlinarith) (by nlinarith),
    Real.arctan_tan (by nlinarith) (by nlinarith)] at hatan
  exact hf (mul_left_cancel₀ Real.pi_ne_zero hatan)

/-- Injectivity of `p ↦ (-tan(π f p) : ℂ)` under `|f p| < 1 / 2`. -/
theorem neg_real_tan_pi_mul_inj_of_abs_lt_half {P : ℕ} {f : Fin P → ℝ}
    (hf : Function.Injective f) (halias : ∀ p, |f p| < 1 / 2) :
    Function.Injective (fun p ↦ (-Real.tan (Real.pi * f p) : ℂ)) := by
  intro p q hpq
  have hre : Real.tan (Real.pi * f p) = Real.tan (Real.pi * f q) :=
    Complex.ofReal_injective (neg_inj.mp hpq)
  exact real_tan_pi_mul_inj_of_abs_lt_half hf halias
    (congrArg (fun x : ℝ ↦ (x : ℂ)) hre)

/-- Exact equality `reconstructedChannelMat = channelMat arr paths (t₁ + t_τ)` when estimated
parameters and reference gains match ground truth up to any path permutation `π`. -/
theorem reconstructedChannelMat_eq_channelMat_of_perm {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (hNf : 0 < arr.numSubcarriers)
    (π : Equiv.Perm (Fin P)) {θ φ τ_ref k_τ ω : Fin P → ℝ} {c_ref : Fin P → ℂ} (t₁ t_τ : ℝ)
    (hθ : ∀ p, θ p = (paths (π p)).eod) (hφ : ∀ p, φ p = (paths (π p)).aod)
    (hτ : ∀ p, τ_ref p = pathDelay arr (paths (π p)) t₁)
    (hk : ∀ p, k_τ p = delayRate arr (paths (π p)))
    (hω : ∀ p, ω p = dopplerFreq arr (paths (π p)))
    (hc : ∀ p, c_ref p = dopplerGainVec arr paths t₁ (π p) *
      delayMatrix arr paths t₁ (π p) ⟨0, hNf⟩) :
    reconstructedChannelMat arr θ φ τ_ref k_τ ω c_ref t_τ =
      channelMat arr paths (t₁ + t_τ) := by
  ext s n_f
  rw [reconstructedChannelMat_apply, channelMat_apply, ← channelVecAtFreq_apply,
    channelVecAtFreq_eq]
  conv_rhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hθ p, hφ p, hτ p, hk p, hω p, hc p, ← horizSignature_def, ← vertSignature_def,
    steeringVec_apply, dopplerGainVec_apply, delayMatrix_apply,
    WidebandMimoArray.subcarrierFreq_def]
  simp only [CharP.cast_eq_zero, zero_mul, add_zero]
  have hexp :
      Complex.exp (Complex.I * ((2 * Real.pi * dopplerFreq arr (paths (π p)) * t₁ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * arr.firstSubcarrier *
          pathDelay arr (paths (π p)) t₁ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * dopplerFreq arr (paths (π p)) * t_τ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (arr.subcarrierFreq n_f *
          (pathDelay arr (paths (π p)) t₁ + delayRate arr (paths (π p)) * t_τ) -
            arr.firstSubcarrier * pathDelay arr (paths (π p)) t₁) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * dopplerFreq arr (paths (π p)) *
          (t₁ + t_τ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
          pathDelay arr (paths (π p)) (t₁ + t_τ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [pathDelay_def, pathDelay_def]; push_cast; ring
  calc
    (paths (π p)).amplitude *
        Complex.exp (Complex.I * (2 * Real.pi * ((paths (π p)).rxUnitVec ⬝ᵥ arr.uePos) /
          arr.wavelength : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths (π p)) * t₁ : ℝ)) *
        Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier *
          pathDelay arr (paths (π p)) t₁ : ℝ)) *
        horizSignature arr (paths (π p)) ^ (s.1 : ℕ) *
        vertSignature arr (paths (π p)) ^ (s.2 : ℕ) *
        Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths (π p)) * t_τ : ℝ)) *
        Complex.exp (-Complex.I * (2 * Real.pi * (arr.subcarrierFreq n_f *
          (pathDelay arr (paths (π p)) t₁ + delayRate arr (paths (π p)) * t_τ) -
            arr.firstSubcarrier * pathDelay arr (paths (π p)) t₁) : ℝ))
      = (paths (π p)).amplitude *
          Complex.exp (Complex.I * (2 * Real.pi * ((paths (π p)).rxUnitVec ⬝ᵥ arr.uePos) /
            arr.wavelength : ℝ)) *
          (Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths (π p)) * t₁ : ℝ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * arr.firstSubcarrier *
              pathDelay arr (paths (π p)) t₁ : ℝ)) *
            Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths (π p)) * t_τ : ℝ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * (arr.subcarrierFreq n_f *
              (pathDelay arr (paths (π p)) t₁ + delayRate arr (paths (π p)) * t_τ) -
                arr.firstSubcarrier * pathDelay arr (paths (π p)) t₁) : ℝ))) *
          steeringVec arr (paths (π p)) s := by rw [steeringVec_apply]; ring
    _ = (paths (π p)).amplitude *
          Complex.exp (Complex.I * (2 * Real.pi * ((paths (π p)).rxUnitVec ⬝ᵥ arr.uePos) /
            arr.wavelength : ℝ)) *
          (Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths (π p)) *
              (t₁ + t_τ) : ℝ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierFreq n_f *
              pathDelay arr (paths (π p)) (t₁ + t_τ) : ℝ))) *
          steeringVec arr (paths (π p)) s := by rw [hexp]
    _ = (paths (π p)).amplitude *
          Complex.exp (Complex.I * (2 * Real.pi * ((paths (π p)).rxUnitVec ⬝ᵥ arr.uePos) /
            arr.wavelength : ℝ)) *
          Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths (π p)) *
            (t₁ + t_τ) : ℝ)) *
          Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierFreq n_f *
            pathDelay arr (paths (π p)) (t₁ + t_τ) : ℝ)) *
          steeringVec arr (paths (π p)) s := by ring

end Papers.arxiv_2208_01935
