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

public import Papers.arxiv_2208_01935.ChannelPrediction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End Oracle-Free Noiseless Prediction and Non-Vacuity Witness

This module proves the end-to-end oracle-free noiseless parameter recovery and arbitrary-CSI-delay
channel prediction theorem (`repaired_mdmp_noiseless_exact_prediction`) and constructs an
unconditional 2-path non-vacuity witness (`repaired_mdmp_nonvacuity`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2208_01935

/-- **Oracle-Free End-to-End Repaired Noiseless Exact Recovery & Arbitrary-CSI-Delay Prediction
Theorem**: given ONLY the observed signal subspaces `(U_s₁, U_s₂, U_ωs)` and observed
first-subcarrier channel vector `h_obs = h_u(t₁, f_1)` (with zero oracle knowledge of true
mixing matrices `T₁, T₂, T_ω`, path permutation `π`, or ground-truth `paths`):
1. There exist invertible eigenbasis diagonalizers `(W₁, W₂, W_ω)` of `(Ψ_τ(t₁), Ψ_τ(t₂), Ψ_{ω_τ})`
   and optimal L1 angular pairings `(σ₂, σ_ω)`.
2. For EVERY such `(W₁, W₂, W_ω)` and optimal L1 pairings `(σ₂, σ_ω)`, all estimated parameters
   and least-squares gains match the ground truth up to a common path permutation `π`, and
   `reconstructedChannelMat arr θ_hat φ_hat τ₁_hat k_τ_hat ω_hat c_hat t_τ =`
   `channelMat arr paths (t₁ + t_τ)` IDENTICALLY for EVERY arbitrary CSI delay `t_τ : ℝ`. -/
theorem repaired_mdmp_noiseless_exact_prediction {P L R K Q : ℕ}
    (arr : WidebandMimoArray) (paths : Fin P → PropagationPath)
    (t₁ t₂ : ℝ) (hphys : arr.IsPhysical) (ht12 : t₁ ≠ t₂)
    (hL : P + 1 ≤ L) (hL_le : L ≤ arr.numHoriz)
    (hR : P + 1 ≤ R) (hR_le : R ≤ arr.numVert)
    (hK : 2 ≤ K) (hK_le : K ≤ arr.numSubcarriers) (hQ : 2 ≤ Q)
    (hang_distinct : Function.Injective fun p : Fin P ↦ ((paths p).eod, (paths p).aod))
    (hdelay_distinct₁ : Function.Injective fun p : Fin P ↦ pathDelay arr (paths p) t₁)
    (hdelay_distinct₂ : Function.Injective fun p : Fin P ↦ pathDelay arr (paths p) t₂)
    (hdoppler_distinct : Function.Injective fun p : Fin P ↦ dopplerShiftFreq arr (paths p))
    (hangle_range : ∀ p : Fin P,
      (paths p).eod ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      (paths p).aod ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hdelay_alias : ∀ p : Fin P,
      |arr.subcarrierSpacing * pathDelay arr (paths p) t₁| < 1 / 2 ∧
      |arr.subcarrierSpacing * pathDelay arr (paths p) t₂| < 1 / 2)
    (hdoppler_alias : ∀ p : Fin P,
      |arr.samplePeriod * dopplerShiftFreq arr (paths p)| < 1 / 2)
    (hvert_alias : ∀ p : Fin P,
      |arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength| < 1 / 2)
    (hhoriz_alias : ∀ p : Fin P,
      |arr.horizSpacing * Real.cos (paths p).eod * Real.sin (paths p).aod / arr.wavelength| <
        1 / 2)
    (U_s₁ U_s₂ : Matrix (Fin (K * (R * L))) (Fin P) ℂ)
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ)
    (hSub₁ : ∃ T₁ : Matrix (Fin P) (Fin P) ℂ, IsUnit T₁ ∧
      U_s₁ = (umpTransform (K * (R * L)))ᴴ * mp3dLeftFlat L R K arr paths t₁ * T₁)
    (hSub₂ : ∃ T₂ : Matrix (Fin P) (Fin P) ℂ, IsUnit T₂ ∧
      U_s₂ = (umpTransform (K * (R * L)))ᴴ * mp3dLeftFlat L R K arr paths t₂ * T₂)
    (hSubω : ∃ T_ω : Matrix (Fin P) (Fin P) ℂ, IsUnit T_ω ∧
      U_ωs = (umpTransform (Q * (R * L)))ᴴ * mp3dDopplerLeftFlat L R Q arr paths * T_ω) :
    ∃ (W₁ W₂ W_ω : Matrix (Fin P) (Fin P) ℂ), IsUnit W₁ ∧ IsUnit W₂ ∧ IsUnit W_ω ∧
      (∀ i j : Fin P, i ≠ j → (W₁⁻¹ * psiDelay L R K U_s₁ * W₁) i j = 0) ∧
      (∀ i j : Fin P, i ≠ j → (W₂⁻¹ * psiDelay L R K U_s₂ * W₂) i j = 0) ∧
      (∀ i j : Fin P, i ≠ j → (W_ω⁻¹ * psiDoppler L R Q U_ωs * W_ω) i j = 0) ∧
      ∀ (W₁ W₂ W_ω : Matrix (Fin P) (Fin P) ℂ), IsUnit W₁ → IsUnit W₂ → IsUnit W_ω →
        (∀ i j : Fin P, i ≠ j → (W₁⁻¹ * psiDelay L R K U_s₁ * W₁) i j = 0) →
        (∀ i j : Fin P, i ≠ j → (W₂⁻¹ * psiDelay L R K U_s₂ * W₂) i j = 0) →
        (∀ i j : Fin P, i ≠ j → (W_ω⁻¹ * psiDoppler L R Q U_ωs * W_ω) i j = 0) →
        ∀ (σ₂ σ_ω : Fin P → Fin P),
          IsOptimalPairing (estSubspaceEod arr W₁ U_s₁) (estSubspaceAod arr W₁ U_s₁)
            (estSubspaceEod arr W₂ U_s₂) (estSubspaceAod arr W₂ U_s₂) σ₂ →
          IsOptimalPairing (estSubspaceEod arr W₁ U_s₁) (estSubspaceAod arr W₁ U_s₁)
            (estSubspaceEod arr W_ω U_ωs) (estSubspaceAod arr W_ω U_ωs) σ_ω →
          let τ₁_hat := estSubspaceDelay arr W₁ U_s₁
          let τ₂_hat := pairingMatrix σ₂ *ᵥ estSubspaceDelay arr W₂ U_s₂
          let k_τ_hat := fun p ↦ estDelayRate t₁ t₂ (τ₁_hat p) (τ₂_hat p)
          let θ_hat := estSubspaceEod arr W₁ U_s₁
          let φ_hat := estSubspaceAod arr W₁ U_s₁
          let ω_hat := (pairingMatrix σ_ω *ᵥ estSubspaceDoppler arr W_ω U_ωs) +
            arr.firstSubcarrier • k_τ_hat
          let h_obs := channelVecAtFreq arr paths t₁ arr.firstSubcarrier
          let c_hat := estLeastSquaresGain arr θ_hat φ_hat h_obs
          ∃ π : Equiv.Perm (Fin P),
            (∀ p, τ₁_hat p = pathDelay arr (paths (π p)) t₁ ∧
              τ₂_hat p = pathDelay arr (paths (π p)) t₂) ∧
            (∀ p, k_τ_hat p = delayRate arr (paths (π p))) ∧
            (∀ p, θ_hat p = (paths (π p)).eod ∧ φ_hat p = (paths (π p)).aod) ∧
            (∀ p, ω_hat p = dopplerFreq arr (paths (π p))) ∧
            (∀ p, c_hat p = dopplerGainVec arr paths t₁ (π p) *
              delayMatrix arr paths t₁ (π p)
                ⟨0, (WidebandMimoArray.isPhysical_def arr).mp hphys |>.2.2.2.2.1⟩) ∧
            (∀ t_τ : ℝ,
              reconstructedChannelMat arr θ_hat φ_hat τ₁_hat k_τ_hat ω_hat c_hat t_τ =
                channelMat arr paths (t₁ + t_τ)) := by
  obtain ⟨T₁, hT₁, hU₁⟩ := hSub₁
  obtain ⟨T₂, hT₂, hU₂⟩ := hSub₂
  obtain ⟨T_ω, hT_ω, hU_ω⟩ := hSubω
  have hp := (WidebandMimoArray.isPhysical_def arr).mp hphys
  have hlam : 0 < arr.wavelength := arr.wavelength_pos hp.1 hp.2.1
  have hNf : 0 < arr.numSubcarriers := lt_of_lt_of_le (by omega : 0 < K) hK_le
  have hdh : 0 < arr.horizSpacing := hp.2.2.2.2.2.1
  have hdv : 0 < arr.vertSpacing := hp.2.2.2.2.2.2.1
  have hΔf : 0 < arr.subcarrierSpacing := hp.2.2.2.2.2.2.2.1
  have hTper : 0 < arr.samplePeriod := hp.2.2.2.2.2.2.2.2
  have hL1 : 1 ≤ L := by omega
  have hR1 : 1 ≤ R := by omega
  have hK1 : 1 ≤ K := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hsig_inj : Function.Injective fun p : Fin P ↦
      (horizSignature arr (paths p), vertSignature arr (paths p)) :=
    horiz_vert_signature_injective_of_angles arr paths hlam hdh hdv hang_distinct hangle_range
      hvert_alias hhoriz_alias
  have hsig_inj' : Function.Injective fun p : Fin P ↦
      (vertSignature arr (paths p), horizSignature arr (paths p)) :=
    fun p q h ↦ hsig_inj (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hmp2d_inj : Function.Injective (mp2dLeftFlat L R arr paths).mulVec :=
    mulVec_khatriRao_reindex_injective (by omega) (by omega) hsig_inj' _
      (fun idx p ↦ mp2dLeftFlat_apply L R arr paths idx p)
  have hInjDelay₁ := mulVec_vandermondeBlock_sub_injective (M := K) (B := R * L) hK
    (mp2dLeftFlat L R arr paths)
    (fun p ↦ -2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t₁) hmp2d_inj
  have hInjDelay₂ := mulVec_vandermondeBlock_sub_injective (M := K) (B := R * L) hK
    (mp2dLeftFlat L R arr paths)
    (fun p ↦ -2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t₂) hmp2d_inj
  have hInjDoppler := mulVec_vandermondeBlock_sub_injective (M := Q) (B := R * L) hQ
    (mp2dLeftFlat L R arr paths)
    (fun p ↦ 2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) hmp2d_inj
  have hInjHoriz : ∀ t, Function.Injective
      (selLeftBlock L (K * R) * vandermondeBlock L (K * R) (mpHorizInner R K arr paths t)
        (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength)).mulVec := fun t ↦
    mulVec_vandermondeBlock_outer_khatriRao_injective (by omega) hK1 (by omega) _ _
      (fun p ↦ horizSignature arr (paths p)) (fun p ↦ vertSignature arr (paths p)) hsig_inj
      (fun m₃ p ↦ by simp [mpHorizInner_apply, Nat.mod_eq_of_lt (by omega : (m₃ : ℕ) < R),
        Nat.div_eq_of_lt (by omega : (m₃ : ℕ) < R)])
      (fun m₁ p ↦ by
        rw [horizSignature_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
  have hInjVert : ∀ t, Function.Injective
      (selLeftBlock R (K * L) * vandermondeBlock R (K * L) (mpVertInner L K arr paths t)
        (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength)).mulVec :=
    fun t ↦
      mulVec_vandermondeBlock_outer_khatriRao_injective (by omega) hK1 (by omega) _ _
        (fun p ↦ vertSignature arr (paths p)) (fun p ↦ horizSignature arr (paths p)) hsig_inj'
        (fun m₃ p ↦ by simp [mpVertInner_apply, Nat.mod_eq_of_lt (by omega : (m₃ : ℕ) < L),
          Nat.div_eq_of_lt (by omega : (m₃ : ℕ) < L)])
        (fun m₁ p ↦ by
          rw [vertSignature_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
  have hInjDopHoriz : Function.Injective
      (selLeftBlock L (Q * R) * vandermondeBlock L (Q * R) (mpDopplerHorizInner R Q arr paths)
        (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength)).mulVec :=
    mulVec_vandermondeBlock_outer_khatriRao_injective (by omega) hQ1 (by omega) _ _
      (fun p ↦ horizSignature arr (paths p)) (fun p ↦ vertSignature arr (paths p)) hsig_inj
      (fun m₃ p ↦ by simp [mpDopplerHorizInner_apply,
        Nat.mod_eq_of_lt (by omega : (m₃ : ℕ) < R), Nat.div_eq_of_lt (by omega : (m₃ : ℕ) < R)])
      (fun m₁ p ↦ by
        rw [horizSignature_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
  have hInjDopVert : Function.Injective
      (selLeftBlock R (Q * L) * vandermondeBlock R (Q * L) (mpDopplerVertInner L Q arr paths)
        (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength)).mulVec :=
    mulVec_vandermondeBlock_outer_khatriRao_injective (by omega) hQ1 (by omega) _ _
      (fun p ↦ vertSignature arr (paths p)) (fun p ↦ horizSignature arr (paths p)) hsig_inj'
      (fun m₃ p ↦ by simp [mpDopplerVertInner_apply,
        Nat.mod_eq_of_lt (by omega : (m₃ : ℕ) < L), Nat.div_eq_of_lt (by omega : (m₃ : ℕ) < L)])
      (fun m₁ p ↦ by
        rw [vertSignature_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
  have hcosD : ∀ t, (∀ p, |arr.subcarrierSpacing * pathDelay arr (paths p) t| < 1 / 2) →
      ∀ p, Real.cos (-Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) ≠ 0 :=
    fun t ht p ↦ by
      rw [show -Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t =
        Real.pi * (-(arr.subcarrierSpacing * pathDelay arr (paths p) t)) by ring]
      exact cos_pi_mul_ne_zero_of_abs_lt_half (by rw [abs_neg]; exact ht p)
  have hcosH : ∀ p, Real.cos (Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength) ≠ 0 := fun p ↦ by
    rw [show Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength =
      Real.pi * (arr.horizSpacing * Real.cos (paths p).eod *
        Real.sin (paths p).aod / arr.wavelength) by ring]
    exact cos_pi_mul_ne_zero_of_abs_lt_half (hhoriz_alias p)
  have hcosV : ∀ p, Real.cos (Real.pi * arr.vertSpacing * Real.sin (paths p).eod /
      arr.wavelength) ≠ 0 := fun p ↦ by
    rw [show Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength =
      Real.pi * (arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) by ring]
    exact cos_pi_mul_ne_zero_of_abs_lt_half (hvert_alias p)
  have hcosDop : ∀ p, Real.cos
      (Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) ≠ 0 := fun p ↦ by
    rw [show Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod =
      Real.pi * (arr.samplePeriod * dopplerShiftFreq arr (paths p)) by ring]
    exact cos_pi_mul_ne_zero_of_abs_lt_half (hdoppler_alias p)
  have hsim1 := alg1_simultaneous_similarity hL1 hR1 hK1 arr paths t₁ T₁ U_s₁ hT₁ hU₁
    hInjDelay₁ (hInjHoriz t₁) (hInjVert t₁) (hcosD t₁ fun p ↦ (hdelay_alias p).1) hcosH hcosV
  have hsim2 := alg1_simultaneous_similarity hL1 hR1 hK1 arr paths t₂ T₂ U_s₂ hT₂ hU₂
    hInjDelay₂ (hInjHoriz t₂) (hInjVert t₂) (hcosD t₂ fun p ↦ (hdelay_alias p).2) hcosH hcosV
  have hsimω := alg2_simultaneous_similarity hL1 hR1 hQ1 arr paths T_ω U_ωs hT_ω hU_ω
    hInjDoppler hInjDopHoriz hInjDopVert hcosDop hcosH hcosV
  have hdiag_witness : ∀ {P : ℕ} (T : Matrix (Fin P) (Fin P) ℂ) (hT : IsUnit T)
      (A : Matrix (Fin P) (Fin P) ℂ) (d : Fin P → ℂ) (hA : A = T⁻¹ * diagonal d * T),
      IsUnit T⁻¹ ∧ ∀ i j : Fin P, i ≠ j → ((T⁻¹)⁻¹ * A * T⁻¹) i j = 0 := by
    intro Q' T hT A d hA
    have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    have hinv1 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
    have hinv2 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
    refine ⟨⟨⟨T⁻¹, T, hinv1, hinv2⟩, rfl⟩, fun i j hij ↦ ?_⟩
    rw [hA, Matrix.inv_eq_right_inv hinv1]
    calc (T * (T⁻¹ * diagonal d * T) * T⁻¹) i j
        = ((T * T⁻¹) * diagonal d * (T * T⁻¹)) i j := by simp only [Matrix.mul_assoc]
      _ = diagonal d i j := by rw [hinv2, Matrix.one_mul, Matrix.mul_one]
      _ = 0 := Matrix.diagonal_apply_ne d hij
  obtain ⟨hT₁_inv, hdiagW₁⟩ := hdiag_witness T₁ hT₁ (psiDelay L R K U_s₁) _ hsim1.1
  obtain ⟨hT₂_inv, hdiagW₂⟩ := hdiag_witness T₂ hT₂ (psiDelay L R K U_s₂) _ hsim2.1
  obtain ⟨hTω_inv, hdiagWω⟩ := hdiag_witness T_ω hT_ω (psiDoppler L R Q U_ωs) _ hsimω.1
  refine ⟨T₁⁻¹, T₂⁻¹, T_ω⁻¹, hT₁_inv, hT₂_inv, hTω_inv, hdiagW₁, hdiagW₂, hdiagWω, ?_⟩
  intro W₁ W₂ W_ω hW₁ hW₂ hW_ω hW₁_diag hW₂_diag hWω_diag σ₂ σ_ω hopt₂ hopt_ω
  dsimp only
  have hd_inj₁ : Function.Injective (fun p ↦
      (Real.tan (Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t₁) : ℂ)) := by
    simp_rw [mul_assoc]
    exact real_tan_pi_mul_inj_of_abs_lt_half
      (fun p q hpq ↦ hdelay_distinct₁ (mul_left_cancel₀ (ne_of_gt hΔf) hpq))
      fun p ↦ (hdelay_alias p).1
  have hd_inj₂ : Function.Injective (fun p ↦
      (Real.tan (Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t₂) : ℂ)) := by
    simp_rw [mul_assoc]
    exact real_tan_pi_mul_inj_of_abs_lt_half
      (fun p q hpq ↦ hdelay_distinct₂ (mul_left_cancel₀ (ne_of_gt hΔf) hpq))
      fun p ↦ (hdelay_alias p).2
  have hd_injω : Function.Injective (fun p ↦
      (-Real.tan (Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) : ℂ)) := by
    simp_rw [show ∀ p, Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod =
      Real.pi * (arr.samplePeriod * dopplerShiftFreq arr (paths p)) by intro p; ring]
    exact neg_real_tan_pi_mul_inj_of_abs_lt_half
      (fun p q hpq ↦ hdoppler_distinct (mul_left_cancel₀ (ne_of_gt hTper) hpq)) hdoppler_alias
  obtain ⟨π₁, hW₁_delay, hW₁_horiz⟩ := isDiag_conj_of_similarity_of_injective
    (psiDelay L R K U_s₁) (psiHoriz L R K U_s₁) T₁ W₁ hT₁ hW₁ _ _ hd_inj₁ hsim1.1 hsim1.2.1
    hW₁_diag
  obtain ⟨π₁', hW₁_delay', hW₁_vert⟩ := isDiag_conj_of_similarity_of_injective
    (psiDelay L R K U_s₁) (psiVert L R K U_s₁) T₁ W₁ hT₁ hW₁ _ _ hd_inj₁ hsim1.1 hsim1.2.2
    hW₁_diag
  have hπ₁_eq : π₁ = π₁' := by
    ext p : 1
    have hdiag := congrFun (congrFun (hW₁_delay.symm.trans hW₁_delay') p) p
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply] at hdiag
    exact hd_inj₁ hdiag
  subst hπ₁_eq
  obtain ⟨π₂, hW₂_delay, hW₂_horiz⟩ := isDiag_conj_of_similarity_of_injective
    (psiDelay L R K U_s₂) (psiHoriz L R K U_s₂) T₂ W₂ hT₂ hW₂ _ _ hd_inj₂ hsim2.1 hsim2.2.1
    hW₂_diag
  obtain ⟨π₂', hW₂_delay', hW₂_vert⟩ := isDiag_conj_of_similarity_of_injective
    (psiDelay L R K U_s₂) (psiVert L R K U_s₂) T₂ W₂ hT₂ hW₂ _ _ hd_inj₂ hsim2.1 hsim2.2.2
    hW₂_diag
  have hπ₂_eq : π₂ = π₂' := by
    ext p : 1
    have hdiag := congrFun (congrFun (hW₂_delay.symm.trans hW₂_delay') p) p
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply] at hdiag
    exact hd_inj₂ hdiag
  subst hπ₂_eq
  obtain ⟨π_ω, hWω_dop, hWω_horiz⟩ := isDiag_conj_of_similarity_of_injective
    (psiDoppler L R Q U_ωs) (psiDopplerHoriz L R Q U_ωs) T_ω W_ω hT_ω hW_ω _ _ hd_injω
    hsimω.1 hsimω.2.1 hWω_diag
  obtain ⟨π_ω', hWω_dop', hWω_vert⟩ := isDiag_conj_of_similarity_of_injective
    (psiDoppler L R Q U_ωs) (psiDopplerVert L R Q U_ωs) T_ω W_ω hT_ω hW_ω _ _ hd_injω
    hsimω.1 hsimω.2.2 hWω_diag
  have hπω_eq : π_ω = π_ω' := by
    ext p : 1
    have hdiag := congrFun (congrFun (hWω_dop.symm.trans hWω_dop') p) p
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply] at hdiag
    exact hd_injω hdiag
  subst hπω_eq
  have hτ₁ : ∀ p, estSubspaceDelay arr W₁ U_s₁ p = pathDelay arr (paths (π₁ p)) t₁ := fun p ↦ by
    rw [estSubspaceDelay_def]; dsimp only
    rw [hW₁_delay, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_re]
    exact estDelay_tan_eq hΔf (hdelay_alias (π₁ p)).1
  have hτ₂_raw : ∀ p, estSubspaceDelay arr W₂ U_s₂ p = pathDelay arr (paths (π₂ p)) t₂ := fun p ↦ by
    rw [estSubspaceDelay_def]; dsimp only
    rw [hW₂_delay, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_re]
    exact estDelay_tan_eq hΔf (hdelay_alias (π₂ p)).2
  have hθ₁ : ∀ p, estSubspaceEod arr W₁ U_s₁ p = (paths (π₁ p)).eod := fun p ↦ by
    rw [estSubspaceEod_def]; dsimp only
    rw [hW₁_vert, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    exact estEod_neg_tan_eq hlam hdv (Set.Ioo_subset_Icc_self (hangle_range (π₁ p)).1)
      (hvert_alias (π₁ p))
  have hφ₁ : ∀ p, estSubspaceAod arr W₁ U_s₁ p = (paths (π₁ p)).aod := fun p ↦ by
    rw [estSubspaceAod_def]; dsimp only
    rw [hW₁_horiz, hW₁_vert, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    exact estAod_neg_tan_eq hlam hdh hdv (hangle_range (π₁ p)).1 (hangle_range (π₁ p)).2
      (hvert_alias (π₁ p)) (hhoriz_alias (π₁ p))
  have hθ₂ : ∀ p, estSubspaceEod arr W₂ U_s₂ p = (paths (π₂ p)).eod := fun p ↦ by
    rw [estSubspaceEod_def]; dsimp only
    rw [hW₂_vert, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    exact estEod_neg_tan_eq hlam hdv (Set.Ioo_subset_Icc_self (hangle_range (π₂ p)).1)
      (hvert_alias (π₂ p))
  have hφ₂ : ∀ p, estSubspaceAod arr W₂ U_s₂ p = (paths (π₂ p)).aod := fun p ↦ by
    rw [estSubspaceAod_def]; dsimp only
    rw [hW₂_horiz, hW₂_vert, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    exact estAod_neg_tan_eq hlam hdh hdv (hangle_range (π₂ p)).1 (hangle_range (π₂ p)).2
      (hvert_alias (π₂ p)) (hhoriz_alias (π₂ p))
  have hθ_ω : ∀ p, estSubspaceEod arr W_ω U_ωs p = (paths (π_ω p)).eod := fun p ↦ by
    rw [estSubspaceEod_def]; dsimp only
    rw [← psiDopplerVert_def L R Q U_ωs, hWω_vert, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    exact estEod_neg_tan_eq hlam hdv (Set.Ioo_subset_Icc_self (hangle_range (π_ω p)).1)
      (hvert_alias (π_ω p))
  have hφ_ω : ∀ p, estSubspaceAod arr W_ω U_ωs p = (paths (π_ω p)).aod := fun p ↦ by
    rw [estSubspaceAod_def]; dsimp only
    rw [← psiDopplerHoriz_def L R Q U_ωs, ← psiDopplerVert_def L R Q U_ωs,
      hWω_horiz, hWω_vert, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    exact estAod_neg_tan_eq hlam hdh hdv (hangle_range (π_ω p)).1 (hangle_range (π_ω p)).2
      (hvert_alias (π_ω p)) (hhoriz_alias (π_ω p))
  have hang₁_inj : Function.Injective fun p ↦
      (estSubspaceEod arr W₁ U_s₁ p, estSubspaceAod arr W₁ U_s₁ p) := by
    intro p q hpq; simp only [hθ₁, hφ₁] at hpq; exact π₁.injective (hang_distinct hpq)
  have hσ₂ : σ₂ = π₂.trans π₁.symm := by
    refine optimalPairing_unique_eq_perm hang₁_inj (π₂.trans π₁.symm) (fun p ↦ ⟨?_, ?_⟩) hopt₂
    · simp [hθ₂, hθ₁]
    · simp [hφ₂, hφ₁]
  have hσ_ω : σ_ω = π_ω.trans π₁.symm := by
    refine optimalPairing_unique_eq_perm hang₁_inj (π_ω.trans π₁.symm) (fun p ↦ ⟨?_, ?_⟩) hopt_ω
    · simp [hθ_ω, hθ₁]
    · simp [hφ_ω, hφ₁]
  have hτ₂ : ∀ p, (pairingMatrix σ₂ *ᵥ estSubspaceDelay arr W₂ U_s₂) p =
      pathDelay arr (paths (π₁ p)) t₂ := fun p ↦ by
    rw [hσ₂, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ((π₂.trans π₁.symm).symm p)]
    · simp [hτ₂_raw]
    · intro q _ hq
      have hne : p ≠ π₁.symm (π₂ q) := fun h ↦
        hq (by rw [Equiv.symm_trans_apply, Equiv.symm_symm, h]; simp)
      simp [pairingMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hk_τ : ∀ p, estDelayRate t₁ t₂ (estSubspaceDelay arr W₁ U_s₁ p)
      ((pairingMatrix σ₂ *ᵥ estSubspaceDelay arr W₂ U_s₂) p) =
      delayRate arr (paths (π₁ p)) := fun p ↦ by
    rw [hτ₁ p, hτ₂ p, pathDelay_def, pathDelay_def]; exact estDelayRate_eq ht12
  have hω_τ : ∀ p, estSubspaceDoppler arr W_ω U_ωs p =
      dopplerShiftFreq arr (paths (π_ω p)) := fun p ↦ by
    rw [estSubspaceDoppler_def]; dsimp only
    rw [hWω_dop, Matrix.diagonal_apply_eq]
    dsimp only [Function.comp_apply]
    simp only [← Complex.ofReal_neg, Complex.ofReal_re]
    rw [mul_right_comm Real.pi]
    exact estDopplerShift_neg_tan_eq hTper (hdoppler_alias (π_ω p))
  have hω : (pairingMatrix σ_ω *ᵥ estSubspaceDoppler arr W_ω U_ωs) +
      arr.firstSubcarrier • (fun p ↦ estDelayRate t₁ t₂ (estSubspaceDelay arr W₁ U_s₁ p)
        ((pairingMatrix σ₂ *ᵥ estSubspaceDelay arr W₂ U_s₂) p)) =
      fun p ↦ dopplerFreq arr (paths (π₁ p)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hk_τ i, hσ_ω]
    simp only [Matrix.mulVec, dotProduct, pairingMatrix_apply]
    rw [Finset.sum_eq_single ((π_ω.trans π₁.symm).symm i)]
    · simp [hω_τ, dopplerShiftFreq_def]
    · intro q _ hq
      have hne : i ≠ π₁.symm (π_ω q) := fun h ↦
        hq (by rw [Equiv.symm_trans_apply, Equiv.symm_symm, h]; simp)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsteer_eq : estSteeringMatrix arr (estSubspaceEod arr W₁ U_s₁)
      (estSubspaceAod arr W₁ U_s₁) = steeringMatrix arr (paths ∘ π₁) := by
    ext ⟨s_h, s_v⟩ p
    simp [estSteeringMatrix_apply, hθ₁ p, hφ₁ p, horizSignature_def, vertSignature_def]
  have hsteer_rank : (steeringMatrix arr (paths ∘ π₁)).rank = P := by
    have heq : steeringMatrix arr (paths ∘ π₁) =
        khatriRaoVandermonde arr.numHoriz arr.numVert
          (fun p ↦ horizSignature arr (paths (π₁ p)))
          (fun p ↦ vertSignature arr (paths (π₁ p))) := by
      ext ⟨s_h, s_v⟩ p; simp
    rw [heq]
    exact rank_khatriRao_vandermonde (by omega) (by omega) (hsig_inj.comp π₁.injective)
  have hc : ∀ p, estLeastSquaresGain arr (estSubspaceEod arr W₁ U_s₁)
      (estSubspaceAod arr W₁ U_s₁) (channelVecAtFreq arr paths t₁ arr.firstSubcarrier) p =
      dopplerGainVec arr paths t₁ (π₁ p) * delayMatrix arr paths t₁ (π₁ p) ⟨0, hNf⟩ := by
    intro p
    rw [estLeastSquaresGain_def, hsteer_eq]
    have hvec : channelVecAtFreq arr paths t₁ arr.firstSubcarrier =
        (steeringMatrix arr (paths ∘ π₁)) *ᵥ
          (fun q ↦ dopplerGainVec arr paths t₁ (π₁ q) *
            delayMatrix arr paths t₁ (π₁ q) ⟨0, hNf⟩) := by
      ext ⟨s_h, s_v⟩
      rw [channelVecAtFreq_eq, ← Equiv.sum_comp π₁, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [WidebandMimoArray.subcarrierFreq_def]; ring
    rw [hvec, Matrix.mulVec_mulVec, pinv_mul_self_of_rank_eq hsteer_rank, Matrix.one_mulVec]
  refine ⟨π₁, fun p ↦ ⟨hτ₁ p, hτ₂ p⟩, hk_τ, fun p ↦ ⟨hθ₁ p, hφ₁ p⟩,
    fun p ↦ congrFun hω p, hc, fun t_τ ↦ ?_⟩
  exact reconstructedChannelMat_eq_channelMat_of_perm arr paths hNf π₁ t₁ t_τ
    hθ₁ hφ₁ hτ₁ hk_τ (fun p ↦ congrFun hω p) hc

private noncomputable def witnessArray : WidebandMimoArray where
  speedOfLight := 3e8
  carrierFreq := 3.5e9
  numHoriz := 8
  numVert := 8
  numSubcarriers := 16
  horizSpacing := 3e8 / (2 * 3.5e9)
  vertSpacing := 3e8 / (2 * 3.5e9)
  firstSubcarrier := 3.5e9
  subcarrierSpacing := 3e4
  samplePeriod := 5e-4
  uePos := ![0, 0, 0]
  speed := 100 / 3
  velElev := 0
  velAzim := 0

private noncomputable def witnessPaths : Fin 2 → PropagationPath
  | 0 => { amplitude := 1, eoa := 0.1, aoa := 0.2, eod := 0.15, aod := 0.25, initDelay := 1e-7 }
  | 1 => { amplitude := 0.5, eoa := -0.2, aoa := 0.5, eod := -0.1, aod := 0.6, initDelay := 3e-7 }

/-- **Unconditional Non-Degenerate Non-Vacuity Witness**: every hypothesis of
`repaired_mdmp_noiseless_exact_prediction` is simultaneously satisfied on the physical
64-antenna 5G array `witnessArray` with 2 distinct paths `witnessPaths`, pencil sizes
`L = R = K = Q = 3`, sample times `t₁ = 0`, `t₂ = 5e-4`, and scrambled subspaces
`U_s₁, U_s₂, U_ωs`. -/
theorem repaired_mdmp_nonvacuity :
    ∃ (arr : WidebandMimoArray) (paths : Fin 2 → PropagationPath) (t₁ t₂ : ℝ)
      (U_s₁ U_s₂ : Matrix (Fin (3 * (3 * 3))) (Fin 2) ℂ)
      (U_ωs : Matrix (Fin (3 * (3 * 3))) (Fin 2) ℂ),
      2 + 1 ≤ 3 ∧ 3 ≤ arr.numHoriz ∧
      2 + 1 ≤ 3 ∧ 3 ≤ arr.numVert ∧
      2 ≤ 3 ∧ 3 ≤ arr.numSubcarriers ∧ 2 ≤ 3 ∧
      arr.IsPhysical ∧ t₁ ≠ t₂ ∧
      Function.Injective (fun p : Fin 2 ↦ ((paths p).eod, (paths p).aod)) ∧
      Function.Injective (fun p : Fin 2 ↦ pathDelay arr (paths p) t₁) ∧
      Function.Injective (fun p : Fin 2 ↦ pathDelay arr (paths p) t₂) ∧
      Function.Injective (fun p : Fin 2 ↦ dopplerShiftFreq arr (paths p)) ∧
      (∀ p, (paths p).eod ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        (paths p).aod ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ p, |arr.subcarrierSpacing * pathDelay arr (paths p) t₁| < 1 / 2 ∧
        |arr.subcarrierSpacing * pathDelay arr (paths p) t₂| < 1 / 2) ∧
      (∀ p, |arr.samplePeriod * dopplerShiftFreq arr (paths p)| < 1 / 2) ∧
      (∀ p, |arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength| < 1 / 2) ∧
      (∀ p, |arr.horizSpacing * Real.cos (paths p).eod * Real.sin (paths p).aod /
        arr.wavelength| < 1 / 2) ∧
      (∃ T₁ : Matrix (Fin 2) (Fin 2) ℂ, IsUnit T₁ ∧
        U_s₁ = (umpTransform (3 * (3 * 3)))ᴴ * mp3dLeftFlat 3 3 3 arr paths t₁ * T₁) ∧
      (∃ T₂ : Matrix (Fin 2) (Fin 2) ℂ, IsUnit T₂ ∧
        U_s₂ = (umpTransform (3 * (3 * 3)))ᴴ * mp3dLeftFlat 3 3 3 arr paths t₂ * T₂) ∧
      (∃ T_ω : Matrix (Fin 2) (Fin 2) ℂ, IsUnit T_ω ∧
        U_ωs = (umpTransform (3 * (3 * 3)))ᴴ * mp3dDopplerLeftFlat 3 3 3 arr paths * T_ω) := by
  let T₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
  let T_ω : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hT₁_unit : IsUnit T₁ :=
    ⟨⟨T₁, diagonal ![1, -Complex.I], by ext i j; fin_cases i <;> fin_cases j <;> simp [T₁],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [T₁]⟩, rfl⟩
  have hTω_unit : IsUnit T_ω :=
    ⟨⟨T_ω, T_ω, by ext i j; fin_cases i <;> fin_cases j <;> simp [T_ω],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [T_ω]⟩, rfl⟩
  let U_s₁ := (umpTransform (3 * (3 * 3)))ᴴ * mp3dLeftFlat 3 3 3 witnessArray witnessPaths 0 * T₁
  let U_s₂ := (umpTransform (3 * (3 * 3)))ᴴ *
    mp3dLeftFlat 3 3 3 witnessArray witnessPaths 5e-4 * (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let U_ωs := (umpTransform (3 * (3 * 3)))ᴴ *
    mp3dDopplerLeftFlat 3 3 3 witnessArray witnessPaths * T_ω
  have hphys : witnessArray.IsPhysical := by
    rw [WidebandMimoArray.isPhysical_def]; simp only [witnessArray]; norm_num
  have hwav : witnessArray.wavelength = 3e8 / 3.5e9 := by
    rw [WidebandMimoArray.wavelength_def]; simp only [witnessArray]
  have hang_dist : Function.Injective fun p : Fin 2 ↦
      ((witnessPaths p).eod, (witnessPaths p).aod) := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first
      | rfl
      | (have h1 := congrArg Prod.fst hpq; simp only [witnessPaths] at h1; norm_num at h1)
  have hdot_bound : ∀ p : Fin 2,
      |(witnessPaths p).rxUnitVec ⬝ᵥ witnessArray.velocityVec| ≤ 100 / 3 := by
    intro p
    have hdot : (witnessPaths p).rxUnitVec ⬝ᵥ witnessArray.velocityVec =
        (100 / 3) * (Real.cos (witnessPaths p).eoa * Real.cos (witnessPaths p).aoa) := by
      simp [PropagationPath.rxUnitVec_def, WidebandMimoArray.velocityVec_def,
        sphericalUnitVec_def, witnessArray, dotProduct, Fin.sum_univ_three]; ring
    rw [hdot, abs_mul, abs_of_pos (by norm_num : (100 / 3 : ℝ) > 0), abs_mul]
    have hprod : |Real.cos (witnessPaths p).eoa| * |Real.cos (witnessPaths p).aoa| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    nlinarith
  have hrate_bound : ∀ p : Fin 2,
      |delayRate witnessArray (witnessPaths p)| ≤ (100 / 3) / 3e8 := by
    intro p; rw [delayRate_def, abs_div, abs_neg]
    simp only [witnessArray, abs_of_pos (by norm_num : (3e8 : ℝ) > 0)]
    exact div_le_div_of_nonneg_right (hdot_bound p) (by norm_num)
  have hdel1_dist : Function.Injective fun p : Fin 2 ↦
      pathDelay witnessArray (witnessPaths p) 0 := by
    intro p q hpq; fin_cases p <;> fin_cases q <;> first | rfl | (
      simp only [pathDelay_def, mul_zero, add_zero, witnessPaths] at hpq; norm_num at hpq)
  have hdel2_dist : Function.Injective fun p : Fin 2 ↦
      pathDelay witnessArray (witnessPaths p) 5e-4 := by
    have h01 : pathDelay witnessArray (witnessPaths 0) 5e-4 <
        pathDelay witnessArray (witnessPaths 1) 5e-4 := by
      have hr0 := (abs_le.mp (hrate_bound 0)).2
      have hr1 := (abs_le.mp (hrate_bound 1)).1
      have h0 : (witnessPaths 0).initDelay = 1e-7 := rfl
      have h1 : (witnessPaths 1).initDelay = 3e-7 := rfl
      rw [pathDelay_def, pathDelay_def, h0, h1]
      nlinarith
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first | rfl | exact absurd hpq (ne_of_lt h01) | exact absurd hpq.symm (ne_of_lt h01)
  have hdop_dist : Function.Injective fun p : Fin 2 ↦
      dopplerShiftFreq witnessArray (witnessPaths p) := by
    have hpi := Real.pi_gt_three
    have hcos1 : Real.cos 0.2 < Real.cos 0.1 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num)
    have hcos2 : Real.cos 0.5 < Real.cos 0.2 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num)
    have hcos_pos : 0 < Real.cos 0.5 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hprod_lt : Real.cos (-0.2) * Real.cos 0.5 < Real.cos 0.1 * Real.cos 0.2 := by
      rw [Real.cos_neg]; nlinarith
    have hdot0 : (witnessPaths 0).rxUnitVec ⬝ᵥ witnessArray.velocityVec =
        (100 / 3) * (Real.cos 0.1 * Real.cos 0.2) := by
      simp [PropagationPath.rxUnitVec_def, WidebandMimoArray.velocityVec_def,
        sphericalUnitVec_def, witnessArray, witnessPaths, dotProduct, Fin.sum_univ_three]
      ring
    have hdot1 : (witnessPaths 1).rxUnitVec ⬝ᵥ witnessArray.velocityVec =
        (100 / 3) * (Real.cos (-0.2) * Real.cos 0.5) := by
      simp [PropagationPath.rxUnitVec_def, WidebandMimoArray.velocityVec_def,
        sphericalUnitVec_def, witnessArray, witnessPaths, dotProduct, Fin.sum_univ_three]
      ring
    have h01 : dopplerShiftFreq witnessArray (witnessPaths 1) <
        dopplerShiftFreq witnessArray (witnessPaths 0) := by
      rw [dopplerShiftFreq_def, dopplerFreq_def, delayRate_def,
        dopplerShiftFreq_def, dopplerFreq_def, delayRate_def, hwav, hdot0, hdot1]
      simp only [witnessArray]
      nlinarith
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first | rfl | exact absurd hpq (ne_of_gt h01) | exact absurd hpq.symm (ne_of_gt h01)
  have hangle_range : ∀ p : Fin 2,
      (witnessPaths p).eod ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      (witnessPaths p).aod ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi := Real.pi_gt_three; intro p
    fin_cases p <;> simp only [witnessPaths, Set.mem_Ioo, Set.mem_Icc] <;> constructor <;>
      constructor <;> linarith
  have hdelay_alias : ∀ p : Fin 2,
      |witnessArray.subcarrierSpacing * pathDelay witnessArray (witnessPaths p) 0| < 1 / 2 ∧
      |witnessArray.subcarrierSpacing * pathDelay witnessArray (witnessPaths p) 5e-4| <
        1 / 2 := by
    intro p; have hrate := hrate_bound p
    have hinit : |(witnessPaths p).initDelay| ≤ 3e-7 := by
      fin_cases p <;> simp only [witnessPaths] <;> norm_num
    have hΔf : witnessArray.subcarrierSpacing = 3e4 := rfl
    constructor
    · rw [pathDelay_def, mul_zero, add_zero, hΔf, abs_mul,
        abs_of_pos (by norm_num : (3e4 : ℝ) > 0)]
      nlinarith
    · rw [pathDelay_def, hΔf, abs_mul, abs_of_pos (by norm_num : (3e4 : ℝ) > 0)]
      have htri := abs_add_le (witnessPaths p).initDelay
        (delayRate witnessArray (witnessPaths p) * 5e-4)
      rw [abs_mul, abs_of_pos (by norm_num : (5e-4 : ℝ) > 0)] at htri
      have hr_le := (abs_le.mp hrate).2
      have hi_le := (abs_le.mp hinit).2
      nlinarith
  have hdoppler_alias : ∀ p : Fin 2,
      |witnessArray.samplePeriod * dopplerShiftFreq witnessArray (witnessPaths p)| < 1 / 2 := by
    intro p; have hd := hdot_bound p; have hrate := hrate_bound p
    have hdop : |dopplerFreq witnessArray (witnessPaths p)| ≤ (100 / 3) / (3e8 / 3.5e9) := by
      rw [dopplerFreq_def, hwav, abs_div, abs_of_pos (by norm_num : (3e8 / 3.5e9 : ℝ) > 0)]
      exact div_le_div_of_nonneg_right hd (by norm_num)
    have hT : witnessArray.samplePeriod = 5e-4 := rfl
    have hf1 : witnessArray.firstSubcarrier = 3.5e9 := rfl
    rw [dopplerShiftFreq_def, hT, hf1, abs_mul, abs_of_pos (by norm_num : (5e-4 : ℝ) > 0)]
    have htri := abs_sub (dopplerFreq witnessArray (witnessPaths p))
      (3.5e9 * delayRate witnessArray (witnessPaths p))
    rw [abs_mul, abs_of_pos (by norm_num : (3.5e9 : ℝ) > 0)] at htri; nlinarith
  have hvert_alias : ∀ p : Fin 2,
      |witnessArray.vertSpacing * Real.sin (witnessPaths p).eod /
        witnessArray.wavelength| < 1 / 2 := by
    intro p; fin_cases p
    · have hsin : |Real.sin 0.15| ≤ |0.15| := Real.abs_sin_le_abs
      rw [abs_of_pos (by norm_num : (0.15 : ℝ) > 0)] at hsin
      rw [hwav]; simp only [witnessArray, witnessPaths]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (3e8 / (2 * 3.5e9) : ℝ) > 0),
        abs_of_pos (by norm_num : (3e8 / 3.5e9 : ℝ) > 0)]; nlinarith
    · have hsin : |Real.sin (-0.1)| ≤ |-0.1| := Real.abs_sin_le_abs
      rw [abs_of_neg (by norm_num : (-0.1 : ℝ) < 0)] at hsin
      rw [hwav]; simp only [witnessArray, witnessPaths]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (3e8 / (2 * 3.5e9) : ℝ) > 0),
        abs_of_pos (by norm_num : (3e8 / 3.5e9 : ℝ) > 0)]; nlinarith
  have hhoriz_alias : ∀ p : Fin 2,
      |witnessArray.horizSpacing * Real.cos (witnessPaths p).eod *
        Real.sin (witnessPaths p).aod / witnessArray.wavelength| < 1 / 2 := by
    intro p; fin_cases p
    · have hcos := Real.abs_cos_le_one 0.15
      have hsin : |Real.sin 0.25| ≤ |0.25| := Real.abs_sin_le_abs
      rw [abs_of_pos (by norm_num : (0.25 : ℝ) > 0)] at hsin
      rw [hwav]; simp only [witnessArray, witnessPaths]
      rw [abs_div, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (3e8 / (2 * 3.5e9) : ℝ) > 0),
        abs_of_pos (by norm_num : (3e8 / 3.5e9 : ℝ) > 0)]
      have hprod : |Real.cos 0.15| * |Real.sin 0.25| ≤ 1 * 0.25 :=
        mul_le_mul hcos hsin (abs_nonneg _) zero_le_one
      nlinarith
    · have hcos := Real.abs_cos_le_one (-0.1)
      have hsin : |Real.sin 0.6| ≤ |0.6| := Real.abs_sin_le_abs
      rw [abs_of_pos (by norm_num : (0.6 : ℝ) > 0)] at hsin
      rw [hwav]; simp only [witnessArray, witnessPaths]
      rw [abs_div, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (3e8 / (2 * 3.5e9) : ℝ) > 0),
        abs_of_pos (by norm_num : (3e8 / 3.5e9 : ℝ) > 0)]
      have hprod : |Real.cos (-0.1)| * |Real.sin 0.6| ≤ 1 * 0.6 :=
        mul_le_mul hcos hsin (abs_nonneg _) zero_le_one
      nlinarith
  exact ⟨witnessArray, witnessPaths, 0, 5e-4, U_s₁, U_s₂, U_ωs, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hphys, by norm_num, hang_dist, hdel1_dist,
    hdel2_dist, hdop_dist, hangle_range, hdelay_alias, hdoppler_alias, hvert_alias, hhoriz_alias,
    ⟨T₁, hT₁_unit, rfl⟩, ⟨1, isUnit_one, rfl⟩, ⟨T_ω, hTω_unit, rfl⟩⟩

end Papers.arxiv_2208_01935
