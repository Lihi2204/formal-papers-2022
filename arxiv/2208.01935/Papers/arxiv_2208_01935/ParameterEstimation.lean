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

public import Papers.arxiv_2208_01935.SubspaceShuffling
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SVD Path-Count Estimation, Simultaneous Pencil Similarity, and Parameter Inversion

This module formalizes the SVD singular-value path-count estimator (`Set:M`), the simultaneous
similarity diagonalization theorems for repaired Algorithms 1 and 2, the closed-form delay,
delay-rate, EOD, AOD, and Doppler parameter inversion laws, and the subscript-swap counterexample
for Eqs. `Estimation_EOD_doppler` and `Estimation_AOD_doppler` (`arXiv:2208.01935v1`,
Sections III.A–B).

## Formalization Notes

- In Eqs. `Estimation_EOD_doppler` and `Estimation_AOD_doppler` (L1205, L1209), the arguments
  `ẑ_{ω_τ, φ, p}` and `ẑ_{ω_τ, θ, p}` are swapped between the EOD and AOD inverse formulas;
  `erratum_doppler_angle_swap_counterexample` exhibits a concrete 1-path failure at
  `(θ, φ) = (0, π / 6)`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2208_01935

/-! ### Section 1: SVD Path-Count Threshold Set `𝔐` (Eq. `Set:M`) -/

/-- Thresholded singular-value index set `𝔐 = {i | γ₁ ≤ |s_i|}` (Eq. `Set:M`, L934). -/
@[expose] noncomputable def pathCountSet {m n : ℕ} (D : Matrix.CompactSVD m n (min m n)) (γ₁ : ℝ) :
    Finset (Fin (min m n)) :=
  Finset.univ.filter fun i ↦ γ₁ ≤ |D.s i|

/-- Definitional expansion of `pathCountSet`. -/
theorem pathCountSet_def {m n : ℕ} (D : Matrix.CompactSVD m n (min m n)) (γ₁ : ℝ) :
    pathCountSet D γ₁ = Finset.univ.filter fun i ↦ γ₁ ≤ |D.s i| :=
  rfl

/-- Under an ordered thin SVD of `A`, any positive threshold `γ₁` below the `A.rank` nonzero
singular values recovers `card(𝔐) = A.rank`. -/
theorem card_pathCountSet_eq_rank {m n : ℕ} {D : Matrix.CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (hSVD : D.IsOrderedThinSVD A) {γ₁ : ℝ} (hγ : 0 < γ₁)
    (hgap : ∀ i : Fin (min m n), (i : ℕ) < A.rank → γ₁ ≤ D.s i) :
    (pathCountSet D γ₁).card = A.rank := by
  have hfilt : pathCountSet D γ₁ = Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.s i := by
    ext i
    simp only [pathCountSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [abs_of_nonneg (hSVD.1.2.2.1 i)]
    exact ⟨fun hle ↦ lt_of_lt_of_le hγ hle,
      fun hpos ↦ hgap i ((hSVD.singularValues_pos_iff_lt_rank i).mp hpos)⟩
  rw [hfilt, hSVD.card_pos_eq_rank]

/-! ### Section 2: Simultaneous Similarity Diagonalization of Repaired Algorithms 1 & 2 -/

/-- Repaired Algorithm 1 delay pencil matrix `Ψ_τ` (Eq. `RealMatrix_delay`, L945). -/
@[expose] noncomputable def psiDelay (L R K : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  umpPencilMatrix K (R * L) U_s

/-- Definitional expansion of `psiDelay`. -/
theorem psiDelay_def (L R K : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) :
    psiDelay L R K U_s = umpPencilMatrix K (R * L) U_s :=
  rfl

/-- Repaired Algorithm 1 horizontal-angle pencil matrix `Ψ_φ` using `Qᴴ S_{left,h} Q U_s`
(repaired Eq. `RealMatrix_EOD_AOD`, L1009). -/
@[expose] noncomputable def psiHoriz (L R K : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  umpPencilMatrix L (K * R)
    (Matrix.reindex (finCongr (by ring : K * (R * L) = L * (K * R))) (Equiv.refl (Fin P))
      ((umpTransform (K * (R * L)))ᴴ * shuffleLeftHorizMat L R K *
        umpTransform (K * (R * L)) * U_s))

/-- Definitional expansion of `psiHoriz`. -/
theorem psiHoriz_def (L R K : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) :
    psiHoriz L R K U_s =
      umpPencilMatrix L (K * R)
        (Matrix.reindex (finCongr (by ring : K * (R * L) = L * (K * R))) (Equiv.refl (Fin P))
          ((umpTransform (K * (R * L)))ᴴ * shuffleLeftHorizMat L R K *
            umpTransform (K * (R * L)) * U_s)) :=
  rfl

/-- Repaired Algorithm 1 vertical-angle pencil matrix `Ψ_θ` using `Qᴴ S_{left,v} Q U_s`
(repaired Eq. `RealMatrix_EOD`, L1016). -/
@[expose] noncomputable def psiVert (L R K : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  umpPencilMatrix R (K * L)
    (Matrix.reindex (finCongr (by ring : K * (R * L) = R * (K * L))) (Equiv.refl (Fin P))
      ((umpTransform (K * (R * L)))ᴴ * shuffleLeftVertMat L R K *
        umpTransform (K * (R * L)) * U_s))

/-- Definitional expansion of `psiVert`. -/
theorem psiVert_def (L R K : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ) :
    psiVert L R K U_s =
      umpPencilMatrix R (K * L)
        (Matrix.reindex (finCongr (by ring : K * (R * L) = R * (K * L))) (Equiv.refl (Fin P))
          ((umpTransform (K * (R * L)))ᴴ * shuffleLeftVertMat L R K *
            umpTransform (K * (R * L)) * U_s)) :=
  rfl

/-- Repaired Algorithm 2 Doppler pencil matrix `Ψ_{ω_τ}` (Eq. `RealMatrix_doppler_f1_kdelay`). -/
@[expose] noncomputable def psiDoppler (L R Q : ℕ) {P : ℕ}
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  psiDelay L R Q U_ωs

/-- Definitional expansion of `psiDoppler`. -/
theorem psiDoppler_def (L R Q : ℕ) {P : ℕ}
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) :
    psiDoppler L R Q U_ωs = psiDelay L R Q U_ωs :=
  rfl

/-- Repaired Algorithm 2 horizontal-angle pencil matrix `Ψ_{ω_τ, φ}`
(repaired Eq. `RealMatrix_EOD_f1_kdelay`). -/
@[expose] noncomputable def psiDopplerHoriz (L R Q : ℕ) {P : ℕ}
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  psiHoriz L R Q U_ωs

/-- Definitional expansion of `psiDopplerHoriz`. -/
theorem psiDopplerHoriz_def (L R Q : ℕ) {P : ℕ}
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) :
    psiDopplerHoriz L R Q U_ωs = psiHoriz L R Q U_ωs :=
  rfl

/-- Repaired Algorithm 2 vertical-angle pencil matrix `Ψ_{ω_τ, θ}`
(repaired Eq. `RealMatrix_AOD_f1_kdelay`). -/
@[expose] noncomputable def psiDopplerVert (L R Q : ℕ) {P : ℕ}
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  psiVert L R Q U_ωs

/-- Definitional expansion of `psiDopplerVert`. -/
theorem psiDopplerVert_def (L R Q : ℕ) {P : ℕ}
    (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ) :
    psiDopplerVert L R Q U_ωs = psiVert L R Q U_ωs :=
  rfl

/-- **Simultaneous Similarity Theorem (repaired Algorithm 1)**: whenever
`U_s = Q_{K R L}ᴴ Ě_2(t) T` with `IsUnit T`, injective shift sub-factors along all three axes,
and non-singular half-angles, `psiDelay`, `psiHoriz`, and `psiVert` are simultaneously similar
via the SAME invertible matrix `T` to `diag(tan(π Δf τ_p(t)))`,
`diag(-tan(π d_h cos θ_p sin φ_p / λ_0))`, and `diag(-tan(π d_v sin θ_p / λ_0))`. -/
theorem alg1_simultaneous_similarity {P L R K : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (arr : WidebandMimoArray) (paths : Fin P → PropagationPath) (t : ℝ)
    (T : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (K * (R * L))) (Fin P) ℂ)
    (hT : IsUnit T)
    (hU : U_s = (umpTransform (K * (R * L)))ᴴ * mp3dLeftFlat L R K arr paths t * T)
    (hInjDelay : Function.Injective
      (selLeftBlock K (R * L) * vandermondeBlock K (R * L) (mp2dLeftFlat L R arr paths)
        (fun p ↦ -2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t)).mulVec)
    (hInjHoriz : Function.Injective
      (selLeftBlock L (K * R) * vandermondeBlock L (K * R) (mpHorizInner R K arr paths t)
        (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength)).mulVec)
    (hInjVert : Function.Injective
      (selLeftBlock R (K * L) * vandermondeBlock R (K * L) (mpVertInner L K arr paths t)
        (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength)).mulVec)
    (hcosDelay : ∀ p, Real.cos (-Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) ≠ 0)
    (hcosHoriz : ∀ p, Real.cos (Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength) ≠ 0)
    (hcosVert : ∀ p, Real.cos (Real.pi * arr.vertSpacing * Real.sin (paths p).eod /
      arr.wavelength) ≠ 0) :
    psiDelay L R K U_s =
      T⁻¹ * diagonal (fun p ↦ (Real.tan (Real.pi * arr.subcarrierSpacing *
        pathDelay arr (paths p) t) : ℂ)) * T ∧
    psiHoriz L R K U_s =
      T⁻¹ * diagonal (fun p ↦ (-Real.tan (Real.pi * arr.horizSpacing *
        Real.cos (paths p).eod * Real.sin (paths p).aod / arr.wavelength) : ℂ)) * T ∧
    psiVert L R K U_s =
      T⁻¹ * diagonal (fun p ↦ (-Real.tan (Real.pi * arr.vertSpacing *
        Real.sin (paths p).eod / arr.wavelength) : ℂ)) * T := by
  have hU_delay : U_s = (umpTransform (K * (R * L)))ᴴ *
      vandermondeBlock K (R * L) (mp2dLeftFlat L R arr paths)
        (fun p ↦ -2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) * T := by
    rw [hU, mp3dLeftFlat_eq_vandermondeBlock_delay]
  have hsimDelay := umpPencilMatrix_eq_similarity_of_basis hK
    (fun p ↦ -2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t)
    (mp2dLeftFlat L R arr paths) T U_s hT hU_delay hInjDelay
    (fun p ↦ by
      have heq : (-2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) / 2 =
          -Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t := by ring
      rw [heq]; exact hcosDelay p)
  have hU_horiz :
      Matrix.reindex (finCongr (by ring : K * (R * L) = L * (K * R))) (Equiv.refl (Fin P))
          ((umpTransform (K * (R * L)))ᴴ * shuffleLeftHorizMat L R K *
            umpTransform (K * (R * L)) * U_s) =
        (umpTransform (L * (K * R)))ᴴ *
          vandermondeBlock L (K * R) (mpHorizInner R K arr paths t)
            (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
              Real.sin (paths p).aod / arr.wavelength) * T := by
    rw [shuffled_subspace_eq (by ring) (shuffleLeftHorizMat L R K)
      (mp3dLeftFlat L R K arr paths t) T U_s hU, shuffleLeftHorizMat_mul_mp3dLeftFlat]
  have hsimHoriz := umpPencilMatrix_eq_similarity_of_basis hL
    (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength)
    (mpHorizInner R K arr paths t) T _ hT hU_horiz hInjHoriz
    (fun p ↦ by
      have heq : (2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength) / 2 =
          Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
            Real.sin (paths p).aod / arr.wavelength := by ring
      rw [heq]; exact hcosHoriz p)
  have hU_vert :
      Matrix.reindex (finCongr (by ring : K * (R * L) = R * (K * L))) (Equiv.refl (Fin P))
          ((umpTransform (K * (R * L)))ᴴ * shuffleLeftVertMat L R K *
            umpTransform (K * (R * L)) * U_s) =
        (umpTransform (R * (K * L)))ᴴ *
          vandermondeBlock R (K * L) (mpVertInner L K arr paths t)
            (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod /
              arr.wavelength) * T := by
    rw [shuffled_subspace_eq (by ring) (shuffleLeftVertMat L R K)
      (mp3dLeftFlat L R K arr paths t) T U_s hU, shuffleLeftVertMat_mul_mp3dLeftFlat]
  have hsimVert := umpPencilMatrix_eq_similarity_of_basis hR
    (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength)
    (mpVertInner L K arr paths t) T _ hT hU_vert hInjVert
    (fun p ↦ by
      have heq : (2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) / 2 =
          Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength := by ring
      rw [heq]; exact hcosVert p)
  refine ⟨?_, ?_, ?_⟩
  · rw [psiDelay_def, hsimDelay]
    refine congr_arg (fun D ↦ T⁻¹ * D * T) (congr_arg Matrix.diagonal (funext fun p ↦ ?_))
    have heq : (-2 * Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) / 2 =
        -(Real.pi * arr.subcarrierSpacing * pathDelay arr (paths p) t) := by ring
    rw [heq, Real.tan_neg, Complex.ofReal_neg, neg_neg]
  · rw [psiHoriz_def, hsimHoriz]
    refine congr_arg (fun D ↦ T⁻¹ * D * T) (congr_arg Matrix.diagonal (funext fun p ↦ ?_))
    have heq : (2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
        Real.sin (paths p).aod / arr.wavelength) / 2 =
        Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength := by ring
    rw [heq]
  · rw [psiVert_def, hsimVert]
    refine congr_arg (fun D ↦ T⁻¹ * D * T) (congr_arg Matrix.diagonal (funext fun p ↦ ?_))
    have heq : (2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) / 2 =
        Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength := by ring
    rw [heq]

/-- **Simultaneous Similarity Theorem (repaired Algorithm 2)**: whenever
`U_{ω,s} = Q_{Q R L}ᴴ Ě_{ω,2} T_ω` with `IsUnit T_ω`, injective shift sub-factors along all
three axes, and non-singular half-angles, `psiDoppler`, `psiDopplerHoriz`, and
`psiDopplerVert` are simultaneously similar via `T_ω` to `diag(-tan(π T ω_{τ_p}))`,
`diag(-tan(π d_h cos θ_p sin φ_p / λ_0))`, and `diag(-tan(π d_v sin θ_p / λ_0))`. -/
theorem alg2_simultaneous_similarity {P L R Q : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hQ : 1 ≤ Q)
    (arr : WidebandMimoArray) (paths : Fin P → PropagationPath)
    (T_ω : Matrix (Fin P) (Fin P) ℂ) (U_ωs : Matrix (Fin (Q * (R * L))) (Fin P) ℂ)
    (hT : IsUnit T_ω)
    (hU : U_ωs = (umpTransform (Q * (R * L)))ᴴ * mp3dDopplerLeftFlat L R Q arr paths * T_ω)
    (hInjDoppler : Function.Injective
      (selLeftBlock Q (R * L) * vandermondeBlock Q (R * L) (mp2dLeftFlat L R arr paths)
        (fun p ↦ 2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod)).mulVec)
    (hInjHoriz : Function.Injective
      (selLeftBlock L (Q * R) * vandermondeBlock L (Q * R) (mpDopplerHorizInner R Q arr paths)
        (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength)).mulVec)
    (hInjVert : Function.Injective
      (selLeftBlock R (Q * L) * vandermondeBlock R (Q * L) (mpDopplerVertInner L Q arr paths)
        (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength)).mulVec)
    (hcosDoppler : ∀ p, Real.cos
      (Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) ≠ 0)
    (hcosHoriz : ∀ p, Real.cos (Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength) ≠ 0)
    (hcosVert : ∀ p, Real.cos (Real.pi * arr.vertSpacing * Real.sin (paths p).eod /
      arr.wavelength) ≠ 0) :
    psiDoppler L R Q U_ωs =
      T_ω⁻¹ * diagonal (fun p ↦ (-Real.tan (Real.pi * dopplerShiftFreq arr (paths p) *
        arr.samplePeriod) : ℂ)) * T_ω ∧
    psiDopplerHoriz L R Q U_ωs =
      T_ω⁻¹ * diagonal (fun p ↦ (-Real.tan (Real.pi * arr.horizSpacing *
        Real.cos (paths p).eod * Real.sin (paths p).aod / arr.wavelength) : ℂ)) * T_ω ∧
    psiDopplerVert L R Q U_ωs =
      T_ω⁻¹ * diagonal (fun p ↦ (-Real.tan (Real.pi * arr.vertSpacing *
        Real.sin (paths p).eod / arr.wavelength) : ℂ)) * T_ω := by
  have hU_dop : U_ωs = (umpTransform (Q * (R * L)))ᴴ *
      vandermondeBlock Q (R * L) (mp2dLeftFlat L R arr paths)
        (fun p ↦ 2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) * T_ω := by
    rw [hU, mp3dDopplerLeftFlat_eq_vandermondeBlock_doppler]
  have hsimDop := umpPencilMatrix_eq_similarity_of_basis hQ
    (fun p ↦ 2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod)
    (mp2dLeftFlat L R arr paths) T_ω U_ωs hT hU_dop hInjDoppler
    (fun p ↦ by
      have heq : (2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) / 2 =
          Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod := by ring
      rw [heq]; exact hcosDoppler p)
  have hU_horiz :
      Matrix.reindex (finCongr (by ring : Q * (R * L) = L * (Q * R))) (Equiv.refl (Fin P))
          ((umpTransform (Q * (R * L)))ᴴ * shuffleLeftHorizMat L R Q *
            umpTransform (Q * (R * L)) * U_ωs) =
        (umpTransform (L * (Q * R)))ᴴ *
          vandermondeBlock L (Q * R) (mpDopplerHorizInner R Q arr paths)
            (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
              Real.sin (paths p).aod / arr.wavelength) * T_ω := by
    rw [shuffled_subspace_eq (by ring) (shuffleLeftHorizMat L R Q)
      (mp3dDopplerLeftFlat L R Q arr paths) T_ω U_ωs hU,
      shuffleLeftHorizMat_mul_mp3dDopplerLeftFlat]
  have hsimHoriz := umpPencilMatrix_eq_similarity_of_basis hL
    (fun p ↦ 2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
      Real.sin (paths p).aod / arr.wavelength)
    (mpDopplerHorizInner R Q arr paths) T_ω _ hT hU_horiz hInjHoriz
    (fun p ↦ by
      have heq : (2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength) / 2 =
          Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
            Real.sin (paths p).aod / arr.wavelength := by ring
      rw [heq]; exact hcosHoriz p)
  have hU_vert :
      Matrix.reindex (finCongr (by ring : Q * (R * L) = R * (Q * L))) (Equiv.refl (Fin P))
          ((umpTransform (Q * (R * L)))ᴴ * shuffleLeftVertMat L R Q *
            umpTransform (Q * (R * L)) * U_ωs) =
        (umpTransform (R * (Q * L)))ᴴ *
          vandermondeBlock R (Q * L) (mpDopplerVertInner L Q arr paths)
            (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) *
          T_ω := by
    rw [shuffled_subspace_eq (by ring) (shuffleLeftVertMat L R Q)
      (mp3dDopplerLeftFlat L R Q arr paths) T_ω U_ωs hU,
      shuffleLeftVertMat_mul_mp3dDopplerLeftFlat]
  have hsimVert := umpPencilMatrix_eq_similarity_of_basis hR
    (fun p ↦ 2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength)
    (mpDopplerVertInner L Q arr paths) T_ω _ hT hU_vert hInjVert
    (fun p ↦ by
      have heq : (2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) / 2 =
          Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength := by ring
      rw [heq]; exact hcosVert p)
  refine ⟨?_, ?_, ?_⟩
  · rw [psiDoppler_def, psiDelay_def, hsimDop]
    refine congr_arg (fun D ↦ T_ω⁻¹ * D * T_ω) (congr_arg Matrix.diagonal (funext fun p ↦ ?_))
    have heq : (2 * Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod) / 2 =
        Real.pi * dopplerShiftFreq arr (paths p) * arr.samplePeriod := by ring
    rw [heq]
  · rw [psiDopplerHoriz_def, psiHoriz_def, hsimHoriz]
    refine congr_arg (fun D ↦ T_ω⁻¹ * D * T_ω) (congr_arg Matrix.diagonal (funext fun p ↦ ?_))
    have heq : (2 * Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
        Real.sin (paths p).aod / arr.wavelength) / 2 =
        Real.pi * arr.horizSpacing * Real.cos (paths p).eod *
          Real.sin (paths p).aod / arr.wavelength := by ring
    rw [heq]
  · rw [psiDopplerVert_def, psiVert_def, hsimVert]
    refine congr_arg (fun D ↦ T_ω⁻¹ * D * T_ω) (congr_arg Matrix.diagonal (funext fun p ↦ ?_))
    have heq : (2 * Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength) / 2 =
        Real.pi * arr.vertSpacing * Real.sin (paths p).eod / arr.wavelength := by ring
    rw [heq]

/-! ### Section 3: Parameter Inversion Formulas and Subscript-Swap Erratum -/

/-- Path delay inversion formula `τ̂ = arctan(z) / (π Δf)` (Eq. `Estimation_delay`, L958). -/
@[expose] noncomputable def estDelay (Δf z : ℝ) : ℝ :=
  Real.arctan z / (Real.pi * Δf)

/-- Definitional expansion of `estDelay`. -/
theorem estDelay_def (Δf z : ℝ) : estDelay Δf z = Real.arctan z / (Real.pi * Δf) :=
  rfl

/-- Delay changing rate estimator `k̂_τ = (τ₂ - τ₁) / (t₂ - t₁)`
(Eq. `Estimation_kdelay`, L964). -/
@[expose] noncomputable def estDelayRate (t₁ t₂ τ₁ τ₂ : ℝ) : ℝ :=
  (τ₂ - τ₁) / (t₂ - t₁)

/-- Definitional expansion of `estDelayRate`. -/
theorem estDelayRate_def (t₁ t₂ τ₁ τ₂ : ℝ) : estDelayRate t₁ t₂ τ₁ τ₂ = (τ₂ - τ₁) / (t₂ - t₁) :=
  rfl

/-- Repaired EOD inversion formula `θ̂ = arcsin(arctan(-z) λ_0 / (π d_v))`
(repaired Eq. `Estimation_EOD`, L1048). -/
@[expose] noncomputable def estEod (lam0 d_v z : ℝ) : ℝ :=
  Real.arcsin (Real.arctan (-z) * lam0 / (Real.pi * d_v))

/-- Definitional expansion of `estEod`. -/
theorem estEod_def (lam0 d_v z : ℝ) :
    estEod lam0 d_v z = Real.arcsin (Real.arctan (-z) * lam0 / (Real.pi * d_v)) :=
  rfl

/-- Repaired AOD inversion formula `φ̂ = arcsin(arctan(-z_φ) λ_0 / (π d_h cos(θ̂)))`
(repaired Eq. `Estimation_AOD`, L1052). -/
@[expose] noncomputable def estAod (lam0 d_h d_v z_φ z_θ : ℝ) : ℝ :=
  Real.arcsin (Real.arctan (-z_φ) * lam0 / (Real.pi * d_h * Real.cos (estEod lam0 d_v z_θ)))

/-- Definitional expansion of `estAod`. -/
theorem estAod_def (lam0 d_h d_v z_φ z_θ : ℝ) :
    estAod lam0 d_h d_v z_φ z_θ =
      Real.arcsin (Real.arctan (-z_φ) * lam0 / (Real.pi * d_h * Real.cos (estEod lam0 d_v z_θ))) :=
  rfl

/-- Effective Doppler shift inversion formula `ω̂_τ = -(arctan(z) / (π T))`
(Eq. `Estimation_doppler_f1_kdelay`, L1167). -/
@[expose] noncomputable def estDopplerShift (T_s z : ℝ) : ℝ :=
  -(Real.arctan z / (Real.pi * T_s))

/-- Definitional expansion of `estDopplerShift`. -/
theorem estDopplerShift_def (T_s z : ℝ) :
    estDopplerShift T_s z = -(Real.arctan z / (Real.pi * T_s)) :=
  rfl

private lemma arctan_tan_of_pi_mul_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    Real.arctan (Real.tan (Real.pi * x)) = Real.pi * x := by
  rw [abs_lt] at hx
  have hpi := Real.pi_pos
  refine Real.arctan_tan ?_ ?_ <;> nlinarith

/-- Exact delay recovery under the Nyquist non-aliasing bound `|Δf * τ| < 1 / 2`. -/
theorem estDelay_tan_eq {Δf τ : ℝ} (hΔf : 0 < Δf) (halias : |Δf * τ| < 1 / 2) :
    estDelay Δf (Real.tan (Real.pi * Δf * τ)) = τ := by
  rw [estDelay_def, show Real.pi * Δf * τ = Real.pi * (Δf * τ) by ring,
    arctan_tan_of_pi_mul_abs_lt_half halias]
  have hne : Real.pi * Δf ≠ 0 := mul_ne_zero Real.pi_ne_zero (ne_of_gt hΔf)
  field_simp [hne]

/-- Exact delay changing rate recovery from two distinct sample times `t₁ ≠ t₂`. -/
theorem estDelayRate_eq {t₁ t₂ τ₀ k_τ : ℝ} (ht : t₁ ≠ t₂) :
    estDelayRate t₁ t₂ (τ₀ + k_τ * t₁) (τ₀ + k_τ * t₂) = k_τ := by
  rw [estDelayRate_def]
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  field_simp [hne]; ring

/-- Exact EOD recovery under `|d_v * sin θ / λ_0| < 1 / 2` and `θ ∈ [-π / 2, π / 2]`. -/
theorem estEod_neg_tan_eq {lam0 d_v θ : ℝ} (hlam : 0 < lam0) (hd : 0 < d_v)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (halias : |d_v * Real.sin θ / lam0| < 1 / 2) :
    estEod lam0 d_v (-Real.tan (Real.pi * d_v * Real.sin θ / lam0)) = θ := by
  rw [estEod_def, neg_neg, show Real.pi * d_v * Real.sin θ / lam0 =
    Real.pi * (d_v * Real.sin θ / lam0) by ring, arctan_tan_of_pi_mul_abs_lt_half halias]
  have hpi := Real.pi_ne_zero
  have hlamne := ne_of_gt hlam
  have hdne := ne_of_gt hd
  have harg : Real.pi * (d_v * Real.sin θ / lam0) * lam0 / (Real.pi * d_v) = Real.sin θ := by
    field_simp [hpi, hlamne, hdne]
  rw [harg, Real.arcsin_sin hθ.1 hθ.2]

/-- Exact AOD recovery under `|d_v * sin θ / λ_0| < 1 / 2`,
`|d_h * cos θ * sin φ / λ_0| < 1 / 2`, `θ ∈ (-π / 2, π / 2)`, and `φ ∈ [-π / 2, π / 2]`. -/
theorem estAod_neg_tan_eq {lam0 d_h d_v θ φ : ℝ} (hlam : 0 < lam0) (hdh : 0 < d_h) (hdv : 0 < d_v)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (halias_v : |d_v * Real.sin θ / lam0| < 1 / 2)
    (halias_h : |d_h * Real.cos θ * Real.sin φ / lam0| < 1 / 2) :
    estAod lam0 d_h d_v (-Real.tan (Real.pi * d_h * Real.cos θ * Real.sin φ / lam0))
      (-Real.tan (Real.pi * d_v * Real.sin θ / lam0)) = φ := by
  rw [estAod_def, estEod_neg_tan_eq hlam hdv (Set.Ioo_subset_Icc_self hθ) halias_v, neg_neg,
    show Real.pi * d_h * Real.cos θ * Real.sin φ / lam0 =
      Real.pi * (d_h * Real.cos θ * Real.sin φ / lam0) by ring,
    arctan_tan_of_pi_mul_abs_lt_half halias_h]
  have hpi := Real.pi_ne_zero
  have hlamne := ne_of_gt hlam
  have hdhne := ne_of_gt hdh
  have hcosne : Real.cos θ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo hθ)
  have harg : Real.pi * (d_h * Real.cos θ * Real.sin φ / lam0) * lam0 /
      (Real.pi * d_h * Real.cos θ) = Real.sin φ := by
    field_simp [hpi, hlamne, hdhne, hcosne]
  rw [harg, Real.arcsin_sin hφ.1 hφ.2]

/-- Exact effective Doppler shift recovery under `|T * ω_τ| < 1 / 2`. -/
theorem estDopplerShift_neg_tan_eq {T_s ω_τ : ℝ} (hT : 0 < T_s) (halias : |T_s * ω_τ| < 1 / 2) :
    estDopplerShift T_s (-Real.tan (Real.pi * T_s * ω_τ)) = ω_τ := by
  rw [estDopplerShift_def, Real.arctan_neg, show Real.pi * T_s * ω_τ =
    Real.pi * (T_s * ω_τ) by ring,
    arctan_tan_of_pi_mul_abs_lt_half halias]
  have hne : Real.pi * T_s ≠ 0 := mul_ne_zero Real.pi_ne_zero (ne_of_gt hT)
  field_simp [hne]

/-- Counterexample showing that the literal subscript-swapped Eqs. `Estimation_EOD_doppler` and
`Estimation_AOD_doppler` (L1205, L1209), which pass `ẑ_{ω_τ, φ, p}` to `estEod` and
`ẑ_{ω_τ, θ, p}` to `estAod`, fail to recover `(θ, φ) = (0, π / 6)` on a physical half-wavelength
array even after fixing the tangent signs. -/
theorem erratum_doppler_angle_swap_counterexample :
    ∃ (lam0 d_h d_v θ φ : ℝ),
      0 < lam0 ∧ 0 < d_h ∧ 0 < d_v ∧
      θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      |d_v * Real.sin θ / lam0| < 1 / 2 ∧
      |d_h * Real.cos θ * Real.sin φ / lam0| < 1 / 2 ∧
      let z_θ := -Real.tan (Real.pi * d_v * Real.sin θ / lam0)
      let z_φ := -Real.tan (Real.pi * d_h * Real.cos θ * Real.sin φ / lam0)
      estEod lam0 d_v z_φ ≠ θ ∧ estAod lam0 d_h d_v z_θ z_φ ≠ φ := by
  refine ⟨1, 1 / 2, 1 / 2, 0, Real.pi / 6, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_⟩
  · have hpi := Real.pi_pos; constructor <;> linarith
  · have hpi := Real.pi_pos; constructor <;> linarith
  · simp
  · rw [Real.cos_zero, Real.sin_pi_div_six]; norm_num
  · dsimp only
    have hz_θ : -Real.tan (Real.pi * (1 / 2) * Real.sin 0 / 1) = 0 := by simp
    have hz_φ : -Real.tan (Real.pi * (1 / 2) * Real.cos 0 * Real.sin (Real.pi / 6) / 1) = -1 := by
      rw [Real.cos_zero, Real.sin_pi_div_six]
      have harg : Real.pi * (1 / 2) * 1 * (1 / 2) / 1 = Real.pi / 4 := by ring
      rw [harg, Real.tan_pi_div_four]
    rw [hz_θ, hz_φ]
    have hswap_eod : estEod 1 (1 / 2) (-1) = Real.pi / 6 := by
      rw [estEod_def, neg_neg, Real.arctan_one]
      have harg : Real.pi / 4 * 1 / (Real.pi * (1 / 2)) = 1 / 2 := by
        field_simp [Real.pi_ne_zero]; ring
      have hpi := Real.pi_pos
      rw [harg, ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
    have hswap_aod : estAod 1 (1 / 2) (1 / 2) 0 (-1) = 0 := by
      rw [estAod_def, hswap_eod, neg_zero, Real.arctan_zero]; simp
    rw [hswap_eod, hswap_aod]
    exact ⟨ne_of_gt (div_pos Real.pi_pos (by norm_num)),
      ne_of_lt (div_pos Real.pi_pos (by norm_num))⟩

end Papers.arxiv_2208_01935
