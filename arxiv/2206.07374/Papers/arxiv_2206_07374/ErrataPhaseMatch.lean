module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.ChannelMatrixDefs
public import Papers.arxiv_2206_07374.CoulombChargeDefs

import Papers.arxiv_2206_07374.AdiabaticPerturbation
import Papers.arxiv_2206_07374.CoulombAsymptotics
import Papers.arxiv_2206_07374.Errata
import Papers.arxiv_2206_07374.Stage2DiagonalODE
import Papers.arxiv_2206_07374.Stage2Waves
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Concrete Three-Body Coulomb Unmatched Diagonal Amplitude Counterexample

Formalization under standard Lean axioms of the Discrepancy 3 phase-matching counterexample on the
concrete non-commuting two-channel three-body Coulomb system (`c = ![1, 0, 0]`, degrees `0` and
`2`), documented in `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`):
- Setting the leading diagonal amplitude to the identity $\mathbb{Z}_0^\pm = \mathbb{I}$ leaves a
  non-decaying $O(1)$ phase mismatch whenever $\ell_0 < L_0 < \ell_2$, preventing
  $\hat{\mathbb{U}}^\pm - \hat{\mathbb{U}}_0^\pm$ and $\mathbb{F} - \mathbb{F}_0$ from tending to
  $0$ as $R \to \infty$ (`threeBody_unmatched_Z0_not_equiv_stage1Shifted`).

## Main declarations

* `threeBody_unmatched_Z0_not_equiv_stage1Shifted`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 562, 566, 595, `Eqs. hat U-hatU-0`, `as-as`):
  `threeBody_unmatched_Z0_not_equiv_stage1Shifted`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2206_07374

private lemma effectiveOrbitalL_strictMonoOn : StrictMonoOn effectiveOrbitalL (Ici (0 : ℝ)) := by
  intro a ha b _hb hab
  rw [effectiveOrbitalL_def, effectiveOrbitalL_def]
  have hlt : √(1 / 4 + a) < √(1 / 4 + b) :=
    Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp ha]) (by linarith)
  linarith

private lemma unmatched_Z0_not_tendsto_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (U_coup : (ι → ℂ) → ℝ → Matrix ι ι ℂ)
    (U_diag : ℝ → Matrix ι ι ℂ) (U_shift : ℝ → Matrix ι ι ℂ)
    {z0 : ι → ℂ} (K₀ : ι) (hz0_ne : z0 K₀ ≠ 1)
    (hmatch : (fun R : ℝ ↦ U_coup z0 R - U_shift R) =O[atTop] (fun R : ℝ ↦ R⁻¹))
    (hentry : ∀ R : ℝ, (U_coup (fun _ ↦ 1) R - U_coup z0 R) K₀ K₀ =
      (1 - z0 K₀) * U_diag R K₀ K₀)
    (hge : ∀ᶠ R : ℝ in atTop, ‖partialWavePrefactor (deg K₀)‖ / 2 ≤ ‖U_diag R K₀ K₀‖) :
    ¬ Tendsto (fun R : ℝ ↦ U_coup (fun _ ↦ 1) R - U_shift R) atTop (𝓝 0) := by
  intro htend
  have hdiff := htend.sub (hmatch.trans_tendsto tendsto_inv_atTop_zero)
  rw [sub_zero] at hdiff
  have hentry_tend : Tendsto (fun R : ℝ ↦ (U_coup (fun _ ↦ 1) R - U_coup z0 R) K₀ K₀)
      atTop (𝓝 0) :=
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hdiff K₀)) K₀).congr fun R ↦ by
      simp only [Matrix.sub_apply]; ring
  set γ : ℝ := ‖1 - z0 K₀‖ * (‖partialWavePrefactor (deg K₀)‖ / 2)
  have hγ_pos : 0 < γ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz0_ne.symm))
      (half_pos (partialWavePrefactor_norm_pos (deg K₀)))
  obtain ⟨R, hlt, hgeR⟩ :=
    ((hentry_tend.eventually (Metric.ball_mem_nhds 0 hγ_pos)).and hge).exists
  rw [dist_zero_right, hentry R, norm_mul] at hlt
  have hlow : γ ≤ ‖1 - z0 K₀‖ * ‖U_diag R K₀ K₀‖ :=
    mul_le_mul_of_nonneg_left hgeR (norm_nonneg _)
  linarith

/-- Concrete three-body Coulomb counterexample for Discrepancy 3 (`Eqs. hat U-hatU-0`, `as-as`,
`3B-Coulomb-en.tex:562,566,595`): on the non-commuting two-channel three-body Coulomb system
($k_0 = 0, k_1 = 2$), the effective orbital parameter satisfies $\ell_0 < L_0 < \ell_2$, so
`phaseMatchedZ0Plus deg d1 0 ≠ 1` and `phaseMatchedZ0Minus deg d1 0 ≠ 1`; consequently, setting
$\mathbb{Z}_0^\pm = \mathbb{I}$ (`z0 = fun _ ↦ 1`) prevents $\hat{\mathbb{U}}^+ -
\hat{\mathbb{U}}_0^+$, $\hat{\mathbb{U}}^- - \hat{\mathbb{U}}_0^-$, and
$\mathbb{F} - \mathbb{F}_0$ from tending to $0$ as $R \to \infty$. -/
theorem threeBody_unmatched_Z0_not_equiv_stage1Shifted :
    ∃ (K₀ K₁ : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ)
      (W : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ → Fin 2 → ℝ),
      let modes : Fin 2 → ℕ := ![K₀, K₁]
      let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
      let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
        ![1, 0, 0] modes
      let L := centrifugalMatrix deg
      let d1 := firstOrderEigenvalue V L
      let A := adiabaticConnection V L d
      completeHypersphericalHarmonics.deg K₀ = 0 ∧
      completeHypersphericalHarmonics.deg K₁ = 2 ∧
      IsAdiabaticDiagonalization C L V d W D ∧
      hyperEll (deg 0) < effectiveOrbitalL (d1 0) ∧
      effectiveOrbitalL (d1 0) < hyperEll (deg 1) ∧
      phaseMatchedZ0Plus deg d1 0 ≠ 1 ∧
      phaseMatchedZ0Minus deg d1 0 ≠ 1 ∧
      ∀ {P : ℝ}, 0 < P →
        ¬ Tendsto (fun R : ℝ ↦
            coupledCoulombWavePlus deg A d d1 P (fun _ ↦ 1) R -
              stage1ShiftedWavePlus deg d P R) atTop (𝓝 0) ∧
        ¬ Tendsto (fun R : ℝ ↦
            coupledCoulombWaveMinus deg A d d1 P (fun _ ↦ 1) R -
              stage1ShiftedWaveMinus deg d P R) atTop (𝓝 0) ∧
        ¬ Tendsto (fun R : ℝ ↦
            coulombScatteringAsymp deg V W A d d1 (fun _ ↦ 1) (fun _ ↦ 1) 0 P R -
              stage1ShiftedScattering deg V d 0 P R) atTop (𝓝 0) := by
  obtain ⟨K₀, K₁, V, d, W, D, hdeg₀, hdeg₁, _, hC, hCL_ne, _, hV, hdiag, hadiab, _⟩ :=
    exists_threeBody_coulomb_noncommuting_asymptotics
  set modes : Fin 2 → ℕ := ![K₀, K₁]
  set deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
  set C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
    ![1, 0, 0] modes
  set L := centrifugalMatrix deg
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  change C.IsHermitian at hC
  change C * L ≠ L * C at hCL_ne
  change Vᴴ * C * V = Matrix.diagonal (fun K ↦ (d K : ℂ)) at hdiag
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hdeg0_val : deg 0 = 0 := hdeg₀
  have hdeg1_val : deg 1 = 2 := hdeg₁
  have hell0 : hyperEll (deg 0) = 3 / 2 := by rw [hdeg0_val, hyperEll_def]; ring
  have hell1 : hyperEll (deg 1) = 7 / 2 := by rw [hdeg1_val, hyperEll_def]; ring
  have hC01_ne : C 0 1 ≠ 0 := by
    intro h01
    have h10 : C 1 0 = 0 := by
      have hh : star (C 1 0) = C 0 1 := hC.apply 0 1
      rw [h01] at hh
      exact star_eq_zero.mp hh
    have hC_diag : C = Matrix.diagonal (fun i ↦ C i i) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    apply hCL_ne
    rw [hC_diag, show L = centrifugalMatrix deg from rfl, centrifugalMatrix_def]
    exact sub_eq_zero.mp (commutator_diagonal_diagonal _ _)
  have hC10_ne : C 1 0 ≠ 0 := by
    intro h10
    apply hC01_ne
    have hh : star (C 0 1) = C 1 0 := hC.apply 1 0
    rw [h10] at hh
    exact star_eq_zero.mp hh
  have hCV : C * V = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) := by
    calc C * V = (V * Vᴴ) * (C * V) := by rw [hVV, Matrix.one_mul]
      _ = V * (Vᴴ * C * V) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) := by rw [hdiag]
  have hnorm_sum : ‖V 0 0‖ ^ 2 + ‖V 1 0‖ ^ 2 = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hVV' 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.add_re] at h00
    have hmul_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hmul_re, hmul_re] at h00
    exact h00
  have hV00_ne : V 0 0 ≠ 0 := by
    intro h0
    have hr0 := congrFun (congrFun hCV 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h0,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul, zero_add]
      at hr0
    have hV10_zero : V 1 0 = 0 := (mul_eq_zero.mp hr0).resolve_left hC01_ne
    rw [h0, hV10_zero, norm_zero] at hnorm_sum
    norm_num at hnorm_sum
  have hV10_ne : V 1 0 ≠ 0 := by
    intro h1
    have hr1 := congrFun (congrFun hCV 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h1,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul, add_zero]
      at hr1
    have hV00_zero : V 0 0 = 0 := (mul_eq_zero.mp hr1).resolve_left hC10_ne
    rw [hV00_zero, h1, norm_zero] at hnorm_sum
    norm_num at hnorm_sum
  have hd1_val : d1 0 = (15 / 4 : ℝ) * ‖V 0 0‖ ^ 2 + (63 / 4 : ℝ) * ‖V 1 0‖ ^ 2 := by
    dsimp only [d1]
    rw [firstOrderEigenvalue_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, L,
      centrifugalMatrix_apply_same, centrifugalMatrix_apply_ne deg (by decide : (0 : Fin 2) ≠ 1),
      centrifugalMatrix_apply_ne deg (by decide : (1 : Fin 2) ≠ 0),
      hell0, hell1, mul_zero, add_zero, zero_add]
    have hterm : ∀ (c : ℝ) (z : ℂ), (star z * (c : ℂ) * z).re = c * ‖z‖ ^ 2 := fun c z ↦ by
      have heq : star z * (c : ℂ) * z = (c : ℂ) * (z * star z) := by ring
      rw [heq, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [Complex.add_re,
      show (((3 / 2 : ℝ) * (3 / 2 + 1) : ℝ) : ℂ) = ((15 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (((7 / 2 : ℝ) * (7 / 2 + 1) : ℝ) : ℂ) = ((63 / 4 : ℝ) : ℂ) by push_cast; ring,
      hterm (15 / 4) (V 0 0), hterm (63 / 4) (V 1 0)]
  have hV00_pos : 0 < ‖V 0 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV00_ne)
  have hV10_pos : 0 < ‖V 1 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV10_ne)
  have hd1_gt : (3 / 2 : ℝ) * (3 / 2 + 1) < d1 0 := by nlinarith [hd1_val, hnorm_sum]
  have hd1_lt : d1 0 < (7 / 2 : ℝ) * (7 / 2 + 1) := by nlinarith [hd1_val, hnorm_sum]
  have hd1_all : ∀ K : Fin 2, 0 ≤ d1 K :=
    fun K ↦ firstOrderEigenvalue_nonneg V (centrifugalMatrix_posSemidef deg) K
  have hL_gt : hyperEll (deg 0) < effectiveOrbitalL (d1 0) := by
    rw [hell0, ← effectiveOrbitalL_mul_add_one (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact effectiveOrbitalL_strictMonoOn (by norm_num) (hd1_all 0) hd1_gt
  have hL_lt : effectiveOrbitalL (d1 0) < hyperEll (deg 1) := by
    rw [hell1, ← effectiveOrbitalL_mul_add_one (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact effectiveOrbitalL_strictMonoOn (hd1_all 0) (by norm_num) hd1_lt
  set φ : ℝ := (effectiveOrbitalL (d1 0) - hyperEll (deg 0)) * Real.pi / 2
  have hφ_pos : 0 < φ := by
    dsimp only [φ]
    exact div_pos (mul_pos (sub_pos.mpr hL_gt) Real.pi_pos) two_pos
  have hφ_lt_pi : φ < Real.pi := by
    dsimp only [φ]
    have hdiff_lt : effectiveOrbitalL (d1 0) - hyperEll (deg 0) < 2 := by
      linarith [hell0, hell1, hL_lt]
    have h1 : (effectiveOrbitalL (d1 0) - hyperEll (deg 0)) * Real.pi < 2 * Real.pi :=
      mul_lt_mul_of_pos_right hdiff_lt Real.pi_pos
    linarith
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  have hz0p_ne : phaseMatchedZ0Plus deg d1 0 ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    rw [phaseMatchedZ0Plus_def,
      show Complex.I * ((effectiveOrbitalL (d1 0) - hyperEll (deg 0) : ℝ) : ℂ) * Real.pi / 2 =
        (φ : ℂ) * Complex.I by dsimp only [φ]; push_cast; ring,
      Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one,
      add_zero, zero_add] at him
    exact hsin_pos.ne' him
  have hz0m_ne : phaseMatchedZ0Minus deg d1 0 ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    rw [phaseMatchedZ0Minus_def,
      show -Complex.I * ((effectiveOrbitalL (d1 0) - hyperEll (deg 0) : ℝ) : ℂ) * Real.pi / 2 =
        ((-φ : ℝ) : ℂ) * Complex.I by dsimp only [φ]; push_cast; ring,
      Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.sin_neg,
      mul_zero, mul_one, add_zero, zero_add] at him
    linarith
  refine ⟨K₀, K₁, V, d, W, D, hdeg₀, hdeg₁, hadiab, hL_gt, hL_lt, hz0p_ne, hz0m_ne,
    fun {P} hP ↦ ?_⟩
  have hplus_no : ¬ Tendsto (fun R : ℝ ↦
      coupledCoulombWavePlus deg A d d1 P (fun _ ↦ 1) R -
        stage1ShiftedWavePlus deg d P R) atTop (𝓝 0) := by
    refine unmatched_Z0_not_tendsto_aux deg (coupledCoulombWavePlus deg A d d1 P)
      (diagCoulombWavePlus deg d d1 P) (stage1ShiftedWavePlus deg d P) 0 hz0p_ne
      (coupledCoulombWavePlus_equiv_stage1Shifted deg A d d1 hd1_all hP) (fun R ↦ ?_)
      (diagCoulombWavePlus_eventually_norm_ge deg d d1 0 (hd1_all 0) hP)
    have hU_eq : diagCoulombWavePlus deg d d1 P R =
        Matrix.diagonal fun i ↦ diagCoulombWavePlus deg d d1 P R i i := by
      ext i j; by_cases hij : i = j <;> simp [diagCoulombWavePlus_def, hij]
    simp only [Matrix.sub_apply, coupledCoulombWavePlus_def]
    rw [hU_eq, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp only [coupledAmplitudePlus_def, firstOrderAmplitudePlus_def,
      firstOrderAmplitude_def, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.of_apply, ↓reduceIte, smul_zero, add_zero]
    ring
  have hminus_no : ¬ Tendsto (fun R : ℝ ↦
      coupledCoulombWaveMinus deg A d d1 P (fun _ ↦ 1) R -
        stage1ShiftedWaveMinus deg d P R) atTop (𝓝 0) := by
    refine unmatched_Z0_not_tendsto_aux deg (coupledCoulombWaveMinus deg A d d1 P)
      (diagCoulombWaveMinus deg d d1 P) (stage1ShiftedWaveMinus deg d P) 0 hz0m_ne
      (coupledCoulombWaveMinus_equiv_stage1Shifted deg A d d1 hd1_all hP) (fun R ↦ ?_)
      (diagCoulombWaveMinus_eventually_norm_ge deg d d1 0 (hd1_all 0) hP)
    have hU_eq : diagCoulombWaveMinus deg d d1 P R =
        Matrix.diagonal fun i ↦ diagCoulombWaveMinus deg d d1 P R i i := by
      ext i j; by_cases hij : i = j <;> simp [diagCoulombWaveMinus_def, hij]
    simp only [Matrix.sub_apply, coupledCoulombWaveMinus_def]
    rw [hU_eq, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp only [coupledAmplitudeMinus_def, firstOrderAmplitudeMinus_def,
      firstOrderAmplitude_def, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.of_apply, ↓reduceIte, smul_zero, add_zero]
    ring
  have hF_no : ¬ Tendsto (fun R : ℝ ↦
      coulombScatteringAsymp deg V W A d d1 (fun _ ↦ 1) (fun _ ↦ 1) 0 P R -
        stage1ShiftedScattering deg V d 0 P R) atTop (𝓝 0) := by
    intro htend
    have hmatch_F : Tendsto (fun R : ℝ ↦
        coulombScatteringAsymp deg V W A d d1
          (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) 0 P R -
          stage1ShiftedScattering deg V d 0 P R) atTop (𝓝 0) :=
      (coulombScatteringAsymp_equiv_stage1Shifted deg hadiab (centrifugalMatrix_posSemidef deg)
        0 hP).trans_tendsto tendsto_inv_atTop_zero
    have hdiff_F : Tendsto (fun R : ℝ ↦
        coulombScatteringAsymp deg V W A d d1 (fun _ ↦ 1) (fun _ ↦ 1) 0 P R -
          coulombScatteringAsymp deg V W A d d1
            (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) 0 P R) atTop (𝓝 0) := by
      have hsub := htend.sub hmatch_F
      rw [sub_zero] at hsub
      exact hsub.congr fun R ↦ by abel
    have hWh_tend : Tendsto (fun R : ℝ ↦ (W R)ᴴ) atTop (𝓝 Vᴴ) := by
      have hW_sub0 : Tendsto (fun R : ℝ ↦ W R - V) atTop (𝓝 0) :=
        hadiab.sub_limit_isBigO.trans_tendsto tendsto_inv_atTop_zero
      have hW_tend : Tendsto W atTop (𝓝 V) := by
        simpa only [sub_add_cancel, zero_add] using hW_sub0.add (tendsto_const_nhds (x := V))
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      exact Complex.continuous_conj.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_tend j)) i)
    have hconj_tend : Tendsto (fun R : ℝ ↦ (W R)ᴴ *
        (coulombScatteringAsymp deg V W A d d1 (fun _ ↦ 1) (fun _ ↦ 1) 0 P R -
          coulombScatteringAsymp deg V W A d d1
            (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) 0 P R) * V)
        atTop (𝓝 0) := by
      have hm := (hWh_tend.mul hdiff_F).mul (tendsto_const_nhds (x := V))
      simpa only [Matrix.mul_zero, Matrix.zero_mul] using hm
    have hUm_diff_tend : Tendsto (fun R : ℝ ↦
        coupledCoulombWaveMinus deg A d d1 P (fun _ ↦ 1) R -
          coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1) R) atTop (𝓝 0) := by
      refine hconj_tend.congr' ?_
      refine hadiab.eventually_unitary.mono fun R hU ↦ ?_
      have hWW' : (W R)ᴴ * W R = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      dsimp only
      rw [coulombScatteringAsymp_def, coulombScatteringAsymp_def]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      calc (W R)ᴴ * (W R * coupledCoulombWaveMinus deg A d d1 P (fun _ ↦ 1) R * Vᴴ -
              W R * coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1) R * Vᴴ) * V
          = ((W R)ᴴ * W R) *
              (coupledCoulombWaveMinus deg A d d1 P (fun _ ↦ 1) R -
                coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1) R) *
              (Vᴴ * V) := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = coupledCoulombWaveMinus deg A d d1 P (fun _ ↦ 1) R -
              coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1) R := by
                rw [hWW', hVV', Matrix.one_mul, Matrix.mul_one]
    have hmatch_m : Tendsto (fun R : ℝ ↦
        coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1) R -
          stage1ShiftedWaveMinus deg d P R) atTop (𝓝 0) :=
      (coupledCoulombWaveMinus_equiv_stage1Shifted deg A d d1 hd1_all hP).trans_tendsto
        tendsto_inv_atTop_zero
    apply hminus_no
    have hsum := hUm_diff_tend.add hmatch_m
    rw [add_zero] at hsum
    exact hsum.congr fun R ↦ by abel
  exact ⟨hplus_no, hminus_no, hF_no⟩

end Papers.arxiv_2206_07374
