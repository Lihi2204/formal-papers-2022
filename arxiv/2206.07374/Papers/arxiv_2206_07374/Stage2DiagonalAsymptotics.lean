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

public import Papers.arxiv_2206_07374.Stage2DiagonalODE
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.SpecialFunctions.CoulombWave.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage-2 Diagonal Coulomb Wave Asymptotics and Logarithmic Derivatives

Formalization under standard Lean axioms of the large-$R$ phase asymptotics (`Eq. u_L-as`),
$O(1)$ bounds for the diagonal Stage-2 wave matrices $\check{\mathbb{U}}^\pm(R, P)$ and their
derivatives, eventual invertibility, and logarithmic derivative asymptotics from Section 3 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).

## Main declarations

* `diagCoulombWavePlus_asymptotic`, `diagCoulombWaveMinus_asymptotic`,
  `diagCoulombWavePlus_isBigO_one`, `diagCoulombWaveMinus_isBigO_one`,
  `deriv_diagCoulombWavePlus_isBigO_one`, `deriv_diagCoulombWaveMinus_isBigO_one`,
  `diagCoulombWavePlus_eventually_ne_zero`, `diagCoulombWaveMinus_eventually_ne_zero`,
  `diagCoulombWavePlus_logDeriv_asymptotic_entry`,
  `diagCoulombWaveMinus_logDeriv_asymptotic_entry`,
  `diagCoulombWavePlus_logDeriv_asymptotic`, `diagCoulombWaveMinus_logDeriv_asymptotic`,
  `deriv_diagCoulombWavePlus_sub_smul_isBigO`, `deriv_diagCoulombWaveMinus_sub_smul_isBigO`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 471–496, Eq. `u_L-as`):
  `diagCoulombWavePlus_asymptotic`, `diagCoulombWaveMinus_asymptotic`,
  `diagCoulombWavePlus_logDeriv_asymptotic`, `diagCoulombWaveMinus_logDeriv_asymptotic`.

See `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`) regarding the repaired
logarithm argument `2 * P * R` in Eq. (`u_L-as`).
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Matrix Matrix.Norms.Frobenius Real

namespace Papers.arxiv_2206_07374

private lemma partialWavePrefactor_ne_zero (k : ℕ) : partialWavePrefactor k ≠ 0 := by
  rw [partialWavePrefactor_def]
  refine div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Large-$R$ asymptotic formula for the diagonal outgoing Stage-2 wave matrix entry
(repaired `Eq. u_L-as` with $\ln(2PR)$). -/
theorem diagCoulombWavePlus_asymptotic {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ diagCoulombWavePlus deg d d1 P R K K -
      partialWavePrefactor (deg K) *
        Complex.exp (Complex.I * ((P * R : ℂ) -
          (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) -
          (effectiveOrbitalL (d1 K) : ℂ) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have h := (Complex.coulombWavePlus_rescaled_asymptotic (effectiveOrbitalL_nonneg hd1)
    (sommerfeldParam (d K) P) hP).const_mul_left (partialWavePrefactor (deg K))
  refine h.congr_left fun R ↦ ?_
  simp only [diagCoulombWavePlus_def, Matrix.diagonal_apply_eq, mul_sub]

/-- Large-$R$ asymptotic formula for the diagonal incoming Stage-2 wave matrix entry
(repaired `Eq. u_L-as` with $\ln(2PR)$). -/
theorem diagCoulombWaveMinus_asymptotic {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ diagCoulombWaveMinus deg d d1 P R K K -
      partialWavePrefactor (deg K) *
        Complex.exp (-Complex.I * ((P * R : ℂ) -
          (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) -
          (effectiveOrbitalL (d1 K) : ℂ) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have h := (Complex.coulombWaveMinus_rescaled_asymptotic (effectiveOrbitalL_nonneg hd1)
    (sommerfeldParam (d K) P) hP).const_mul_left (partialWavePrefactor (deg K))
  refine h.congr_left fun R ↦ ?_
  simp only [diagCoulombWaveMinus_def, Matrix.diagonal_apply_eq, mul_sub]

/-- Uniform large-$R$ boundedness $\check{\mathbb{U}}^+(R, P) = O(1)$. -/
theorem diagCoulombWavePlus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    diagCoulombWavePlus deg d d1 P =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [matrix_isBigO_iff_entry]
  intro K N
  by_cases hKN : K = N
  · subst hKN
    have h := (Complex.coulombWavePlus_rescaled_isBigO_one (effectiveOrbitalL_nonneg (hd1 K))
      (sommerfeldParam (d K) P) hP).const_mul_left (partialWavePrefactor (deg K))
    refine h.congr_left fun R ↦ ?_
    simp [diagCoulombWavePlus_def]
  · have hzero : (fun R ↦ diagCoulombWavePlus deg d d1 P R K N) = fun _ ↦ (0 : ℂ) := by
      ext R; simp [diagCoulombWavePlus_def, hKN]
    rw [hzero]
    exact isBigO_zero _ _

/-- Uniform large-$R$ boundedness $\check{\mathbb{U}}^-(R, P) = O(1)$. -/
theorem diagCoulombWaveMinus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    diagCoulombWaveMinus deg d d1 P =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [matrix_isBigO_iff_entry]
  intro K N
  by_cases hKN : K = N
  · subst hKN
    have h := (Complex.coulombWaveMinus_rescaled_isBigO_one (effectiveOrbitalL_nonneg (hd1 K))
      (sommerfeldParam (d K) P) hP).const_mul_left (partialWavePrefactor (deg K))
    refine h.congr_left fun R ↦ ?_
    simp [diagCoulombWaveMinus_def]
  · have hzero : (fun R ↦ diagCoulombWaveMinus deg d d1 P R K N) = fun _ ↦ (0 : ℂ) := by
      ext R; simp [diagCoulombWaveMinus_def, hKN]
    rw [hzero]
    exact isBigO_zero _ _

/-- Uniform large-$R$ boundedness $\frac{d}{dR}\check{\mathbb{U}}^+(R, P) = O(1)$. -/
theorem deriv_diagCoulombWavePlus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    deriv (diagCoulombWavePlus deg d d1 P) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [matrix_isBigO_iff_entry]
  intro K N
  have heq : (fun R ↦ deriv (diagCoulombWavePlus deg d d1 P) R K N) =ᶠ[atTop]
      fun R ↦ deriv (fun r ↦ diagCoulombWavePlus deg d d1 P r K N) R := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    have hcd := diagCoulombWavePlus_contDiffAt deg d d1 hd1 hP hR
    refine deriv_matrix_apply (fun i j ↦ ?_) K N
    exact (hasDerivAt_matrix_iff.mp
      (hcd.differentiableAt (by norm_num)).hasDerivAt i j).differentiableAt
  refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
  by_cases hKN : K = N
  · subst hKN
    have h := (Complex.deriv_coulombWavePlus_rescaled_isBigO_one
      (effectiveOrbitalL_nonneg (hd1 K))
      (sommerfeldParam (d K) P) hP).const_mul_left (partialWavePrefactor (deg K))
    refine h.congr_left fun R ↦ ?_
    have hfn : (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) =
        fun r ↦ partialWavePrefactor (deg K) * Complex.coulombWavePlus
          (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * r) := by
      ext r; simp [diagCoulombWavePlus_def]
    rw [hfn, deriv_const_mul_field]
  · have hzero : (fun r ↦ diagCoulombWavePlus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [diagCoulombWavePlus_def, hKN]
    rw [hzero]
    simp only [deriv_const]
    exact isBigO_zero _ _

/-- Uniform large-$R$ boundedness $\frac{d}{dR}\check{\mathbb{U}}^-(R, P) = O(1)$. -/
theorem deriv_diagCoulombWaveMinus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    deriv (diagCoulombWaveMinus deg d d1 P) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [matrix_isBigO_iff_entry]
  intro K N
  have heq : (fun R ↦ deriv (diagCoulombWaveMinus deg d d1 P) R K N) =ᶠ[atTop]
      fun R ↦ deriv (fun r ↦ diagCoulombWaveMinus deg d d1 P r K N) R := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    have hcd := diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR
    refine deriv_matrix_apply (fun i j ↦ ?_) K N
    exact (hasDerivAt_matrix_iff.mp
      (hcd.differentiableAt (by norm_num)).hasDerivAt i j).differentiableAt
  refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
  by_cases hKN : K = N
  · subst hKN
    have h := (Complex.deriv_coulombWaveMinus_rescaled_isBigO_one
      (effectiveOrbitalL_nonneg (hd1 K))
      (sommerfeldParam (d K) P) hP).const_mul_left (partialWavePrefactor (deg K))
    refine h.congr_left fun R ↦ ?_
    have hfn : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) =
        fun r ↦ partialWavePrefactor (deg K) * Complex.coulombWaveMinus
          (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * r) := by
      ext r; simp [diagCoulombWaveMinus_def]
    rw [hfn, deriv_const_mul_field]
  · have hzero : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [diagCoulombWaveMinus_def, hKN]
    rw [hzero]
    simp only [deriv_const]
    exact isBigO_zero _ _

/-- Eventual nonvanishing of diagonal entries of `diagCoulombWavePlus` as $R \to \infty$. -/
theorem diagCoulombWavePlus_eventually_ne_zero {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    ∀ᶠ R : ℝ in atTop, diagCoulombWavePlus deg d d1 P R K K ≠ 0 := by
  have htend : Tendsto (fun R : ℝ ↦ P * R) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hP tendsto_id
  have hne := htend.eventually (Complex.coulombWavePlus_eventually_ne_zero
    (effectiveOrbitalL_nonneg hd1) (sommerfeldParam (d K) P))
  refine hne.mono fun R hR ↦ ?_
  rw [diagCoulombWavePlus_def, Matrix.diagonal_apply_eq]
  exact mul_ne_zero (partialWavePrefactor_ne_zero (deg K)) hR

/-- Eventual nonvanishing of diagonal entries of `diagCoulombWaveMinus` as $R \to \infty$. -/
theorem diagCoulombWaveMinus_eventually_ne_zero {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    ∀ᶠ R : ℝ in atTop, diagCoulombWaveMinus deg d d1 P R K K ≠ 0 := by
  have htend : Tendsto (fun R : ℝ ↦ P * R) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hP tendsto_id
  have hne := htend.eventually (Complex.coulombWaveMinus_eventually_ne_zero
    (effectiveOrbitalL_nonneg hd1) (sommerfeldParam (d K) P))
  refine hne.mono fun R hR ↦ ?_
  rw [diagCoulombWaveMinus_def, Matrix.diagonal_apply_eq]
  exact mul_ne_zero (partialWavePrefactor_ne_zero (deg K)) hR

/-- Entrywise logarithmic derivative asymptotics for `diagCoulombWavePlus`:
$\frac{d}{dR}[\check{\mathbb{U}}^+]_{K,K} / [\check{\mathbb{U}}^+]_{K,K} = i P + O(R^{-1})$. -/
theorem diagCoulombWavePlus_logDeriv_asymptotic_entry {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) R /
      diagCoulombWavePlus deg d d1 P R K K - Complex.I * (P : ℂ))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have h := Complex.coulombWavePlus_rescaled_logDeriv_asymptotic (effectiveOrbitalL_nonneg hd1)
    (sommerfeldParam (d K) P) hP
  refine h.congr_left fun R ↦ ?_
  have hfn : (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) =
      fun r ↦ partialWavePrefactor (deg K) *
        Complex.coulombWavePlus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * r) := by
    ext r; simp [diagCoulombWavePlus_def]
  have hval : diagCoulombWavePlus deg d d1 P R K K =
      partialWavePrefactor (deg K) *
        Complex.coulombWavePlus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * R) :=
    congrFun hfn R
  rw [hfn, hval, deriv_const_mul_field, mul_div_mul_left _ _ (partialWavePrefactor_ne_zero (deg K))]

/-- Entrywise logarithmic derivative asymptotics for `diagCoulombWaveMinus`:
$\frac{d}{dR}[\check{\mathbb{U}}^-]_{K,K} / [\check{\mathbb{U}}^-]_{K,K} = -i P + O(R^{-1})$. -/
theorem diagCoulombWaveMinus_logDeriv_asymptotic_entry {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) R /
      diagCoulombWaveMinus deg d d1 P R K K - (-Complex.I * (P : ℂ)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have h := Complex.coulombWaveMinus_rescaled_logDeriv_asymptotic (effectiveOrbitalL_nonneg hd1)
    (sommerfeldParam (d K) P) hP
  refine h.congr_left fun R ↦ ?_
  have hfn : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) =
      fun r ↦ partialWavePrefactor (deg K) *
        Complex.coulombWaveMinus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * r) := by
    ext r; simp [diagCoulombWaveMinus_def]
  have hval : diagCoulombWaveMinus deg d d1 P R K K =
      partialWavePrefactor (deg K) *
        Complex.coulombWaveMinus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * R) :=
    congrFun hfn R
  rw [hfn, hval, deriv_const_mul_field, mul_div_mul_left _ _ (partialWavePrefactor_ne_zero (deg K))]

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℂ} (hf : ∀ K, f K ≠ 0) :
    (Matrix.diagonal f)⁻¹ = Matrix.diagonal (fun K ↦ (f K)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext K N
  by_cases hKN : K = N
  · subst hKN; simp [mul_inv_cancel₀ (hf K)]
  · simp [hKN]

/-- Matrix logarithmic derivative asymptotics for `diagCoulombWavePlus`:
$\frac{d\check{\mathbb{U}}^+}{dR}(\check{\mathbb{U}}^+)^{-1} = i P \mathbb{I} + O(R^{-1})$. -/
theorem diagCoulombWavePlus_logDeriv_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (diagCoulombWavePlus deg d d1 P) R *
      (diagCoulombWavePlus deg d d1 P R)⁻¹ - (Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hall_ne : ∀ᶠ R : ℝ in atTop, ∀ K : ι, diagCoulombWavePlus deg d d1 P R K K ≠ 0 :=
    eventually_all.mpr fun K ↦ diagCoulombWavePlus_eventually_ne_zero deg d d1 K (hd1 K) hP
  have hdiag_eq : (fun R : ℝ ↦ deriv (diagCoulombWavePlus deg d d1 P) R *
        (diagCoulombWavePlus deg d d1 P R)⁻¹ - (Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ))
      =ᶠ[atTop] fun R : ℝ ↦ Matrix.diagonal fun K ↦
        deriv (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) R /
          diagCoulombWavePlus deg d d1 P R K K - Complex.I * (P : ℂ) := by
    refine ((eventually_gt_atTop (0 : ℝ)).and hall_ne).mono fun R ⟨hR, hne⟩ ↦ ?_
    dsimp only
    have hcd := diagCoulombWavePlus_contDiffAt deg d d1 hd1 hP hR
    have hdiff : ∀ i j : ι, DifferentiableAt ℝ (fun r ↦ diagCoulombWavePlus deg d d1 P r i j) R :=
      fun i j ↦ (hasDerivAt_matrix_iff.mp
        (hcd.differentiableAt (by norm_num)).hasDerivAt i j).differentiableAt
    have hd_diag : deriv (diagCoulombWavePlus deg d d1 P) R =
        Matrix.diagonal fun K ↦ deriv (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) R := by
      ext K N
      rw [deriv_matrix_apply hdiff K N]
      by_cases hKN : K = N
      · subst hKN; simp
      · have hzero : (fun r ↦ diagCoulombWavePlus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
          ext r; simp [diagCoulombWavePlus_def, hKN]
        simp [hzero, hKN]
    have hinv : (diagCoulombWavePlus deg d d1 P R)⁻¹ =
        Matrix.diagonal fun K ↦ (diagCoulombWavePlus deg d d1 P R K K)⁻¹ := by
      have hU : diagCoulombWavePlus deg d d1 P R =
          Matrix.diagonal fun K ↦ diagCoulombWavePlus deg d d1 P R K K := by
        ext K N; by_cases hKN : K = N <;> simp [diagCoulombWavePlus_def, hKN]
      conv_lhs => rw [hU]
      exact inv_diagonal_of_ne_zero hne
    rw [hd_diag, hinv, Matrix.diagonal_mul_diagonal]
    ext K N
    by_cases hKN : K = N
    · subst hKN; simp [div_eq_mul_inv]
    · simp [hKN]
  refine IsBigO.congr' ?_ hdiag_eq.symm EventuallyEq.rfl
  rw [matrix_isBigO_iff_entry]
  intro K N
  by_cases hKN : K = N
  · subst hKN
    simpa using diagCoulombWavePlus_logDeriv_asymptotic_entry deg d d1 K (hd1 K) hP
  · simp only [Matrix.diagonal_apply_ne _ hKN]
    exact isBigO_zero _ _

/-- Matrix logarithmic derivative asymptotics for `diagCoulombWaveMinus`:
$\frac{d\check{\mathbb{U}}^-}{dR}(\check{\mathbb{U}}^-)^{-1} = -i P \mathbb{I} + O(R^{-1})$. -/
theorem diagCoulombWaveMinus_logDeriv_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (diagCoulombWaveMinus deg d d1 P) R *
      (diagCoulombWaveMinus deg d d1 P R)⁻¹ - (-Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hall_ne : ∀ᶠ R : ℝ in atTop, ∀ K : ι, diagCoulombWaveMinus deg d d1 P R K K ≠ 0 :=
    eventually_all.mpr fun K ↦ diagCoulombWaveMinus_eventually_ne_zero deg d d1 K (hd1 K) hP
  have hdiag_eq : (fun R : ℝ ↦ deriv (diagCoulombWaveMinus deg d d1 P) R *
        (diagCoulombWaveMinus deg d d1 P R)⁻¹ - (-Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ))
      =ᶠ[atTop] fun R : ℝ ↦ Matrix.diagonal fun K ↦
        deriv (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) R /
          diagCoulombWaveMinus deg d d1 P R K K - (-Complex.I * (P : ℂ)) := by
    refine ((eventually_gt_atTop (0 : ℝ)).and hall_ne).mono fun R ⟨hR, hne⟩ ↦ ?_
    dsimp only
    have hcd := diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR
    have hdiff : ∀ i j : ι, DifferentiableAt ℝ (fun r ↦ diagCoulombWaveMinus deg d d1 P r i j) R :=
      fun i j ↦ (hasDerivAt_matrix_iff.mp
        (hcd.differentiableAt (by norm_num)).hasDerivAt i j).differentiableAt
    have hd_diag : deriv (diagCoulombWaveMinus deg d d1 P) R =
        Matrix.diagonal fun K ↦ deriv (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) R := by
      ext K N
      rw [deriv_matrix_apply hdiff K N]
      by_cases hKN : K = N
      · subst hKN; simp
      · have hzero : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
          ext r; simp [diagCoulombWaveMinus_def, hKN]
        simp [hzero, hKN]
    have hinv : (diagCoulombWaveMinus deg d d1 P R)⁻¹ =
        Matrix.diagonal fun K ↦ (diagCoulombWaveMinus deg d d1 P R K K)⁻¹ := by
      have hU : diagCoulombWaveMinus deg d d1 P R =
          Matrix.diagonal fun K ↦ diagCoulombWaveMinus deg d d1 P R K K := by
        ext K N; by_cases hKN : K = N <;> simp [diagCoulombWaveMinus_def, hKN]
      conv_lhs => rw [hU]
      exact inv_diagonal_of_ne_zero hne
    rw [hd_diag, hinv, Matrix.diagonal_mul_diagonal]
    ext K N
    by_cases hKN : K = N
    · subst hKN; simp [div_eq_mul_inv]
    · simp [hKN]
  refine IsBigO.congr' ?_ hdiag_eq.symm EventuallyEq.rfl
  rw [matrix_isBigO_iff_entry]
  intro K N
  by_cases hKN : K = N
  · subst hKN
    simpa using diagCoulombWaveMinus_logDeriv_asymptotic_entry deg d d1 K (hd1 K) hP
  · simp only [Matrix.diagonal_apply_ne _ hKN]
    exact isBigO_zero _ _

/-- First-derivative approximation
$\frac{d}{dR}\check{\mathbb{U}}^+(R, P) - i P \check{\mathbb{U}}^+(R, P) = O(R^{-1})$. -/
theorem deriv_diagCoulombWavePlus_sub_smul_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (diagCoulombWavePlus deg d d1 P) R -
      (Complex.I * (P : ℂ)) • diagCoulombWavePlus deg d d1 P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hall_ne : ∀ᶠ R : ℝ in atTop, ∀ K : ι, diagCoulombWavePlus deg d d1 P R K K ≠ 0 :=
    eventually_all.mpr fun K ↦ diagCoulombWavePlus_eventually_ne_zero deg d d1 K (hd1 K) hP
  have hmul := (diagCoulombWavePlus_logDeriv_asymptotic deg d d1 hd1 hP).mul
    (diagCoulombWavePlus_isBigO_one deg d d1 hd1 hP)
  have heq : (fun R : ℝ ↦ (deriv (diagCoulombWavePlus deg d d1 P) R *
        (diagCoulombWavePlus deg d d1 P R)⁻¹ - (Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ)) *
        diagCoulombWavePlus deg d d1 P R) =ᶠ[atTop]
      fun R : ℝ ↦ deriv (diagCoulombWavePlus deg d d1 P) R -
        (Complex.I * (P : ℂ)) • diagCoulombWavePlus deg d d1 P R := by
    refine hall_ne.mono fun R hne ↦ ?_
    dsimp only
    have hU : diagCoulombWavePlus deg d d1 P R =
        Matrix.diagonal fun K ↦ diagCoulombWavePlus deg d d1 P R K K := by
      ext K N; by_cases hKN : K = N <;> simp [diagCoulombWavePlus_def, hKN]
    have hinv_mul :
        (diagCoulombWavePlus deg d d1 P R)⁻¹ * diagCoulombWavePlus deg d d1 P R = 1 := by
      have hinv : (diagCoulombWavePlus deg d d1 P R)⁻¹ =
          Matrix.diagonal fun K ↦ (diagCoulombWavePlus deg d d1 P R K K)⁻¹ := by
        conv_lhs => rw [hU]
        exact inv_diagonal_of_ne_zero hne
      rw [hinv, hU, Matrix.diagonal_mul_diagonal]
      ext K N
      by_cases hKN : K = N
      · subst hKN; simp [inv_mul_cancel₀ (hne K)]
      · simp [hKN]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hinv_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have hmul' : (fun x : ℝ ↦ (deriv (diagCoulombWavePlus deg d d1 P) x *
        (diagCoulombWavePlus deg d d1 P x)⁻¹ - (Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ)) *
        diagCoulombWavePlus deg d d1 P x) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
    simpa only [mul_one] using hmul
  exact hmul'.congr' heq EventuallyEq.rfl

/-- First-derivative approximation
$\frac{d}{dR}\check{\mathbb{U}}^-(R, P) - (-i P) \check{\mathbb{U}}^-(R, P) = O(R^{-1})$. -/
theorem deriv_diagCoulombWaveMinus_sub_smul_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (diagCoulombWaveMinus deg d d1 P) R -
      (-Complex.I * (P : ℂ)) • diagCoulombWaveMinus deg d d1 P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hall_ne : ∀ᶠ R : ℝ in atTop, ∀ K : ι, diagCoulombWaveMinus deg d d1 P R K K ≠ 0 :=
    eventually_all.mpr fun K ↦ diagCoulombWaveMinus_eventually_ne_zero deg d d1 K (hd1 K) hP
  have hmul := (diagCoulombWaveMinus_logDeriv_asymptotic deg d d1 hd1 hP).mul
    (diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
  have heq : (fun R : ℝ ↦ (deriv (diagCoulombWaveMinus deg d d1 P) R *
        (diagCoulombWaveMinus deg d d1 P R)⁻¹ - (-Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ)) *
        diagCoulombWaveMinus deg d d1 P R) =ᶠ[atTop]
      fun R : ℝ ↦ deriv (diagCoulombWaveMinus deg d d1 P) R -
        (-Complex.I * (P : ℂ)) • diagCoulombWaveMinus deg d d1 P R := by
    refine hall_ne.mono fun R hne ↦ ?_
    dsimp only
    have hU : diagCoulombWaveMinus deg d d1 P R =
        Matrix.diagonal fun K ↦ diagCoulombWaveMinus deg d d1 P R K K := by
      ext K N; by_cases hKN : K = N <;> simp [diagCoulombWaveMinus_def, hKN]
    have hinv_mul :
        (diagCoulombWaveMinus deg d d1 P R)⁻¹ * diagCoulombWaveMinus deg d d1 P R = 1 := by
      have hinv : (diagCoulombWaveMinus deg d d1 P R)⁻¹ =
          Matrix.diagonal fun K ↦ (diagCoulombWaveMinus deg d d1 P R K K)⁻¹ := by
        conv_lhs => rw [hU]
        exact inv_diagonal_of_ne_zero hne
      rw [hinv, hU, Matrix.diagonal_mul_diagonal]
      ext K N
      by_cases hKN : K = N
      · subst hKN; simp [inv_mul_cancel₀ (hne K)]
      · simp [hKN]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hinv_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have hmul' : (fun x : ℝ ↦ (deriv (diagCoulombWaveMinus deg d d1 P) x *
        (diagCoulombWaveMinus deg d d1 P x)⁻¹ - (-Complex.I * (P : ℂ)) • (1 : Matrix ι ι ℂ)) *
        diagCoulombWaveMinus deg d d1 P x) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
    simpa only [mul_one] using hmul
  exact hmul'.congr' heq EventuallyEq.rfl

end Papers.arxiv_2206_07374
