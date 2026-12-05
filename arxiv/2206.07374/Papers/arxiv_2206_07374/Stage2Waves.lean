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

public import Papers.arxiv_2206_07374.Stage2DiagonalAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stage-2 Off-Diagonal Amplitude Commutators and Coupled Coulomb Waves

Formalization under standard Lean axioms of the off-diagonal first-order amplitude commutator
equations (`Eqs. T-0`, `T-1`) and the $C^2$ smoothness and $O(1)$ large-$R$ bounds of the coupled
Stage-2 Coulomb wave matrices $\hat{\mathbb{U}}^\pm(R, P) = \mathbb{Z}^\pm(R, P)
\check{\mathbb{U}}^\pm(R, P)$, from Section 3 of S. L. Yakovlev, *Wave function asymptotics for
scattering of three particles with Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `commutator_diagonal_diagonal`, `commutator_diagonal_apply`,
  `firstOrderAmplitude_commutator_eq`.
* `coupledCoulombWavePlus_contDiffAt`, `coupledCoulombWaveMinus_contDiffAt`,
  `coupledCoulombWavePlus_eventually_contDiff`, `coupledCoulombWaveMinus_eventually_contDiff`,
  `coupledCoulombWavePlus_isBigO_one`, `coupledCoulombWaveMinus_isBigO_one`,
  `deriv_coupledCoulombWavePlus_isBigO_one`, `deriv_coupledCoulombWaveMinus_isBigO_one`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 500–558, Eqs. `U-ZU`, `T-0`, `T-1`):
  `firstOrderAmplitude_commutator_eq`, `coupledCoulombWavePlus_contDiffAt`,
  `coupledCoulombWaveMinus_contDiffAt`, `coupledCoulombWavePlus_isBigO_one`,
  `coupledCoulombWaveMinus_isBigO_one`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Real

namespace Papers.arxiv_2206_07374

private lemma contDiffAt_matrix_of_entries {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ}
    {R : ℝ} (h : ∀ K N : ι, ContDiffAt ℝ 2 (fun r ↦ F r K N) R) : ContDiffAt ℝ 2 F R := by
  let lm : (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact lm.toContinuousLinearMap.contDiff.contDiffAt.comp R
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j)

/-- Any two diagonal matrices commute: $[\mathrm{diag}(a), \mathrm{diag}(b)] = 0$. -/
theorem commutator_diagonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℂ) :
    Matrix.diagonal a * Matrix.diagonal b - Matrix.diagonal b * Matrix.diagonal a = 0 := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext K N
  by_cases hKN : K = N
  · subst hKN; simp [mul_comm]
  · simp [hKN]

/-- Entrywise formula for the commutator with a diagonal matrix:
$[\mathrm{diag}(a), M]_{K, N} = (a_K - a_N) M_{K, N}$. -/
theorem commutator_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (M : Matrix ι ι ℂ) (K N : ι) :
    (Matrix.diagonal a * M - M * Matrix.diagonal a) K N = (a K - a N) * M K N := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Commutator equations (`Eqs. T-0`, `T-1`) satisfied by $\mathbb{Z}^{(0)} = \mathrm{diag}(z_0)$
and $\mathbb{Z}^{(1)} = \mathrm{firstOrderAmplitude}\;\mathrm{sgn}\;\mathbb{A}\;d\;P\;z_0$:
$$[\mathbb{D}^{(0)}, \mathbb{Z}^{(0)}] = 0, \qquad
(2\,\mathrm{sgn}\,P)\mathbb{Z}^{(1)} + [\mathbb{D}^{(0)}, \mathbb{Z}^{(1)}] =
-[\mathbb{D}^{(1)}, \mathbb{Z}^{(0)}] - (2\,\mathrm{sgn}\,P)\mathbb{A}\mathbb{Z}^{(0)}.$$ -/
theorem firstOrderAmplitude_commutator_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sgn : ℂ} (hsgn : sgn = Complex.I ∨ sgn = -Complex.I) (V L : Matrix ι ι ℂ)
    (d : ι → ℝ) {P : ℝ} (hP : P ≠ 0) (z0 : ι → ℂ) :
    let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
    let D₁ : Matrix ι ι ℂ := firstOrderDiagMatrix V L
    let A : Matrix ι ι ℂ := adiabaticConnection V L d
    let Z₀ : Matrix ι ι ℂ := Matrix.diagonal z0
    let Z₁ : Matrix ι ι ℂ := firstOrderAmplitude sgn A d P z0
    D₀ * Z₀ - Z₀ * D₀ = 0 ∧
      ((2 : ℂ) * sgn * (P : ℂ)) • Z₁ + (D₀ * Z₁ - Z₁ * D₀) =
        -(D₁ * Z₀ - Z₀ * D₁) - ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀) := by
  dsimp only
  refine ⟨commutator_diagonal_diagonal _ _, ?_⟩
  rw [firstOrderDiagMatrix_def, commutator_diagonal_diagonal, neg_zero, zero_sub]
  ext K N
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    commutator_diagonal_apply, Matrix.mul_diagonal]
  by_cases hKN : K = N
  · subst hKN
    simp [firstOrderAmplitude_def, adiabaticConnection_apply_same]
  · simp only [firstOrderAmplitude_def, Matrix.of_apply, hKN, ↓reduceIte]
    set denom : ℂ := ((d K - d N : ℝ) : ℂ) + (2 : ℂ) * sgn * (P : ℂ)
    have hdenom_ne : denom ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      rcases hsgn with rfl | rfl
      · exact hP (by simpa [denom] using him)
      · exact hP (by simpa [denom] using him)
    have hcoeff : (2 : ℂ) * sgn * (P : ℂ) + ((d K : ℂ) - (d N : ℂ)) = denom := by
      simp [denom]; ring
    calc (2 : ℂ) * sgn * (P : ℂ) *
            (-((2 : ℂ) * sgn * (P : ℂ) * adiabaticConnection V L d K N) / denom * z0 N) +
          ((d K : ℂ) - (d N : ℂ)) *
            (-((2 : ℂ) * sgn * (P : ℂ) * adiabaticConnection V L d K N) / denom * z0 N)
        = denom *
            (-((2 : ℂ) * sgn * (P : ℂ) * adiabaticConnection V L d K N) / denom * z0 N) := by
            rw [← hcoeff]; ring
      _ = -((2 : ℂ) * sgn * (P : ℂ) * (adiabaticConnection V L d K N * z0 N)) := by
            field_simp [hdenom_ne]

private lemma contDiffAt_inv_smul_const {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) {R : ℝ}
    (hR : R ≠ 0) : ContDiffAt ℝ 2 (fun r : ℝ ↦ (r : ℂ)⁻¹ • M) R := by
  have hinv : ContDiffAt ℝ 2 (fun r : ℝ ↦ (r : ℂ)⁻¹) R :=
    (contDiffAt_inv ℝ (Complex.ofReal_ne_zero.mpr hR)).comp R
      Complex.ofRealCLM.contDiff.contDiffAt
  exact hinv.smul contDiffAt_const

private lemma hasDerivAt_const_add_inv_smul {ι : Type*} (Z₀ M : Matrix ι ι ℂ) {R : ℝ}
    (hR : R ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ Z₀ + (r : ℂ)⁻¹ • M) (-(((R : ℂ) ^ 2)⁻¹) • M) R := by
  rw [hasDerivAt_matrix_iff]
  intro K N
  have h1 : HasDerivAt (fun r : ℝ ↦ r⁻¹ • M K N) (-(R ^ 2)⁻¹ • M K N) R :=
    (hasDerivAt_inv hR).smul_const (M K N)
  have h2 := (hasDerivAt_const R (Z₀ K N)).add h1
  convert h2 using 1
  · ext r
    simp [Complex.real_smul]
  · simp [Complex.real_smul]

private lemma contDiffAt_matrix_mul {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℂ} {R : ℝ}
    (hA : ContDiffAt ℝ 2 A R) (hB : ContDiffAt ℝ 2 B R) :
    ContDiffAt ℝ 2 (fun r ↦ A r * B r) R := by
  refine contDiffAt_matrix_of_entries fun K N ↦ ?_
  have hfn : (fun r ↦ (A r * B r) K N) = fun r ↦ ∑ J : ι, A r K J * B r J N := by
    ext r; simp [Matrix.mul_apply]
  rw [hfn]
  refine ContDiffAt.sum fun J _ ↦ ?_
  let projA : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M K J, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projB : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M J N, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (projA.toContinuousLinearMap.contDiff.contDiffAt.comp R hA).mul
    (projB.toContinuousLinearMap.contDiff.contDiffAt.comp R hB)

/-- The outgoing coupled Stage-2 wave matrix $\hat{\mathbb{U}}^+(R, P)$ is $C^2$ at every
$R > 0$. -/
theorem coupledCoulombWavePlus_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P R : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    ContDiffAt ℝ 2 (coupledCoulombWavePlus deg A d d1 P z0) R := by
  have hZ : ContDiffAt ℝ 2 (coupledAmplitudePlus A d P z0) R := by
    have hfn : coupledAmplitudePlus A d P z0 =
        fun r : ℝ ↦ Matrix.diagonal z0 + (r : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0 :=
      funext fun r ↦ coupledAmplitudePlus_def A d P z0 r
    rw [hfn]
    exact contDiffAt_const.add (contDiffAt_inv_smul_const _ hR.ne')
  have hU := diagCoulombWavePlus_contDiffAt deg d d1 hd1 hP hR
  have hfn_w : coupledCoulombWavePlus deg A d d1 P z0 =
      fun r ↦ coupledAmplitudePlus A d P z0 r * diagCoulombWavePlus deg d d1 P r :=
    funext fun r ↦ coupledCoulombWavePlus_def deg A d d1 P z0 r
  rw [hfn_w]
  exact contDiffAt_matrix_mul hZ hU

/-- The incoming coupled Stage-2 wave matrix $\hat{\mathbb{U}}^-(R, P)$ is $C^2$ at every
$R > 0$. -/
theorem coupledCoulombWaveMinus_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P R : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    ContDiffAt ℝ 2 (coupledCoulombWaveMinus deg A d d1 P z0) R := by
  have hZ : ContDiffAt ℝ 2 (coupledAmplitudeMinus A d P z0) R := by
    have hfn : coupledAmplitudeMinus A d P z0 =
        fun r : ℝ ↦ Matrix.diagonal z0 + (r : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0 :=
      funext fun r ↦ coupledAmplitudeMinus_def A d P z0 r
    rw [hfn]
    exact contDiffAt_const.add (contDiffAt_inv_smul_const _ hR.ne')
  have hU := diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR
  have hfn_w : coupledCoulombWaveMinus deg A d d1 P z0 =
      fun r ↦ coupledAmplitudeMinus A d P z0 r * diagCoulombWaveMinus deg d d1 P r :=
    funext fun r ↦ coupledCoulombWaveMinus_def deg A d d1 P z0 r
  rw [hfn_w]
  exact contDiffAt_matrix_mul hZ hU

/-- Eventual $C^2$ smoothness of $\hat{\mathbb{U}}^+(R, P)$ as $R \to \infty$. -/
theorem coupledCoulombWavePlus_eventually_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    ∀ᶠ R : ℝ in atTop, ContDiffAt ℝ 2 (coupledCoulombWavePlus deg A d d1 P z0) R :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦
    coupledCoulombWavePlus_contDiffAt deg A d d1 z0 hd1 hP hR

/-- Eventual $C^2$ smoothness of $\hat{\mathbb{U}}^-(R, P)$ as $R \to \infty$. -/
theorem coupledCoulombWaveMinus_eventually_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    ∀ᶠ R : ℝ in atTop, ContDiffAt ℝ 2 (coupledCoulombWaveMinus deg A d d1 P z0) R :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦
    coupledCoulombWaveMinus_contDiffAt deg A d d1 z0 hd1 hP hR

private lemma inv_smul_const_isBigO_inv {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (fun R : ℝ ↦ (R : ℂ)⁻¹ • M) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  refine isBigO_iff.mpr ⟨‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_comm]

private lemma inv_isBigO_one : (fun R : ℝ ↦ R⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_⟩
  rw [one_mul, norm_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hR

private lemma rpow_neg_le_rpow_neg {a b : ℝ} (hab : a ≤ b) :
    (fun R : ℝ ↦ R ^ a) =O[atTop] (fun R : ℝ ↦ R ^ b) := by
  refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_⟩
  have hpos : 0 < R := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le hR hab

private lemma inv_sq_smul_const_isBigO {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (fun R : ℝ ↦ (((R : ℂ) ^ 2)⁻¹) • M) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]

/-- Uniform large-$R$ boundedness $\hat{\mathbb{U}}^+(R, P) = O(1)$. -/
theorem coupledCoulombWavePlus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    coupledCoulombWavePlus deg A d d1 P z0 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hZ : coupledAmplitudePlus A d P z0 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h0 : (fun _ : ℝ ↦ Matrix.diagonal z0) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    have h1 := (inv_smul_const_isBigO_inv (firstOrderAmplitudePlus A d P z0)).trans inv_isBigO_one
    exact (h0.add h1).congr_left fun R ↦ (coupledAmplitudePlus_def A d P z0 R).symm
  have hU := diagCoulombWavePlus_isBigO_one deg d d1 hd1 hP
  simpa only [mul_one] using (hZ.mul hU).congr_left fun R ↦
    (coupledCoulombWavePlus_def deg A d d1 P z0 R).symm

/-- Uniform large-$R$ boundedness $\hat{\mathbb{U}}^-(R, P) = O(1)$. -/
theorem coupledCoulombWaveMinus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    coupledCoulombWaveMinus deg A d d1 P z0 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hZ : coupledAmplitudeMinus A d P z0 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h0 : (fun _ : ℝ ↦ Matrix.diagonal z0) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    have h1 := (inv_smul_const_isBigO_inv (firstOrderAmplitudeMinus A d P z0)).trans inv_isBigO_one
    exact (h0.add h1).congr_left fun R ↦ (coupledAmplitudeMinus_def A d P z0 R).symm
  have hU := diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP
  simpa only [mul_one] using (hZ.mul hU).congr_left fun R ↦
    (coupledCoulombWaveMinus_def deg A d d1 P z0 R).symm

/-- Uniform large-$R$ boundedness $\frac{d}{dR}\hat{\mathbb{U}}^+(R, P) = O(1)$. -/
theorem deriv_coupledCoulombWavePlus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    deriv (coupledCoulombWavePlus deg A d d1 P z0) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have heq : deriv (coupledCoulombWavePlus deg A d d1 P z0) =ᶠ[atTop]
      fun R ↦ (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudePlus A d P z0) *
        diagCoulombWavePlus deg d d1 P R +
      coupledAmplitudePlus A d P z0 R * deriv (diagCoulombWavePlus deg d d1 P) R := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    dsimp only
    have hZ : HasDerivAt (coupledAmplitudePlus A d P z0)
        (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudePlus A d P z0) R := by
      have hfn : coupledAmplitudePlus A d P z0 =
          fun r : ℝ ↦ Matrix.diagonal z0 + (r : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0 :=
        funext fun r ↦ coupledAmplitudePlus_def A d P z0 r
      rw [hfn]
      exact hasDerivAt_const_add_inv_smul (Matrix.diagonal z0)
        (firstOrderAmplitudePlus A d P z0) hR.ne'
    have hU : HasDerivAt (diagCoulombWavePlus deg d d1 P)
        (deriv (diagCoulombWavePlus deg d d1 P) R) R :=
      ((diagCoulombWavePlus_contDiffAt deg d d1 hd1 hP hR).differentiableAt
        (by norm_num)).hasDerivAt
    have hfn_w : coupledCoulombWavePlus deg A d d1 P z0 =
        fun r ↦ coupledAmplitudePlus A d P z0 r * diagCoulombWavePlus deg d d1 P r :=
      funext fun r ↦ coupledCoulombWavePlus_def deg A d d1 P z0 r
    rw [hfn_w]
    exact (hasDerivAt_matrix_mul hZ hU).deriv
  refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
  have hZ' : (fun R : ℝ ↦ -(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudePlus A d P z0) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1 := ((inv_sq_smul_const_isBigO (firstOrderAmplitudePlus A d P z0)).neg_left).trans
      (rpow_neg_le_rpow_neg (by norm_num : (-2 : ℝ) ≤ 0))
    refine h1.congr' (Eventually.of_forall fun R ↦ by simp [neg_smul]) ?_
    exact (eventually_gt_atTop (0 : ℝ)).mono fun R _ ↦ Real.rpow_zero R
  have hZ : coupledAmplitudePlus A d P z0 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h0 : (fun _ : ℝ ↦ Matrix.diagonal z0) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    have h1 := (inv_smul_const_isBigO_inv (firstOrderAmplitudePlus A d P z0)).trans inv_isBigO_one
    exact (h0.add h1).congr_left fun R ↦ (coupledAmplitudePlus_def A d P z0 R).symm
  have ht1 : (fun R : ℝ ↦ (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudePlus A d P z0) *
      diagCoulombWavePlus deg d d1 P R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one] using hZ'.mul (diagCoulombWavePlus_isBigO_one deg d d1 hd1 hP)
  have ht2 : (fun R : ℝ ↦ coupledAmplitudePlus A d P z0 R *
      deriv (diagCoulombWavePlus deg d d1 P) R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one] using hZ.mul (deriv_diagCoulombWavePlus_isBigO_one deg d d1 hd1 hP)
  exact ht1.add ht2

/-- Uniform large-$R$ boundedness $\frac{d}{dR}\hat{\mathbb{U}}^-(R, P) = O(1)$. -/
theorem deriv_coupledCoulombWaveMinus_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    deriv (coupledCoulombWaveMinus deg A d d1 P z0) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have heq : deriv (coupledCoulombWaveMinus deg A d d1 P z0) =ᶠ[atTop]
      fun R ↦ (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0) *
        diagCoulombWaveMinus deg d d1 P R +
      coupledAmplitudeMinus A d P z0 R * deriv (diagCoulombWaveMinus deg d d1 P) R := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    dsimp only
    have hZ : HasDerivAt (coupledAmplitudeMinus A d P z0)
        (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0) R := by
      have hfn : coupledAmplitudeMinus A d P z0 =
          fun r : ℝ ↦ Matrix.diagonal z0 + (r : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0 :=
        funext fun r ↦ coupledAmplitudeMinus_def A d P z0 r
      rw [hfn]
      exact hasDerivAt_const_add_inv_smul (Matrix.diagonal z0)
        (firstOrderAmplitudeMinus A d P z0) hR.ne'
    have hU : HasDerivAt (diagCoulombWaveMinus deg d d1 P)
        (deriv (diagCoulombWaveMinus deg d d1 P) R) R :=
      ((diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR).differentiableAt
        (by norm_num)).hasDerivAt
    have hfn_w : coupledCoulombWaveMinus deg A d d1 P z0 =
        fun r ↦ coupledAmplitudeMinus A d P z0 r * diagCoulombWaveMinus deg d d1 P r :=
      funext fun r ↦ coupledCoulombWaveMinus_def deg A d d1 P z0 r
    rw [hfn_w]
    exact (hasDerivAt_matrix_mul hZ hU).deriv
  refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
  have hZ' : (fun R : ℝ ↦ -(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1 := ((inv_sq_smul_const_isBigO (firstOrderAmplitudeMinus A d P z0)).neg_left).trans
      (rpow_neg_le_rpow_neg (by norm_num : (-2 : ℝ) ≤ 0))
    refine h1.congr' (Eventually.of_forall fun R ↦ by simp [neg_smul]) ?_
    exact (eventually_gt_atTop (0 : ℝ)).mono fun R _ ↦ Real.rpow_zero R
  have hZ : coupledAmplitudeMinus A d P z0 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h0 : (fun _ : ℝ ↦ Matrix.diagonal z0) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    have h1 := (inv_smul_const_isBigO_inv (firstOrderAmplitudeMinus A d P z0)).trans inv_isBigO_one
    exact (h0.add h1).congr_left fun R ↦ (coupledAmplitudeMinus_def A d P z0 R).symm
  have ht1 : (fun R : ℝ ↦ (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0) *
      diagCoulombWaveMinus deg d d1 P R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one] using hZ'.mul (diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
  have ht2 : (fun R : ℝ ↦ coupledAmplitudeMinus A d P z0 R *
      deriv (diagCoulombWaveMinus deg d d1 P) R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one] using hZ.mul (deriv_diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
  exact ht1.add ht2

end Papers.arxiv_2206_07374
