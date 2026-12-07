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
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.SpecialFunctions.CoulombWave.Asymptotics
import PaperLib.Analysis.SpecialFunctions.CoulombWave.Basic

/-!
# Stage-1 Charge-Matrix Diagonalization and Leading Asymptotics

Formalization under standard Lean axioms of the Stage-1 unitary diagonalization of the Coulomb
charge matrix, the exact leading-equation solution `stage1ExactScattering`, and the $O(R^{-2})$
leading and full matrix ODE residuals of `stage1ShiftedScattering` from Section 3 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).

## Main declarations

* `exists_stage1_diagonalization`, `stage1ExactScattering_leadingResidual_eq_zero`,
  `stage1ExactScattering_matrixResidual_isBigO`, `stage1ShiftedScattering_leadingResidual_isBigO`,
  `stage1ShiftedScattering_matrixResidual_isBigO`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 279–357):
  - Stage-1 diagonalization and leading waves (`Eqs. CCE-Matr-0`, `D_0`, `CCE-Matr-00`, `E0`,
    `F-as-0`, `F-as-F-0`): `exists_stage1_diagonalization`,
    `stage1ExactScattering_leadingResidual_eq_zero`, `stage1ExactScattering_matrixResidual_isBigO`,
    `stage1ShiftedScattering_leadingResidual_isBigO`,
    `stage1ShiftedScattering_matrixResidual_isBigO`.

See `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`) regarding Eq. (`E0`) in the
Stage-1 leading equation (`CCE-Matr-0`): `stage1ShiftedScattering` leaves an $O(R^{-2})$
leading-equation residual, whereas `stage1ExactScattering` solves Eq. (`CCE-Matr-0`) identically
for all $R > 0$.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

/-- Existence of a unitary charge-matrix diagonalization
$\mathbb{V}^\dagger \mathbb{C} \mathbb{V} = \mathbb{D}_0 = \mathrm{diag}(d_K)$ for every
Hermitian charge matrix $\mathbb{C}$. -/
theorem exists_stage1_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    ∃ (V : Matrix ι ι ℂ) (d : ι → ℝ),
      V ∈ Matrix.unitaryGroup ι ℂ ∧ Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ) := by
  refine ⟨(hC.eigenvectorUnitary : Matrix ι ι ℂ), hC.eigenvalues, hC.eigenvectorUnitary.2, ?_⟩
  have hspec := hC.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose]
    at hspec
  simpa [Function.comp_def, RCLike.ofReal_real_eq_id] using hspec

private lemma mul_diag_mul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (w : ι → ℂ) (i j : ι) :
    (A * Matrix.diagonal w * B) i j = ∑ K : ι, A i K * B K j * w K := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

private lemma deriv_diag_mul_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ → ℂ) (A B : Matrix ι ι ℂ) {r : ℝ}
    (hu : ∀ K : ι, DifferentiableAt ℝ (u K) r) :
    DifferentiableAt ℝ (fun t ↦ A * Matrix.diagonal (fun K ↦ u K t) * B) r ∧
    deriv (fun t ↦ A * Matrix.diagonal (fun K ↦ u K t) * B) r =
      A * Matrix.diagonal (fun K ↦ deriv (u K) r) * B := by
  have hd : HasDerivAt (fun t ↦ A * Matrix.diagonal (fun K ↦ u K t) * B)
      (A * Matrix.diagonal (fun K ↦ deriv (u K) r) * B) r := by
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hfun : (fun t ↦ (A * Matrix.diagonal (fun K ↦ u K t) * B) i j) =
        fun t ↦ ∑ K : ι, A i K * B K j * u K t := funext fun t ↦ mul_diag_mul_entry A B _ i j
    rw [hfun, mul_diag_mul_entry A B (fun K ↦ deriv (u K) r) i j]
    exact HasDerivAt.fun_sum fun K _ ↦ (hu K).hasDerivAt.const_mul (A i K * B K j)
  exact ⟨hd.differentiableAt, hd.deriv⟩

private lemma deriv_deriv_stage1_comb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (um up : ι → ℝ → ℂ) (V S_hat : Matrix ι ι ℂ) {R : ℝ}
    (hm1 : ∀ K : ι, ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (um K) r)
    (hm2 : ∀ K : ι, DifferentiableAt ℝ (deriv (um K)) R)
    (hp1 : ∀ K : ι, ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (up K) r)
    (hp2 : ∀ K : ι, DifferentiableAt ℝ (deriv (up K)) R) :
    deriv (deriv fun r ↦
        V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ -
          V * Matrix.diagonal (fun K ↦ up K r) * Vᴴ * (V * S_hat * Vᴴ)) R =
      V * Matrix.diagonal (fun K ↦ deriv (deriv (um K)) R) * Vᴴ -
        V * Matrix.diagonal (fun K ↦ deriv (deriv (up K)) R) * Vᴴ * (V * S_hat * Vᴴ) := by
  let B := Vᴴ * (V * S_hat * Vᴴ)
  let Lm : ℝ → Matrix ι ι ℂ := fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ
  let Lp : ℝ → Matrix ι ι ℂ := fun r ↦ V * Matrix.diagonal (fun K ↦ up K r) * B
  have hcomb : (fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ -
        V * Matrix.diagonal (fun K ↦ up K r) * Vᴴ * (V * S_hat * Vᴴ)) = Lm - Lp := by
    ext r i j; dsimp [Lm, Lp, B]; simp [Matrix.mul_assoc]
  have hm_nhds : ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ Lm r ∧
      deriv Lm r = V * Matrix.diagonal (fun K ↦ deriv (um K) r) * Vᴴ :=
    (eventually_all.mpr hm1).mono fun r hr ↦ deriv_diag_mul_const um V Vᴴ hr
  have hp_nhds : ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ Lp r ∧
      deriv Lp r = V * Matrix.diagonal (fun K ↦ deriv (up K) r) * B :=
    (eventually_all.mpr hp1).mono fun r hr ↦ deriv_diag_mul_const up V B hr
  have hm2_res := deriv_diag_mul_const (fun K ↦ deriv (um K)) V Vᴴ hm2
  have hp2_res := deriv_diag_mul_const (fun K ↦ deriv (up K)) V B hp2
  have hL : deriv (fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ -
      V * Matrix.diagonal (fun K ↦ up K r) * Vᴴ * (V * S_hat * Vᴴ)) =ᶠ[𝓝 R]
      deriv Lm - deriv Lp := by
    rw [hcomb]; filter_upwards [hm_nhds, hp_nhds] with r hm hp; exact deriv_sub hm.1 hp.1
  have hm_eq : deriv Lm =ᶠ[𝓝 R] fun t ↦ V * Matrix.diagonal (fun K ↦ deriv (um K) t) * Vᴴ :=
    hm_nhds.mono fun _ h ↦ h.2
  have hp_eq : deriv Lp =ᶠ[𝓝 R] fun t ↦ V * Matrix.diagonal (fun K ↦ deriv (up K) t) * B :=
    hp_nhds.mono fun _ h ↦ h.2
  have hL2 : deriv (deriv (fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ -
      V * Matrix.diagonal (fun K ↦ up K r) * Vᴴ * (V * S_hat * Vᴴ))) R =
      deriv (deriv Lm) R - deriv (deriv Lp) R :=
    hL.deriv_eq.trans (deriv_sub (hm2_res.1.congr_of_eventuallyEq hm_eq)
      (hp2_res.1.congr_of_eventuallyEq hp_eq))
  have hm_deriv : deriv (deriv Lm) R =
      deriv (fun t ↦ V * Matrix.diagonal (fun K ↦ deriv (um K) t) * Vᴴ) R := hm_eq.deriv_eq
  have hp_deriv : deriv (deriv Lp) R =
      deriv (fun t ↦ V * Matrix.diagonal (fun K ↦ deriv (up K) t) * B) R := hp_eq.deriv_eq
  rw [hL2, hm_deriv, hp_deriv, hm2_res.2, hp2_res.2]
  simp [B, Matrix.mul_assoc]

private lemma stage1_diagonal_ode_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V S_hat : Matrix ι ι ℂ) (d : ι → ℝ) (um up d2m d2p : ι → ℂ) (P R : ℝ)
    (hVV' : Vᴴ * V = 1) (C : Matrix ι ι ℂ)
    (hC_eq : C = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ) :
    -(V * Matrix.diagonal d2m * Vᴴ - V * Matrix.diagonal d2p * Vᴴ * (V * S_hat * Vᴴ)) -
        ((P : ℂ) ^ 2) •
          (V * Matrix.diagonal um * Vᴴ - V * Matrix.diagonal up * Vᴴ * (V * S_hat * Vᴴ)) +
        ((R : ℂ)⁻¹ • C) *
          (V * Matrix.diagonal um * Vᴴ - V * Matrix.diagonal up * Vᴴ * (V * S_hat * Vᴴ)) =
      V * (-Matrix.diagonal d2m - ((P : ℂ) ^ 2) • Matrix.diagonal um +
            ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) * Matrix.diagonal um) * Vᴴ -
        V * (-Matrix.diagonal d2p - ((P : ℂ) ^ 2) • Matrix.diagonal up +
            ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) * Matrix.diagonal up) * Vᴴ *
          (V * S_hat * Vᴴ) := by
  have hmul_base : ∀ w : ι → ℂ, (R : ℂ)⁻¹ • C * (V * Matrix.diagonal w * Vᴴ) =
      V * (((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) * Matrix.diagonal w) * Vᴴ := by
    intro w
    calc (R : ℂ)⁻¹ • C * (V * Matrix.diagonal w * Vᴴ)
        = (R : ℂ)⁻¹ • (V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * (Vᴴ * V) *
            Matrix.diagonal w * Vᴴ) := by
          rw [hC_eq]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = V * (((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) * Matrix.diagonal w) * Vᴴ := by
          rw [hVV', Matrix.mul_one]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.mul_sub, hmul_base um, ← Matrix.mul_assoc ((R : ℂ)⁻¹ • C), hmul_base up, smul_sub]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  abel

private lemma rescaled_const_mul_diff (f : ℝ → ℂ) (c : ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hf1 : ∀ z : ℝ, 0 < z → ∃ w, HasDerivAt f w z)
    (hf2 : ∃ w2, HasDerivAt (deriv f) w2 (P * R)) :
    (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (fun t ↦ c * f (P * t)) r) ∧
    DifferentiableAt ℝ (deriv fun t ↦ c * f (P * t)) R ∧
    deriv (deriv fun t ↦ c * f (P * t)) R =
      c * deriv (deriv fun t ↦ f (P * t)) R := by
  have hmem : ∀ᶠ r in 𝓝 R, 0 < r := Ioi_mem_nhds hR
  have haff : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ P * t) P r := fun r ↦ by
    simpa using (hasDerivAt_id r).const_mul P
  have hd_base : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun t ↦ f (P * t)) r := fun r hr ↦
    ((hf1 (P * r) (mul_pos hP hr)).choose_spec.scomp r (haff r)).differentiableAt
  have hev0 : deriv (fun t ↦ f (P * t)) =ᶠ[𝓝 R] fun r ↦ (P : ℂ) * deriv f (P * r) := by
    filter_upwards [hmem] with r hr
    obtain ⟨w, hw⟩ := hf1 (P * r) (mul_pos hP hr)
    have hcomp : HasDerivAt (fun t ↦ f (P * t)) (P • w) r := hw.scomp r (haff r)
    rw [hcomp.deriv, hw.deriv, Complex.real_smul, mul_comm]
  obtain ⟨w2, hw2⟩ := hf2
  have hd2_base : DifferentiableAt ℝ (deriv fun t ↦ f (P * t)) R :=
    ((hw2.differentiableAt.comp R (differentiableAt_id.const_mul P)).const_mul
      (P : ℂ)).congr_of_eventuallyEq hev0
  have hev1 : deriv (fun t ↦ c * f (P * t)) =ᶠ[𝓝 R]
      fun r ↦ c * deriv (fun t ↦ f (P * t)) r :=
    hmem.mono fun r hr ↦ deriv_const_mul c (hd_base r hr)
  refine ⟨hmem.mono fun r hr ↦ (hd_base r hr).const_mul c,
    (hd2_base.const_mul c).congr_of_eventuallyEq hev1, ?_⟩
  rw [hev1.deriv_eq, deriv_const_mul c hd2_base]

/-- Exact Stage-1 scattering wave matrix `stage1ExactScattering` solves the leading matrix
Coulomb ODE (`Eq. CCE-Matr-0`) identically for all $R > 0$. -/
theorem stage1ExactScattering_leadingResidual_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (deg : ι → ℕ) (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ)
    {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ)) :
    coulombLeadingResidual C P (stage1ExactScattering deg V d S_hat P) R = 0 := by
  have hVV : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hC_eq : C = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by
    calc C = (V * Vᴴ) * C * (V * Vᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * C * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by rw [hdiag]
  let cP : ι → ℂ := fun K ↦
    partialWavePrefactor (deg K) * Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2)
  let cM : ι → ℂ := fun K ↦
    partialWavePrefactor (deg K) * Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2)
  let up : ι → ℝ → ℂ := fun K r ↦
    cP K * Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * r)
  let um : ι → ℝ → ℂ := fun K r ↦
    cM K * Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * r)
  have hsc_eq : stage1ExactScattering deg V d S_hat P =
      fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ -
        V * Matrix.diagonal (fun K ↦ up K r) * Vᴴ * (V * S_hat * Vᴴ) := by
    ext r i j; rw [stage1ExactScattering_def, stage1ExactWaveMinus_def, stage1ExactWavePlus_def]
  have hode_res : ∀ (f : ℝ → ℂ) (c : ℂ) (d' : ℝ),
      (∀ z : ℝ, 0 < z → ∃ w, HasDerivAt f w z) → (∃ w2, HasDerivAt (deriv f) w2 (P * R)) →
      (-deriv (deriv fun t ↦ f (P * t)) R +
        ((d' : ℂ) / (R : ℂ) - (P : ℂ) ^ 2) * f (P * R) = 0) →
      (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (fun t ↦ c * f (P * t)) r) ∧
        DifferentiableAt ℝ (deriv fun t ↦ c * f (P * t)) R ∧
        -deriv (deriv fun t ↦ c * f (P * t)) R +
          ((d' : ℂ) / (R : ℂ) - (P : ℂ) ^ 2) * (c * f (P * R)) = 0 :=
    fun f c d' hf1 hf2 hode ↦ by
      obtain ⟨hd1, hd2, hdd⟩ := rescaled_const_mul_diff f c hP hR hf1 hf2
      exact ⟨hd1, hd2, by rw [hdd]; linear_combination c * hode⟩
  have hp_diff : ∀ K : ι, (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (up K) r) ∧
      DifferentiableAt ℝ (deriv (up K)) R ∧
      -deriv (deriv (up K)) R + ((d K : ℂ) / (R : ℂ) - (P : ℂ) ^ 2) * up K R = 0 := fun K ↦ by
    have hode := Complex.coulombWavePlus_rescaled_ode le_rfl (d K) hP hR
    simp only [Complex.ofReal_zero, zero_add, zero_mul, zero_div, add_zero] at hode
    simpa only [up, sommerfeldParam_def] using
      hode_res (Complex.coulombWavePlus 0 (d K / (2 * P))) (cP K) (d K)
        (fun z hz ↦ Complex.hasDerivAt_coulombWavePlus le_rfl (d K / (2 * P)) hz)
        (Complex.hasDerivAt_deriv_coulombWavePlus le_rfl (d K / (2 * P)) (mul_pos hP hR)) hode
  have hm_diff : ∀ K : ι, (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (um K) r) ∧
      DifferentiableAt ℝ (deriv (um K)) R ∧
      -deriv (deriv (um K)) R + ((d K : ℂ) / (R : ℂ) - (P : ℂ) ^ 2) * um K R = 0 := fun K ↦ by
    have hode := Complex.coulombWaveMinus_rescaled_ode le_rfl (d K) hP hR
    simp only [Complex.ofReal_zero, zero_add, zero_mul, zero_div, add_zero] at hode
    simpa only [um, sommerfeldParam_def] using
      hode_res (Complex.coulombWaveMinus 0 (d K / (2 * P))) (cM K) (d K)
        (fun z hz ↦ Complex.hasDerivAt_coulombWaveMinus le_rfl (d K / (2 * P)) hz)
        (Complex.hasDerivAt_deriv_coulombWaveMinus le_rfl (d K / (2 * P)) (mul_pos hP hR)) hode
  rw [coulombLeadingResidual_def, hsc_eq, deriv_deriv_stage1_comb um up V S_hat
      (fun K ↦ (hm_diff K).1) (fun K ↦ (hm_diff K).2.1)
      (fun K ↦ (hp_diff K).1) (fun K ↦ (hp_diff K).2.1),
    stage1_diagonal_ode_conjugate V S_hat d (fun K ↦ um K R) (fun K ↦ up K R)
      (fun K ↦ deriv (deriv (um K)) R) (fun K ↦ deriv (deriv (up K)) R) P R hVV' C hC_eq]
  have hdiag_zero : ∀ w : ι → ℝ → ℂ,
      (∀ K, -deriv (deriv (w K)) R + ((d K : ℂ) / (R : ℂ) - (P : ℂ) ^ 2) * w K R = 0) →
      -Matrix.diagonal (fun K ↦ deriv (deriv (w K)) R) -
        ((P : ℂ) ^ 2) • Matrix.diagonal (fun K ↦ w K R) +
        ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) *
          Matrix.diagonal (fun K ↦ w K R) = 0 := fun w hw ↦ by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, Matrix.zero_apply]
      have hi := hw i; rw [div_eq_mul_inv] at hi; linear_combination hi
    · simp [hij, Matrix.smul_apply]
  rw [hdiag_zero um fun K ↦ (hm_diff K).2.2, hdiag_zero up fun K ↦ (hp_diff K).2.2]; simp

private lemma inv_sub_shifted_isBigO (d P θ : ℝ) :
    (fun R : ℝ ↦ ((d : ℂ) / (R : ℂ) - (d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ))))
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  by_cases hP : P = 0
  · subst hP; simp [Asymptotics.isBigO_zero]
  · refine isBigO_iff.mpr ⟨2 * |d * θ / P|, ?_⟩
    filter_upwards [eventually_gt_atTop (max 1 (2 * |θ / P|))] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR.le)
    have hhalf : |θ / P| < R / 2 := by
      have := (le_max_right (1 : ℝ) (2 * |θ / P|)).trans_lt hR; linarith
    have hsh_pos : R / 2 < R - θ / P := by linarith [le_abs_self (θ / P), neg_abs_le (θ / P)]
    have hsh_ne : (R : ℂ) - (θ : ℂ) / (P : ℂ) ≠ 0 :=
      by exact_mod_cast (lt_trans (by positivity) hsh_pos).ne'
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
    have hdiff : (d : ℂ) / (R : ℂ) - (d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) =
        -((d * θ / P : ℝ) : ℂ) / ((R : ℂ) * ((R : ℂ) - (θ : ℂ) / (P : ℂ))) := by
      field_simp; push_cast; ring
    rw [hdiff, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR0.le,
      show ((R : ℂ) - (θ : ℂ) / (P : ℂ)) = ((R - θ / P : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (lt_trans (by positivity) hsh_pos).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR0.le _)]
    calc |d * θ / P| / (R * (R - θ / P))
        ≤ |d * θ / P| / (R ^ 2 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      _ = 2 * |d * θ / P| * R ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hR0.le, Real.rpow_two]; ring

private lemma shifted_coulombWave_isBigO_one (L η P θ : ℝ) (hL : 0 ≤ L) (hP : 0 < P) :
    (fun R : ℝ ↦ Complex.coulombWavePlus L η (P * R - θ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun R : ℝ ↦ Complex.coulombWaveMinus L η (P * R - θ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have ht : Tendsto (fun R : ℝ ↦ P * R - θ) atTop atTop :=
    (tendsto_const_nhds.pos_mul_atTop hP tendsto_id).atTop_add tendsto_const_nhds
  exact ⟨(Complex.coulombWavePlus_isBigO_one hL η).comp_tendsto ht,
    (Complex.coulombWaveMinus_isBigO_one hL η).comp_tendsto ht⟩

private lemma shifted_ode_to_residual (f : ℝ → ℂ) (c : ℂ) (d P θ R : ℝ) (hP : 0 < P)
    (hPR : 0 < P * R - θ)
    (hf1 : ∀ z : ℝ, 0 < z → ∃ w, HasDerivAt f w z)
    (hf2 : ∃ w2, HasDerivAt (deriv f) w2 (P * R - θ))
    (hode : -deriv (deriv f) (P * R - θ) +
      (2 * ((d / (2 * P) : ℝ) : ℂ) / ((P * R - θ : ℝ) : ℂ) - 1) * f (P * R - θ) = 0) :
    (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (fun t ↦ c * f (P * t - θ)) r) ∧
    DifferentiableAt ℝ (deriv fun t ↦ c * f (P * t - θ)) R ∧
    -deriv (deriv fun t ↦ c * f (P * t - θ)) R +
      ((d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * (c * f (P * R - θ)) = 0 := by
  have hmem : ∀ᶠ r in 𝓝 R, 0 < P * r - θ :=
    (continuous_const.mul continuous_id |>.sub continuous_const).isOpen_preimage _ isOpen_Ioi
      |>.mem_nhds hPR
  have haff : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ P * t - θ) P r := fun r ↦ by
    simpa using ((hasDerivAt_id r).const_mul P).sub_const θ
  have hd1 : ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (fun t ↦ f (P * t - θ)) r :=
    hmem.mono fun r hr ↦ ((hf1 (P * r - θ) hr).choose_spec.scomp r (haff r)).differentiableAt
  have hev1 : deriv (fun t ↦ f (P * t - θ)) =ᶠ[𝓝 R]
      fun r : ℝ ↦ (P : ℂ) * deriv f (P * r - θ) := by
    filter_upwards [hmem] with r hr
    obtain ⟨w, hw⟩ := hf1 (P * r - θ) hr
    have hcomp : HasDerivAt (fun t ↦ f (P * t - θ)) (P • w) r := hw.scomp r (haff r)
    rw [hcomp.deriv, hw.deriv, Complex.real_smul, mul_comm]
  obtain ⟨w2, hw2⟩ := hf2
  have hcomp2 : HasDerivAt (fun r ↦ (P : ℂ) * deriv f (P * r - θ)) ((P : ℂ) * (P • w2)) R := by
    have hs : HasDerivAt (deriv f ∘ fun t : ℝ ↦ P * t - θ) (P • w2) R := hw2.scomp R (haff R)
    exact hs.const_mul (P : ℂ)
  have hd2 := hcomp2.differentiableAt.congr_of_eventuallyEq hev1
  have hconst_eq : deriv (fun t ↦ c * f (P * t - θ)) =ᶠ[𝓝 R]
      fun r ↦ c * deriv (fun s ↦ f (P * s - θ)) r := hd1.mono fun r hr ↦ deriv_const_mul c hr
  have hPR_ne : ((P * R - θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPR.ne'
  have hP_ne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hsh_ne : (R : ℂ) - (θ : ℂ) / (P : ℂ) ≠ 0 := fun h ↦ hPR_ne <| by
    calc ((P * R - θ : ℝ) : ℂ) = (P : ℂ) * ((R : ℂ) - (θ : ℂ) / (P : ℂ)) := by
          push_cast; field_simp
      _ = 0 := by rw [h, mul_zero]
  have harg : (2 * ((d / (2 * P) : ℝ) : ℂ) / ((P * R - θ : ℝ) : ℂ) - 1) * (P : ℂ) ^ 2 =
      (d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2 := by push_cast; field_simp
  refine ⟨hd1.mono fun r hr ↦ hr.const_mul c,
    (hd2.const_mul c).congr_of_eventuallyEq hconst_eq, ?_⟩
  rw [hconst_eq.deriv_eq, deriv_const_mul c hd2, hev1.deriv_eq, hcomp2.deriv,
    Complex.real_smul, ← hw2.deriv]
  calc -(c * ((P : ℂ) * ((P : ℂ) * deriv (deriv f) (P * R - θ)))) +
        ((d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * (c * f (P * R - θ))
      = c * (P : ℂ) ^ 2 * (-deriv (deriv f) (P * R - θ) +
          (2 * ((d / (2 * P) : ℝ) : ℂ) / ((P * R - θ : ℝ) : ℂ) - 1) * f (P * R - θ)) := by
        rw [← harg]; ring
    _ = 0 := by rw [hode, mul_zero]

private lemma isBigO_rpow_neg_one_sq_of_inv {f : ℝ → ℂ} (hf : f =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun R : ℝ ↦ (((R : ℂ) ^ 2)⁻¹) * f R) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have hinv : (fun R : ℝ ↦ (((R : ℂ) ^ 2)⁻¹ : ℂ)) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [one_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le, Real.rpow_two]
  simpa only [mul_one] using hinv.mul hf

private lemma isBigO_finset_sum_complex {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℂ)
    (g : ℝ → ℝ) (l : Filter ℝ) (hf : ∀ i ∈ S, f i =O[l] g) :
    (fun R ↦ ∑ i ∈ S, f i R) =O[l] g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Stage-1 shifted-argument scattering matrix `stage1ShiftedScattering` leaves an $O(R^{-2})$
residual in the leading Coulomb equation (`Eq. CCE-Matr-0`). -/
theorem stage1ShiftedScattering_leadingResidual_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (deg : ι → ℕ) (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ)
    {P : ℝ} (hP : 0 < P)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ)) :
    coulombLeadingResidual C P (stage1ShiftedScattering deg V d S_hat P)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have hVV : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hC_eq : C = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by
    calc C = (V * Vᴴ) * C * (V * Vᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * C * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by rw [hdiag]
  let θ : ι → ℝ := fun K ↦ hyperEll (deg K) * Real.pi / 2
  let cK : ι → ℂ := fun K ↦ partialWavePrefactor (deg K)
  let up : ι → ℝ → ℂ := fun K r ↦
    cK K * Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * r - θ K)
  let um : ι → ℝ → ℂ := fun K r ↦
    cK K * Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * r - θ K)
  have hsc_eq : stage1ShiftedScattering deg V d S_hat P =
      fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ -
        V * Matrix.diagonal (fun K ↦ up K r) * Vᴴ * (V * S_hat * Vᴴ) := by
    ext r i j
    rw [stage1ShiftedScattering_def, stage1ShiftedWaveMinus_def, stage1ShiftedWavePlus_def]
  let errMat : ℝ → Matrix ι ι ℂ := fun R ↦
    V * Matrix.diagonal (fun K ↦
        ((d K : ℂ) / (R : ℂ) - (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * um K R) * Vᴴ -
      V * Matrix.diagonal (fun K ↦
        ((d K : ℂ) / (R : ℂ) - (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * up K R) * Vᴴ *
        (V * S_hat * Vᴴ)
  have herr_bigO : errMat =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    rw [matrix_isBigO_iff_entry]; intro i j
    have hm_O : ∀ K : ι, (fun R : ℝ ↦ um K R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := fun K ↦
      ((shifted_coulombWave_isBigO_one 0 (sommerfeldParam (d K) P) P (θ K)
        le_rfl hP).2).const_mul_left (cK K)
    have hp_O : ∀ K : ι, (fun R : ℝ ↦ up K R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := fun K ↦
      ((shifted_coulombWave_isBigO_one 0 (sommerfeldParam (d K) P) P (θ K)
        le_rfl hP).1).const_mul_left (cK K)
    have herr_m : ∀ K : ι, (fun R : ℝ ↦ ((d K : ℂ) / (R : ℂ) -
          (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * um K R)
        =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := fun K ↦ by
      simpa only [mul_one] using (inv_sub_shifted_isBigO (d K) P (θ K)).mul (hm_O K)
    have herr_p : ∀ K : ι, (fun R : ℝ ↦ ((d K : ℂ) / (R : ℂ) -
          (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * up K R)
        =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := fun K ↦ by
      simpa only [mul_one] using (inv_sub_shifted_isBigO (d K) P (θ K)).mul (hp_O K)
    have hsum1 := isBigO_finset_sum_complex Finset.univ
      (fun K R ↦ V i K * Vᴴ K j * (((d K : ℂ) / (R : ℂ) -
        (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * um K R))
      _ _ fun K _ ↦ (herr_m K).const_mul_left _
    have hsum2 := isBigO_finset_sum_complex Finset.univ
      (fun K R ↦ V i K * (Vᴴ * (V * S_hat * Vᴴ)) K j * (((d K : ℂ) / (R : ℂ) -
        (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * up K R))
      _ _ fun K _ ↦ (herr_p K).const_mul_left _
    refine (hsum1.sub hsum2).congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
    dsimp only [errMat]
    rw [Matrix.sub_apply, Matrix.mul_assoc _ Vᴴ (V * S_hat * Vᴴ),
      mul_diag_mul_entry V Vᴴ _ i j, mul_diag_mul_entry V (Vᴴ * (V * S_hat * Vᴴ)) _ i j]
  refine herr_bigO.congr' ?_ (EventuallyEq.refl _ _)
  have hbig : ∀ᶠ R : ℝ in atTop, ∀ K : ι, 0 < P * R - θ K := eventually_all.mpr fun K ↦
    ((tendsto_const_nhds.pos_mul_atTop hP tendsto_id).atTop_add
      tendsto_const_nhds).eventually_gt_atTop 0
  filter_upwards [hbig, eventually_gt_atTop (0 : ℝ)] with R hPR _
  have hode_shift : ∀ (f : ℝ → ℂ) (c : ℂ) (d' θ' : ℝ),
      0 < P * R - θ' →
      (∀ z : ℝ, 0 < z → ∃ w, HasDerivAt f w z) →
      (∃ w2, HasDerivAt (deriv f) w2 (P * R - θ')) →
      (-deriv (deriv f) (P * R - θ') +
        (2 * ((d' / (2 * P) : ℝ) : ℂ) / ((P * R - θ' : ℝ) : ℂ) - 1) * f (P * R - θ') = 0) →
      (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (fun t ↦ c * f (P * t - θ')) r) ∧
        DifferentiableAt ℝ (deriv fun t ↦ c * f (P * t - θ')) R ∧
        -deriv (deriv fun t ↦ c * f (P * t - θ')) R +
          ((d' : ℂ) / ((R : ℂ) - (θ' : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) *
            (c * f (P * R - θ')) = 0 := fun f c d' θ' hPR' hf1 hf2 hode ↦
    shifted_ode_to_residual f c d' P θ' R hP hPR' hf1 hf2 hode
  have hm_shift : ∀ K : ι, (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (um K) r) ∧
      DifferentiableAt ℝ (deriv (um K)) R ∧
      -deriv (deriv (um K)) R +
        ((d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * um K R = 0 := fun K ↦ by
    have hode := Complex.coulombWaveMinus_ode le_rfl (sommerfeldParam (d K) P) (hPR K)
    simp only [Complex.ofReal_zero, zero_add, zero_mul, zero_div, add_zero,
      sommerfeldParam_def] at hode
    simpa only [um, sommerfeldParam_def] using hode_shift
      (Complex.coulombWaveMinus 0 (d K / (2 * P))) (cK K) (d K) (θ K) (hPR K)
      (fun z hz ↦ Complex.hasDerivAt_coulombWaveMinus le_rfl (d K / (2 * P)) hz)
      (Complex.hasDerivAt_deriv_coulombWaveMinus le_rfl (d K / (2 * P)) (hPR K)) hode
  have hp_shift : ∀ K : ι, (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (up K) r) ∧
      DifferentiableAt ℝ (deriv (up K)) R ∧
      -deriv (deriv (up K)) R +
        ((d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * up K R = 0 := fun K ↦ by
    have hode := Complex.coulombWavePlus_ode le_rfl (sommerfeldParam (d K) P) (hPR K)
    simp only [Complex.ofReal_zero, zero_add, zero_mul, zero_div, add_zero,
      sommerfeldParam_def] at hode
    simpa only [up, sommerfeldParam_def] using hode_shift
      (Complex.coulombWavePlus 0 (d K / (2 * P))) (cK K) (d K) (θ K) (hPR K)
      (fun z hz ↦ Complex.hasDerivAt_coulombWavePlus le_rfl (d K / (2 * P)) hz)
      (Complex.hasDerivAt_deriv_coulombWavePlus le_rfl (d K / (2 * P)) (hPR K)) hode
  rw [coulombLeadingResidual_def, hsc_eq, deriv_deriv_stage1_comb um up V S_hat
      (fun K ↦ (hm_shift K).1) (fun K ↦ (hm_shift K).2.1)
      (fun K ↦ (hp_shift K).1) (fun K ↦ (hp_shift K).2.1),
    stage1_diagonal_ode_conjugate V S_hat d (fun K ↦ um K R) (fun K ↦ up K R)
      (fun K ↦ deriv (deriv (um K)) R) (fun K ↦ deriv (deriv (up K)) R) P R hVV' C hC_eq]
  have hdiag_eq : ∀ w : ι → ℝ → ℂ, (∀ K, -deriv (deriv (w K)) R +
        ((d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * w K R = 0) →
      -Matrix.diagonal (fun K ↦ deriv (deriv (w K)) R) -
        ((P : ℂ) ^ 2) • Matrix.diagonal (fun K ↦ w K R) +
        ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) * Matrix.diagonal (fun K ↦ w K R) =
      Matrix.diagonal fun K ↦
        ((d K : ℂ) / (R : ℂ) - (d K : ℂ) / ((R : ℂ) - (θ K : ℂ) / (P : ℂ))) * w K R := by
    intro w hw; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      have hi := hw i; rw [div_eq_mul_inv] at hi ⊢; linear_combination hi
    · simp [hij, Matrix.smul_apply]
  rw [hdiag_eq um fun K ↦ (hm_shift K).2.2, hdiag_eq up fun K ↦ (hp_shift K).2.2]

/-- Full coupled-channel matrix Schrödinger residual of the Stage-1 asymptotic scattering matrix
`stage1ShiftedScattering` is $O(R^{-2})$ as $R \to +\infty$ (`Eq. F-as-F-0`). -/
theorem stage1ShiftedScattering_matrixResidual_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (deg : ι → ℕ) (L V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ)
    {P : ℝ} (hP : 0 < P) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ)) :
    coulombMatrixResidual C L P (stage1ShiftedScattering deg V d S_hat P)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have hlead := stage1ShiftedScattering_leadingResidual_isBigO deg V d S_hat hP hV hdiag
  have hcent : (fun R : ℝ ↦ (((R : ℂ) ^ 2)⁻¹ • L) * stage1ShiftedScattering deg V d S_hat P R)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    rw [matrix_isBigO_iff_entry]; intro i j
    have hsc_O : ∀ a b : ι, (fun R : ℝ ↦ stage1ShiftedScattering deg V d S_hat P R a b)
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := fun a b ↦ by
      let θ : ι → ℝ := fun K ↦ hyperEll (deg K) * Real.pi / 2
      have hs1 := isBigO_finset_sum_complex Finset.univ
        (fun K R ↦ V a K * Vᴴ K b * (partialWavePrefactor (deg K) *
          Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * R - θ K)))
        _ _ fun K _ ↦ (((shifted_coulombWave_isBigO_one 0 (sommerfeldParam (d K) P) P (θ K)
          le_rfl hP).2).const_mul_left _).const_mul_left _
      have hs2 := isBigO_finset_sum_complex Finset.univ
        (fun K R ↦ V a K * (Vᴴ * (V * S_hat * Vᴴ)) K b * (partialWavePrefactor (deg K) *
          Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * R - θ K)))
        _ _ fun K _ ↦ (((shifted_coulombWave_isBigO_one 0 (sommerfeldParam (d K) P) P (θ K)
          le_rfl hP).1).const_mul_left _).const_mul_left _
      refine (hs1.sub hs2).congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
      dsimp only
      rw [stage1ShiftedScattering_def, stage1ShiftedWaveMinus_def, stage1ShiftedWavePlus_def,
        Matrix.sub_apply, Matrix.mul_assoc _ Vᴴ (V * S_hat * Vᴴ),
        mul_diag_mul_entry V Vᴴ _ a b, mul_diag_mul_entry V (Vᴴ * (V * S_hat * Vᴴ)) _ a b]
    have hsum := isBigO_finset_sum_complex Finset.univ
      (fun l R ↦ L i l * ((((R : ℂ) ^ 2)⁻¹) * stage1ShiftedScattering deg V d S_hat P R l j))
      _ _ fun l _ ↦ (isBigO_rpow_neg_one_sq_of_inv (hsc_O l j)).const_mul_left (L i l)
    refine hsum.congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  refine (hlead.add hcent).congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only; rw [coulombMatrixResidual_def, coulombLeadingResidual_def, Matrix.add_mul]; abel

/-- Full coupled-channel matrix Schrödinger residual of the exact Stage-1 asymptotic scattering
matrix `stage1ExactScattering` is $O(R^{-2})$ as $R \to +\infty$ (`Eq. F-as-F-0`). -/
theorem stage1ExactScattering_matrixResidual_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (deg : ι → ℕ) (L V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ)
    {P : ℝ} (hP : 0 < P) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ)) :
    coulombMatrixResidual C L P (stage1ExactScattering deg V d S_hat P)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have hlead : coulombLeadingResidual C P (stage1ExactScattering deg V d S_hat P)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) :=
    (isBigO_zero _ atTop).congr'
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun R hR ↦
        (stage1ExactScattering_leadingResidual_eq_zero deg V d S_hat hP hR hV hdiag).symm)
      (EventuallyEq.refl _ _)
  have hcent : (fun R : ℝ ↦ (((R : ℂ) ^ 2)⁻¹ • L) * stage1ExactScattering deg V d S_hat P R)
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    rw [matrix_isBigO_iff_entry]; intro i j
    have hsc_O : ∀ a b : ι, (fun R : ℝ ↦ stage1ExactScattering deg V d S_hat P R a b)
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := fun a b ↦ by
      have hs1 := isBigO_finset_sum_complex Finset.univ
        (fun K R ↦ V a K * Vᴴ K b * (partialWavePrefactor (deg K) *
          Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
          Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * R)))
        _ _ fun K _ ↦ by
          have hw := (shifted_coulombWave_isBigO_one 0 (sommerfeldParam (d K) P) P 0 le_rfl hP).2
          simp only [sub_zero] at hw
          simpa only [mul_assoc] using hw.const_mul_left (V a K * Vᴴ K b *
            (partialWavePrefactor (deg K) *
              Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2)))
      have hs2 := isBigO_finset_sum_complex Finset.univ
        (fun K R ↦ V a K * (Vᴴ * (V * S_hat * Vᴴ)) K b * (partialWavePrefactor (deg K) *
          Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
          Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * R)))
        _ _ fun K _ ↦ by
          have hw := (shifted_coulombWave_isBigO_one 0 (sommerfeldParam (d K) P) P 0 le_rfl hP).1
          simp only [sub_zero] at hw
          simpa only [mul_assoc] using hw.const_mul_left (V a K * (Vᴴ * (V * S_hat * Vᴴ)) K b *
            (partialWavePrefactor (deg K) *
              Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2)))
      refine (hs1.sub hs2).congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
      dsimp only
      rw [stage1ExactScattering_def, stage1ExactWaveMinus_def, stage1ExactWavePlus_def,
        Matrix.sub_apply, Matrix.mul_assoc _ Vᴴ (V * S_hat * Vᴴ),
        mul_diag_mul_entry V Vᴴ _ a b, mul_diag_mul_entry V (Vᴴ * (V * S_hat * Vᴴ)) _ a b]
    have hsum := isBigO_finset_sum_complex Finset.univ
      (fun l R ↦ L i l * ((((R : ℂ) ^ 2)⁻¹) * stage1ExactScattering deg V d S_hat P R l j))
      _ _ fun l _ ↦ (isBigO_rpow_neg_one_sq_of_inv (hsc_O l j)).const_mul_left (L i l)
    refine hsum.congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  refine (hlead.add hcent).congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only; rw [coulombMatrixResidual_def, coulombLeadingResidual_def, Matrix.add_mul]; abel

end Papers.arxiv_2206_07374
