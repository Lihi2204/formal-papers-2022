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
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Right-Hand Adiabatic Conjugation Counterexample (`Eqs. F-hat`, `F-as`)

Formalization under standard Lean axioms of the compiling counterexample and sharpness theorems
on both abstract finite-channel systems and the concrete non-commuting two-channel three-body
Coulomb system (`c = ![1, 0, 0]`, degrees `0` and `2`) for the literal two-sided
$\mathbb{W}^\dagger(R)$-conjugation discrepancy (`Eqs. F-hat`, `F-as`,
`3B-Coulomb-en.tex:387,578`) documented in `Papers/arxiv_2206_07374/README.md`
(`## Formalization Notes`):

* `coulombScatteringTwoSided_matrixResidual_not_isBigO_neg_three`: whenever
  $[\mathbb{C}, \mathbb{L}] \ne 0$ with simple eigenvalues of $\mathbb{C}$ and nonvanishing
  leading amplitudes $z^{(0)-}_K \ne 0$, `coulombScatteringTwoSided` with
  $\hat{\mathbb{S}}_c = 0$ leaves a $\Theta(R^{-2})$ right-derivative residual in
  `coulombMatrixResidual` that is neither $o(R^{-2})$ nor $O(R^{-3})$.
* `threeBody_coulombScatteringTwoSided_not_isBigO_neg_three`: instantiates the counterexample on
  the concrete non-commuting three-body Coulomb witness while contrasting it with the $O(R^{-3})$
  decay of the repaired one-sided representation `coulombScatteringAsymp`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2206_07374

private lemma exists_adiabaticConnection_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ))
    (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j)
    (hCL : C * L ≠ L * C) :
    ∃ K₀ N₀ : ι, adiabaticConnection V L d K₀ N₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  let L_hat : Matrix ι ι ℂ := Vᴴ * L * V
  have hL_diag : L_hat = Matrix.diagonal (fun i ↦ L_hat i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      have hA0 := hall i j
      simp only [adiabaticConnection_def, Matrix.of_apply, hij, ↓reduceIte] at hA0
      have hden : ((d i - d j : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hsim i j hij))
      have hnum := (div_eq_zero_iff.mp hA0).resolve_right hden
      exact neg_eq_zero.mp hnum
  have hC_eq : C = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by
    calc C = (V * Vᴴ) * C * (V * Vᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * C * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by rw [hdiag]
  have hL_eq : L = V * L_hat * Vᴴ := by
    calc L = (V * Vᴴ) * L * (V * Vᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * L * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  have hcomm_diag :
      Matrix.diagonal (fun K ↦ (d K : ℂ)) * L_hat =
        L_hat * Matrix.diagonal (fun K ↦ (d K : ℂ)) := by
    rw [hL_diag]
    exact sub_eq_zero.mp (commutator_diagonal_diagonal _ _)
  apply hCL
  calc C * L
      = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * (Vᴴ * V) * L_hat * Vᴴ := by
          rw [hC_eq, hL_eq]; simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun K ↦ (d K : ℂ)) * L_hat) * Vᴴ := by
          rw [hVV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * (L_hat * Matrix.diagonal (fun K ↦ (d K : ℂ))) * Vᴴ := by rw [hcomm_diag]
    _ = V * L_hat * (Vᴴ * V) * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by
          rw [hVV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = L * C := by rw [hC_eq, hL_eq]; simp only [Matrix.mul_assoc]

private lemma hasDerivAt_matrix_const_err {ι : Type*} (r : ℝ) (S : Matrix ι ι ℂ) :
    HasDerivAt (fun _ : ℝ ↦ S) 0 r :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const r (S i j)

private lemma contDiffAt_matrix_of_entries_err {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ}
    {R : ℝ} (h : ∀ K N : ι, ContDiffAt ℝ 2 (fun r ↦ F r K N) R) : ContDiffAt ℝ 2 F R := by
  let lm : (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact lm.toContinuousLinearMap.contDiff.contDiffAt.comp R
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j)

private lemma contDiffAt_matrix_mul_err {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℂ} {R : ℝ}
    (hA : ContDiffAt ℝ 2 A R) (hB : ContDiffAt ℝ 2 B R) :
    ContDiffAt ℝ 2 (fun r ↦ A r * B r) R := by
  refine contDiffAt_matrix_of_entries_err fun K N ↦ ?_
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

private lemma contDiffAt_conjTranspose_sub_const {ι : Type*} [Fintype ι] {W : ℝ → Matrix ι ι ℂ}
    (V : Matrix ι ι ℂ) {R : ℝ} (hW : ContDiffAt ℝ 2 W R) :
    ContDiffAt ℝ 2 (fun r ↦ (W r)ᴴ - Vᴴ) R := by
  refine contDiffAt_matrix_of_entries_err fun K N ↦ ?_
  let proj : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M N K, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h1 : ContDiffAt ℝ 2 (fun r ↦ star (W r N K)) R :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp R
      (proj.toContinuousLinearMap.contDiff.contDiffAt.comp R hW)
  exact (h1.sub (contDiffAt_const (c := star (V N K)))).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by simp [Matrix.sub_apply, Matrix.conjTranspose_apply])

private lemma coulombMatrixResidual_right_mul_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C L V : Matrix ι ι ℂ) (P : ℝ) (G Δ : ℝ → Matrix ι ι ℂ) {R : ℝ}
    (hVV' : Vᴴ * V = 1) (hG : ContDiffAt ℝ 2 G R) (hΔ : ContDiffAt ℝ 2 Δ R) :
    coulombMatrixResidual C L P (fun r ↦ G r * Vᴴ + G r * Δ r) R =
      coulombMatrixResidual C L P (fun r ↦ G r * Vᴴ) R +
        coulombMatrixResidual C L P (fun r ↦ G r * Vᴴ) R * (V * Δ R) -
        (2 : ℂ) • (deriv G R * deriv Δ R) -
        G R * deriv (deriv Δ) R := by
  have hd_GV : ∀ r, ContDiffAt ℝ 2 G r → deriv (fun t ↦ G t * Vᴴ) r = deriv G r * Vᴴ :=
    fun r hr ↦ by
      have h := hasDerivAt_matrix_mul (hr.differentiableAt (by norm_num)).hasDerivAt
        (hasDerivAt_matrix_const_err r Vᴴ)
      rw [Matrix.mul_zero, add_zero] at h
      exact h.deriv
  have hd_GΔ : ∀ r, ContDiffAt ℝ 2 G r → ContDiffAt ℝ 2 Δ r →
      deriv (fun t ↦ G t * Δ t) r = deriv G r * Δ r + G r * deriv Δ r :=
    fun r hrG hrΔ ↦ (hasDerivAt_matrix_mul (hrG.differentiableAt (by norm_num)).hasDerivAt
      (hrΔ.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hGV_ev : deriv (fun t ↦ G t * Vᴴ) =ᶠ[𝓝 R] fun r ↦ deriv G r * Vᴴ :=
    (hG.eventually (by norm_num)).mono fun r hr ↦ hd_GV r hr
  have hsum_ev : deriv (fun t ↦ G t * Vᴴ + G t * Δ t) =ᶠ[𝓝 R]
      fun r ↦ deriv G r * Vᴴ + (deriv G r * Δ r + G r * deriv Δ r) := by
    refine ((hG.eventually (by norm_num)).and (hΔ.eventually (by norm_num))).mono
      fun r ⟨hrG, hrΔ⟩ ↦ ?_
    have h1 := hasDerivAt_matrix_mul (hrG.differentiableAt (by norm_num)).hasDerivAt
      (hasDerivAt_matrix_const_err r Vᴴ)
    rw [Matrix.mul_zero, add_zero] at h1
    have h2 := hasDerivAt_matrix_mul (hrG.differentiableAt (by norm_num)).hasDerivAt
      (hrΔ.differentiableAt (by norm_num)).hasDerivAt
    exact (h1.add h2).deriv
  have hG' : DifferentiableAt ℝ (deriv G) R :=
    (hG.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hΔ' : DifferentiableAt ℝ (deriv Δ) R :=
    (hΔ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hG_diff : DifferentiableAt ℝ G R := hG.differentiableAt (by norm_num)
  have hΔ_diff : DifferentiableAt ℝ Δ R := hΔ.differentiableAt (by norm_num)
  have hd2_GV : deriv (deriv (fun t ↦ G t * Vᴴ)) R = deriv (deriv G) R * Vᴴ := by
    have hd_eq : deriv (deriv (fun t ↦ G t * Vᴴ)) R = deriv (fun r ↦ deriv G r * Vᴴ) R :=
      hGV_ev.deriv_eq
    rw [hd_eq]
    have h := hasDerivAt_matrix_mul hG'.hasDerivAt (hasDerivAt_matrix_const_err R Vᴴ)
    rw [Matrix.mul_zero, add_zero] at h
    exact h.deriv
  have hd2_sum : deriv (deriv (fun t ↦ G t * Vᴴ + G t * Δ t)) R =
      deriv (deriv G) R * Vᴴ +
        ((deriv (deriv G) R * Δ R + deriv G R * deriv Δ R) +
          (deriv G R * deriv Δ R + G R * deriv (deriv Δ) R)) := by
    have hd_eq : deriv (deriv (fun t ↦ G t * Vᴴ + G t * Δ t)) R =
        deriv (fun r ↦ deriv G r * Vᴴ + (deriv G r * Δ r + G r * deriv Δ r)) R :=
      hsum_ev.deriv_eq
    rw [hd_eq]
    have h1 := hasDerivAt_matrix_mul hG'.hasDerivAt (hasDerivAt_matrix_const_err R Vᴴ)
    rw [Matrix.mul_zero, add_zero] at h1
    have h2 := hasDerivAt_matrix_mul hG'.hasDerivAt hΔ_diff.hasDerivAt
    have h3 := hasDerivAt_matrix_mul hG_diff.hasDerivAt hΔ'.hasDerivAt
    exact (h1.add (h2.add h3)).deriv
  rw [coulombMatrixResidual_def, coulombMatrixResidual_def, hd2_sum, hd2_GV]
  set M : Matrix ι ι ℂ := (R : ℂ)⁻¹ • C + (((R : ℂ) ^ 2)⁻¹) • L
  have hV_cancel : ∀ X : Matrix ι ι ℂ, X * Vᴴ * (V * Δ R) = X * Δ R := fun X ↦ by
    calc X * Vᴴ * (V * Δ R) = X * (Vᴴ * V) * Δ R := by simp only [Matrix.mul_assoc]
      _ = X * Δ R := by rw [hVV', Matrix.mul_one]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_add,
    smul_add, two_smul]
  have hM_cancel : M * (G R * Vᴴ) * (V * Δ R) = M * (G R * Δ R) := by
    rw [Matrix.mul_assoc M (G R * Vᴴ) (V * Δ R), hV_cancel (G R)]
  rw [hV_cancel (deriv (deriv G) R), hV_cancel (G R), hM_cancel]
  abel

/-- Sharpness and counterexample for Eqs. (`F-hat`, `F-as`) (`3B-Coulomb-en.tex:387,578`):
whenever $[\mathbb{C}, \mathbb{L}] \ne 0$ with simple eigenvalues of $\mathbb{C}$ and nonvanishing
leading amplitudes $z^{(0)-}_K \ne 0$, the literal two-sided $\mathbb{W}^\dagger(R)$-conjugated
wave matrix `coulombScatteringTwoSided` with $\hat{\mathbb{S}}_c = 0$ leaves a $\Theta(R^{-2})$
right-derivative residual in `coulombMatrixResidual`: it is neither $o(R^{-2})$ nor
$O(R^{-3})$. -/
theorem coulombScatteringTwoSided_matrixResidual_not_isBigO_neg_three
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C L V d W D) (hL : L.PosSemidef)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ))
    (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j)
    (hCL : C * L ≠ L * C)
    {z0Minus : ι → ℂ} (hz0 : ∀ K, z0Minus K ≠ 0) (z0Plus : ι → ℂ) {P : ℝ} (hP : 0 < P) :
    ¬ (coulombMatrixResidual C L P
        (coulombScatteringTwoSided deg W (adiabaticConnection V L d) d
          (firstOrderEigenvalue V L) z0Minus z0Plus 0 P)
        =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) ∧
    ¬ (coulombMatrixResidual C L P
        (coulombScatteringTwoSided deg W (adiabaticConnection V L d) d
          (firstOrderEigenvalue V L) z0Minus z0Plus 0 P)
        =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ))) := by
  suffices hnot_o : ¬ (coulombMatrixResidual C L P
      (coulombScatteringTwoSided deg W (adiabaticConnection V L d) d
        (firstOrderEigenvalue V L) z0Minus z0Plus 0 P)
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) by
    exact ⟨hnot_o, fun hO3 ↦ hnot_o (hO3.trans_isLittleO rpow_neg_three_isLittleO_neg_two)⟩
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  set U_minus := coupledCoulombWaveMinus deg A d d1 P z0Minus
  set U_diag := diagCoulombWaveMinus deg d d1 P
  set G : ℝ → Matrix ι ι ℂ := fun R ↦ W R * U_minus R
  set Δ : ℝ → Matrix ι ι ℂ := fun R ↦ (W R)ᴴ - Vᴴ
  have hd1 : ∀ K, 0 ≤ d1 K := fun K ↦ firstOrderEigenvalue_nonneg V hL K
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := hadiab.limit_mem_unitaryGroup
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  obtain ⟨K₀, N₀, hA_ne⟩ := exists_adiabaticConnection_ne_zero hV hdiag hsim hCL
  have hF_rep_eq : coulombScatteringAsymp deg V W A d d1 z0Minus z0Plus 0 P =
      fun r ↦ G r * Vᴴ := by
    ext r i j
    simp [coulombScatteringAsymp_def, G, U_minus]
  have hF_two_eq : coulombScatteringTwoSided deg W A d d1 z0Minus z0Plus 0 P =
      fun r ↦ G r * Vᴴ + G r * Δ r := by
    ext r i j
    have hm : coulombScatteringTwoSided deg W A d d1 z0Minus z0Plus 0 P r =
        G r * Vᴴ + G r * Δ r := by
      rw [coulombScatteringTwoSided_def]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      dsimp only [G, Δ, U_minus]
      rw [← Matrix.mul_add, add_sub_cancel]
    exact congrFun (congrFun hm i) j
  have hΔ_deriv_ev : deriv Δ =ᶠ[atTop] deriv (fun r ↦ (W r)ᴴ) := by
    refine hadiab.eventually_contDiff_matrix.mono fun R hW ↦ ?_
    have hconj := hasDerivAt_conjTranspose (hW.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt Δ ((deriv W R)ᴴ) R :=
      hasDerivAt_matrix_iff.mpr fun i j ↦ (hasDerivAt_matrix_iff.mp hconj i j).sub_const (Vᴴ i j)
    exact h2.deriv.trans hconj.deriv.symm
  have hΔ_deriv2_ev : deriv (deriv Δ) =ᶠ[atTop] deriv (deriv (fun r ↦ (W r)ᴴ)) := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hadiab.eventually_contDiff_matrix
    refine eventually_atTop.mpr ⟨R₀ + 1, fun R hR ↦ ?_⟩
    have h_ball : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 W r :=
      eventually_nhds_iff.mpr ⟨Ioi R₀, fun r hr ↦ hR₀ r hr.le, isOpen_Ioi,
        Set.mem_Ioi.mpr (by linarith)⟩
    have hloc : deriv Δ =ᶠ[𝓝 R] deriv (fun r ↦ (W r)ᴴ) := by
      refine h_ball.mono fun r hr ↦ ?_
      have hconj := hasDerivAt_conjTranspose (hr.differentiableAt (by norm_num)).hasDerivAt
      have h2 : HasDerivAt Δ ((deriv W r)ᴴ) r :=
        hasDerivAt_matrix_iff.mpr fun i j ↦ (hasDerivAt_matrix_iff.mp hconj i j).sub_const (Vᴴ i j)
      exact h2.deriv.trans hconj.deriv.symm
    exact hloc.deriv_eq
  have hR_rep_O3 : coulombMatrixResidual C L P (fun r ↦ G r * Vᴴ) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    rw [← hF_rep_eq]
    exact coulombScatteringAsymp_matrixResidual_isBigO deg hadiab hL z0Minus z0Plus 0 hP
  have hΔ_O1 : Δ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hWh : (fun R : ℝ ↦ (W R)ᴴ - Vᴴ) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      obtain ⟨c, hc⟩ := isBigO_iff.mp hadiab.sub_limit_isBigO
      refine isBigO_iff.mpr ⟨c, hc.mono fun R hR ↦ ?_⟩
      rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
      exact hR
    refine hWh.trans (isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_⟩)
    rw [one_mul, norm_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hR
  have hG_O1 : G =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one] using hadiab.isBigO_one.mul
      (coupledCoulombWaveMinus_isBigO_one deg A d d1 z0Minus hd1 hP)
  have hG'_lead : (fun R : ℝ ↦ deriv G R -
      (-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    have hG'_ev : deriv G =ᶠ[atTop] fun R ↦ deriv W R * U_minus R + W R * deriv U_minus R := by
      refine (hadiab.eventually_contDiff_matrix.and (eventually_gt_atTop (0 : ℝ))).mono
        fun R ⟨hW, hR⟩ ↦ ?_
      have hU := coupledCoulombWaveMinus_contDiffAt deg A d d1 z0Minus hd1 hP hR
      exact (hasDerivAt_matrix_mul (hW.differentiableAt (by norm_num)).hasDerivAt
        (hU.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hUm'_ev : deriv U_minus =ᶠ[atTop]
        fun R ↦ (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0Minus) * U_diag R +
          (Matrix.diagonal z0Minus + (R : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0Minus) *
            deriv U_diag R := by
      refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
      dsimp only [U_minus, U_diag]
      have hZ : HasDerivAt (coupledAmplitudeMinus A d P z0Minus)
          (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0Minus) R := by
        have hfn : coupledAmplitudeMinus A d P z0Minus = fun r : ℝ ↦
            Matrix.diagonal z0Minus + (r : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0Minus :=
          funext fun r ↦ coupledAmplitudeMinus_def A d P z0Minus r
        rw [hfn, hasDerivAt_matrix_iff]
        intro i j
        have h1 := (hasDerivAt_inv hR.ne').smul_const
          (firstOrderAmplitudeMinus A d P z0Minus i j)
        convert (hasDerivAt_const R (Matrix.diagonal z0Minus i j)).add h1 using 1
        · ext r; simp [Complex.real_smul]
        · simp [Complex.real_smul]
      have hU := ((diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR).differentiableAt
        (by norm_num)).hasDerivAt
      have hfn_w : coupledCoulombWaveMinus deg A d d1 P z0Minus =
          fun r ↦ coupledAmplitudeMinus A d P z0Minus r * diagCoulombWaveMinus deg d d1 P r :=
        funext fun r ↦ coupledCoulombWaveMinus_def deg A d d1 P z0Minus r
      rw [hfn_w]
      exact (hasDerivAt_matrix_mul hZ hU).deriv.trans (by rw [coupledAmplitudeMinus_def]; rfl)
    have h_inv_smul : ∀ M : Matrix ι ι ℂ,
        (fun R : ℝ ↦ (R : ℂ)⁻¹ • M) =O[atTop] (fun R : ℝ ↦ R⁻¹) := fun M ↦ by
      refine isBigO_iff.mpr ⟨‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_comm]
    have h_inv2_to_inv : (fun R : ℝ ↦ R ^ (-2 : ℝ)) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_⟩
      have hpos : 0 < R := by linarith
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    have hp1 : (fun R : ℝ ↦ deriv W R * U_minus R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      have hW1 := hadiab.deriv_isBigO.trans h_inv2_to_inv
      simpa only [mul_one] using hW1.mul
        (coupledCoulombWaveMinus_isBigO_one deg A d d1 z0Minus hd1 hP)
    have hp2 : (fun R : ℝ ↦ (W R - V) * deriv U_minus R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      simpa only [mul_one] using hadiab.sub_limit_isBigO.mul
        (deriv_coupledCoulombWaveMinus_isBigO_one deg A d d1 z0Minus hd1 hP)
    have hp3 : (fun R : ℝ ↦ V * (deriv U_minus R -
        (-Complex.I * (P : ℂ)) • (Matrix.diagonal z0Minus * U_diag R)))
        =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      have hUm_sub : (fun R : ℝ ↦ deriv U_minus R -
          (-Complex.I * (P : ℂ)) • (Matrix.diagonal z0Minus * U_diag R))
          =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
        have hq1 : (fun R : ℝ ↦
            (-(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0Minus) * U_diag R)
            =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
          have hs : (fun R : ℝ ↦ -(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0Minus)
              =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
            have hs2 : (fun R : ℝ ↦ -(((R : ℂ) ^ 2)⁻¹) • firstOrderAmplitudeMinus A d P z0Minus)
                =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
              refine isBigO_iff.mpr ⟨‖firstOrderAmplitudeMinus A d P z0Minus‖,
                (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
              rw [neg_smul, norm_neg, norm_smul, norm_inv, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),
                Real.rpow_neg hR.le, Real.rpow_two, mul_comm]
            exact hs2.trans h_inv2_to_inv
          simpa only [mul_one] using hs.mul (diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
        have hq2 : (fun R : ℝ ↦
            ((R : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0Minus) * deriv U_diag R)
            =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
          simpa only [mul_one] using
            (h_inv_smul (firstOrderAmplitudeMinus A d P z0Minus)).mul
              (deriv_diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
        have hq3 : (fun R : ℝ ↦ Matrix.diagonal z0Minus *
            (deriv U_diag R - (-Complex.I * (P : ℂ)) • U_diag R))
            =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
          simpa only [one_mul] using
            (isBigO_const_const (Matrix.diagonal z0Minus) one_ne_zero atTop).mul
              (deriv_diagCoulombWaveMinus_sub_smul_isBigO deg d d1 hd1 hP)
        refine ((hq1.add hq2).add hq3).congr' ?_ EventuallyEq.rfl
        refine hUm'_ev.mono fun R hR ↦ ?_
        dsimp only at hR ⊢
        rw [hR]
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul]
        abel
      simpa only [one_mul] using (isBigO_const_const V one_ne_zero atTop).mul hUm_sub
    refine ((hp1.add hp2).add hp3).congr' ?_ EventuallyEq.rfl
    refine hG'_ev.mono fun R hR ↦ ?_
    dsimp only at hR ⊢
    rw [hR]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
    abel
  have hG'_O1 : deriv G =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1 : (fun R : ℝ ↦ deriv G R -
        (-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R))
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hG'_lead.trans (isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by
        rw [one_mul, norm_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ hR⟩)
    have h2 : (fun R : ℝ ↦ (-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R))
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hVZ : (fun _ : ℝ ↦ V * Matrix.diagonal z0Minus) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_const_const _ one_ne_zero atTop
      have hVZU : (fun R : ℝ ↦ V * Matrix.diagonal z0Minus * U_diag R) =O[atTop]
          (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa only [one_mul] using hVZ.mul (diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
      exact hVZU.const_smul_left (-Complex.I * (P : ℂ))
    exact (h1.add h2).congr_left fun R ↦ sub_add_cancel _ _
  set L_lead : ℝ → Matrix ι ι ℂ := fun R ↦
    ((2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2) •
      (V * Matrix.diagonal z0Minus * U_diag R * A * Vᴴ)
  have hdiff_O3 : (fun R : ℝ ↦
      coulombMatrixResidual C L P
        (coulombScatteringTwoSided deg W A d d1 z0Minus z0Plus 0 P) R - L_lead R)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    have hΔ'_sub : (fun R : ℝ ↦ deriv Δ R - (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ)))
        =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) :=
      (hadiab.deriv_conjTranspose_sub_isBigO hL.isHermitian).congr'
        (hΔ_deriv_ev.symm.sub EventuallyEq.rfl) EventuallyEq.rfl
    have hΔ''_O3 : deriv (deriv Δ) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) :=
      hadiab.deriv2_conjTranspose_isBigO.congr' hΔ_deriv2_ev.symm EventuallyEq.rfl
    have ht1 : (fun R : ℝ ↦ coulombMatrixResidual C L P (fun r ↦ G r * Vᴴ) R * (V * Δ R))
        =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      have hVΔ : (fun R ↦ V * Δ R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa only [one_mul] using (isBigO_const_const V one_ne_zero atTop).mul hΔ_O1
      simpa only [mul_one] using hR_rep_O3.mul hVΔ
    have ht2 : (fun R : ℝ ↦ G R * deriv (deriv Δ) R) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      simpa only [one_mul] using hG_O1.mul hΔ''_O3
    have ht3 : (fun R : ℝ ↦ -(2 : ℂ) • (deriv G R * (deriv Δ R - (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ)))))
        =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      have hm : (fun R ↦ deriv G R * (deriv Δ R - (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ))))
          =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
        simpa only [one_mul] using hG'_O1.mul hΔ'_sub
      exact hm.const_smul_left (-(2 : ℂ))
    have ht4 : (fun R : ℝ ↦ -(2 : ℂ) •
        ((deriv G R - (-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R)) *
          (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ))))
        =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      have hAV : (fun R : ℝ ↦ (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ))) =O[atTop]
          (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
        refine isBigO_iff.mpr ⟨‖A * Vᴴ‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
        rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
          Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le, Real.rpow_two,
          mul_comm]
      have hm : (fun R ↦
          (deriv G R - (-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R)) *
            (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ))) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
        refine (hG'_lead.mul hAV).congr' EventuallyEq.rfl ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        change R⁻¹ * R ^ (-2 : ℝ) = R ^ (-3 : ℝ)
        rw [← Real.rpow_neg_one, ← Real.rpow_add hR]
        norm_num
      exact hm.const_smul_left (-(2 : ℂ))
    refine ((((hR_rep_O3.add ht1).sub ht2).add ht3).add ht4).congr' ?_ EventuallyEq.rfl
    refine (hadiab.eventually_contDiff_matrix.and (eventually_gt_atTop (0 : ℝ))).mono
      fun R ⟨hW, hR⟩ ↦ ?_
    dsimp only
    have hG_cd : ContDiffAt ℝ 2 G R :=
      contDiffAt_matrix_mul_err hW (coupledCoulombWaveMinus_contDiffAt deg A d d1 z0Minus hd1 hP hR)
    have hΔ_cd : ContDiffAt ℝ 2 Δ R := contDiffAt_conjTranspose_sub_const V hW
    rw [hF_two_eq, coulombMatrixResidual_right_mul_decomp C L V P G Δ hVV' hG_cd hΔ_cd]
    dsimp only [L_lead]
    have hlead_alg : -(2 : ℂ) •
        (((-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R)) *
          (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ))) =
        ((2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2) •
          (V * Matrix.diagonal z0Minus * U_diag R * A * Vᴴ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1
      ring
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, neg_smul]
    rw [show -((2 : ℂ) • (((-Complex.I * (P : ℂ)) • (V * Matrix.diagonal z0Minus * U_diag R)) *
          (((R : ℂ) ^ 2)⁻¹ • (A * Vᴴ)))) =
        ((2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2) •
          (V * Matrix.diagonal z0Minus * U_diag R * A * Vᴴ) by
        simpa only [neg_smul] using hlead_alg]
    abel
  have hlead_not_o : ¬ (L_lead =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) := by
    set g : ℝ → ℂ := fun R ↦ (Vᴴ * L_lead R * V) K₀ N₀
    have hg_eq : ∀ R : ℝ, g R = ((2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2) *
        (z0Minus K₀ * U_diag R K₀ K₀ * A K₀ N₀) := fun R ↦ by
      dsimp only [g, L_lead]
      have hmat : Vᴴ * (((2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2) •
          (V * Matrix.diagonal z0Minus * U_diag R * A * Vᴴ)) * V =
          ((2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2) •
            (Matrix.diagonal z0Minus * U_diag R * A) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc Vᴴ * (V * Matrix.diagonal z0Minus * U_diag R * A * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal z0Minus * U_diag R * A * (Vᴴ * V) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal z0Minus * U_diag R * A := by
                rw [hVV', Matrix.one_mul, Matrix.mul_one]
      have hU_diag_eq : U_diag R = Matrix.diagonal fun i ↦ U_diag R i i := by
        ext i j; by_cases hij : i = j <;> simp [U_diag, diagCoulombWaveMinus_def, hij]
      rw [hmat, hU_diag_eq, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply_eq, smul_eq_mul, mul_assoc]
    set β : ℝ := 2 * P * ‖z0Minus K₀‖ * (‖partialWavePrefactor (deg K₀)‖ / 2) * ‖A K₀ N₀‖
    have hβ_pos : 0 < β := by
      have hz_pos : 0 < ‖z0Minus K₀‖ := norm_pos_iff.mpr (hz0 K₀)
      have hA_pos : 0 < ‖A K₀ N₀‖ := norm_pos_iff.mpr hA_ne
      have hc_pos : 0 < ‖partialWavePrefactor (deg K₀)‖ / 2 :=
        half_pos (partialWavePrefactor_norm_pos (deg K₀))
      dsimp only [β]
      positivity
    have hlow : ∀ᶠ R : ℝ in atTop, β * R ^ (-2 : ℝ) ≤ ‖g R‖ := by
      filter_upwards [diagCoulombWaveMinus_eventually_norm_ge deg d d1 K₀ (hd1 K₀) hP,
        eventually_gt_atTop (0 : ℝ)] with R hU_ge hR
      have hpref_norm : ‖(2 * Complex.I * (P : ℂ)) / (R : ℂ) ^ 2‖ = (2 * P) * R ^ (-2 : ℝ) := by
        have hp_n : ‖(P : ℂ)‖ = P := by rw [Complex.norm_real, Real.norm_of_nonneg hP.le]
        have hr_n : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [norm_div, norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_I, mul_one, hp_n, hr_n, Real.rpow_neg hR.le, Real.rpow_two, div_eq_mul_inv]
      rw [hg_eq R, norm_mul, hpref_norm, norm_mul, norm_mul]
      have hprod_ge : ‖z0Minus K₀‖ * (‖partialWavePrefactor (deg K₀)‖ / 2) * ‖A K₀ N₀‖ ≤
          ‖z0Minus K₀‖ * ‖U_diag R K₀ K₀‖ * ‖A K₀ N₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hU_ge (norm_nonneg _)) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ (2 * P) * R ^ (-2 : ℝ)))
        |>.trans_eq' (by dsimp only [β]; ring)
    obtain ⟨_, hg_not_o⟩ := ne_zero_and_not_isLittleO_neg_two_of_lower_bound hβ_pos hlow
    intro hlo
    apply hg_not_o
    have h1 : (fun R ↦ Vᴴ * L_lead R) =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
      simpa only [one_mul] using (isBigO_const_const Vᴴ one_ne_zero atTop).mul_isLittleO hlo
    have h2 : (fun R ↦ Vᴴ * L_lead R * V) =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
      simpa only [mul_one] using h1.mul_isBigO (isBigO_const_const V one_ne_zero atTop)
    exact (matrix_isLittleO_iff_entry.mp h2) K₀ N₀
  intro htwo_o
  apply hlead_not_o
  have hdiff_o : (fun R : ℝ ↦
      coulombMatrixResidual C L P
        (coulombScatteringTwoSided deg W A d d1 z0Minus z0Plus 0 P) R - L_lead R)
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) :=
    hdiff_O3.trans_isLittleO rpow_neg_three_isLittleO_neg_two
  exact (htwo_o.sub hdiff_o).congr_left fun R ↦ sub_sub_cancel _ _

/-- Concrete three-body Coulomb instance of Discrepancy 2 (`Eqs. F-hat`, `F-as`,
`3B-Coulomb-en.tex:387,578`): on the non-commuting two-channel three-body Coulomb system,
`coulombScatteringTwoSided` fails to achieve an $O(R^{-3})$ (or even $o(R^{-2})$) residual in
`coulombMatrixResidual`, whereas `coulombScatteringAsymp` achieves $O(R^{-3})$. -/
theorem threeBody_coulombScatteringTwoSided_not_isBigO_neg_three :
    ∃ (K₀ K₁ : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ)
      (W : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ → Fin 2 → ℝ),
      let modes : Fin 2 → ℕ := ![K₀, K₁]
      let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
      let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
        ![1, 0, 0] modes
      let L := centrifugalMatrix deg
      let d1 := firstOrderEigenvalue V L
      let A := adiabaticConnection V L d
      IsAdiabaticDiagonalization C L V d W D ∧
      ∀ {P : ℝ}, 0 < P →
        ¬ (coulombMatrixResidual C L P
            (coulombScatteringTwoSided deg W A d d1
              (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) 0 P)
            =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) ∧
        ¬ (coulombMatrixResidual C L P
            (coulombScatteringTwoSided deg W A d d1
              (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) 0 P)
            =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ))) ∧
        coulombMatrixResidual C L P
            (coulombScatteringAsymp deg V W A d d1
              (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) 0 P)
          =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  obtain ⟨K₀, K₁, V, d, W, D, _, _, _, _, hCL_ne, hd_ne, _, hdiag, hadiab, hasymp⟩ :=
    exists_threeBody_coulomb_noncommuting_asymptotics
  refine ⟨K₀, K₁, V, d, W, D, hadiab, fun {P} hP ↦ ?_⟩
  let modes : Fin 2 → ℕ := ![K₀, K₁]
  let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
  have hsim : ∀ i j : Fin 2, i ≠ j → d i ≠ d j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd_ne
    · exact hd_ne.symm
    · exact (hij rfl).elim
  have hz0 : ∀ K : Fin 2, phaseMatchedZ0Minus deg (firstOrderEigenvalue V (centrifugalMatrix deg))
      K ≠ 0 := fun K ↦ by
    rw [phaseMatchedZ0Minus_def]
    exact Complex.exp_ne_zero _
  obtain ⟨hno_o, hno_O⟩ := coulombScatteringTwoSided_matrixResidual_not_isBigO_neg_three
    deg hadiab (centrifugalMatrix_posSemidef deg) hdiag hsim hCL_ne hz0
    (phaseMatchedZ0Plus deg (firstOrderEigenvalue V (centrifugalMatrix deg))) hP
  exact ⟨hno_o, hno_O, (hasymp 0 hP).1⟩

end Papers.arxiv_2206_07374
