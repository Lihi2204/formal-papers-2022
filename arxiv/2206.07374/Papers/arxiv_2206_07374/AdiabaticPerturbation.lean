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

public import Papers.arxiv_2206_07374.MatrixCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Stage-2 Adiabatic Perturbation Theory and Derivative Expansions

Formalization under standard Lean axioms of the Stage-2 large-$R$ Rayleigh–Schrödinger
perturbation equations and derivative expansions from `IsAdiabaticDiagonalization` in Section 3 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).

## Main declarations

* `firstOrderEigenvalue_eq_entry`, `firstOrderEigenvalue_nonneg`,
  `adiabaticConnection_diag_eq_zero`, `adiabaticConnection_conjTranspose`,
  `adiabaticPerturbation_eq0`, `adiabaticPerturbation_eq1`.
* `IsAdiabaticDiagonalization.eventually_contDiff_matrix`,
  `IsAdiabaticDiagonalization.isBigO_one`,
  `IsAdiabaticDiagonalization.conjTranspose_isBigO_one`,
  `IsAdiabaticDiagonalization.deriv_sub_isBigO`, `IsAdiabaticDiagonalization.deriv_isBigO`,
  `IsAdiabaticDiagonalization.deriv_conjTranspose_sub_isBigO`,
  `IsAdiabaticDiagonalization.deriv_conjTranspose_isBigO`,
  `IsAdiabaticDiagonalization.deriv2_isBigO`,
  `IsAdiabaticDiagonalization.deriv2_conjTranspose_isBigO`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 400–468):
  - First-order perturbation equations and nonnegativity (`Eqs. CW-0`, `CW-1`, `D1`, `d>0`, `W1`,
    zero diagonal of $\mathbb{A}$): `firstOrderEigenvalue_eq_entry`,
    `firstOrderEigenvalue_nonneg`, `adiabaticConnection_diag_eq_zero`,
    `adiabaticConnection_conjTranspose`, `adiabaticPerturbation_eq0`,
    `adiabaticPerturbation_eq1`.
  - Derivative asymptotic bounds along `IsAdiabaticDiagonalization` (lines 448–455):
    `IsAdiabaticDiagonalization.deriv_sub_isBigO`,
    `IsAdiabaticDiagonalization.deriv_conjTranspose_sub_isBigO`,
    `IsAdiabaticDiagonalization.deriv2_isBigO`,
    `IsAdiabaticDiagonalization.deriv2_conjTranspose_isBigO`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

/-! ### 1. First-order Rayleigh–Schrödinger perturbation theory -/

/-- When $\mathbb{L}$ is Hermitian, the real first-order eigenvalue correction $d^{(1)}_K$ equals
the diagonal matrix element $[\mathbb{V}^\dagger \mathbb{L} \mathbb{V}]_{K, K}$ (`Eq. D1`). -/
theorem firstOrderEigenvalue_eq_entry {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ)
    {L : Matrix ι ι ℂ} (hL : L.IsHermitian) (K : ι) :
    (firstOrderEigenvalue V L K : ℂ) = (Vᴴ * L * V) K K := by
  have hH : (Vᴴ * L * V).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hL
  have hstar : star ((Vᴴ * L * V) K K) = (Vᴴ * L * V) K K := hH.apply K K
  have him : ((Vᴴ * L * V) K K).im = 0 := by
    have h1 := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  rw [firstOrderEigenvalue_def]
  exact Complex.ext rfl him.symm

/-- Nonnegativity of the first-order diagonal correction $d^{(1)}_K \ge 0$ (`Eq. d>0`) for any
positive semidefinite perturbation matrix $\mathbb{L}$. -/
theorem firstOrderEigenvalue_nonneg {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ)
    {L : Matrix ι ι ℂ} (hL : L.PosSemidef) (K : ι) :
    0 ≤ firstOrderEigenvalue V L K := by
  have hpsd : (Vᴴ * L * V).PosSemidef := hL.conjTranspose_mul_mul_same V
  have h0 : (0 : ℂ) ≤ (Vᴴ * L * V) K K := hpsd.diag_nonneg
  rw [← firstOrderEigenvalue_eq_entry V hL.isHermitian K] at h0
  exact_mod_cast h0

/-- The adiabatic connection matrix $\mathbb{A} = \mathbb{V}^\dagger \mathbb{W}^{(1)}$ has zero
diagonal (`3B-Coulomb-en.tex:467`). -/
theorem adiabaticConnection_diag_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) :
    Matrix.diag (adiabaticConnection V L d) = 0 := by
  ext K
  simp [adiabaticConnection_apply_same]

/-- When $\mathbb{L}$ is Hermitian, the adiabatic connection matrix $\mathbb{A}$ is
skew-Hermitian: $\mathbb{A}^\dagger = -\mathbb{A}$. -/
theorem adiabaticConnection_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) {L : Matrix ι ι ℂ} (hL : L.IsHermitian) (d : ι → ℝ) :
    (adiabaticConnection V L d)ᴴ = -adiabaticConnection V L d := by
  have hH : (Vᴴ * L * V).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hL
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  by_cases hij : i = j
  · subst hij
    simp [adiabaticConnection_apply_same]
  · have hji : j ≠ i := Ne.symm hij
    rw [adiabaticConnection_apply_ne V L d hji, adiabaticConnection_apply_ne V L d hij]
    rw [Complex.star_def, map_div₀, map_neg, ← Complex.star_def, hH.apply i j, Complex.star_def]
    have hconj : starRingEnd ℂ ((d j - d i : ℝ) : ℂ) = -((d i - d j : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj]
    ring

/-- Zeroth-order perturbation equation $\mathbb{C}\mathbb{V} = \mathbb{V}\mathbb{D}^{(0)}$
(`Eq. CW-0`). -/
theorem adiabaticPerturbation_eq0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C V : Matrix ι ι ℂ} {d : ι → ℝ} (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun i ↦ (d i : ℂ)) :
    C * V = V * Matrix.diagonal fun i ↦ (d i : ℂ) := by
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  calc
    C * V = (V * Vᴴ) * C * V := by rw [hVV, Matrix.one_mul]
    _ = V * (Vᴴ * C * V) := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal fun i ↦ (d i : ℂ) := by rw [hdiag]

/-- First-order Rayleigh–Schrödinger perturbation equation
$\mathbb{C}\mathbb{W}^{(1)} - \mathbb{W}^{(1)}\mathbb{D}^{(0)} =
\mathbb{V}\mathbb{D}^{(1)} - \mathbb{L}\mathbb{V}$ (`Eq. CW-1`) when $\mathbb{C}$ has simple
eigenvalues. -/
theorem adiabaticPerturbation_eq1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun i ↦ (d i : ℂ))
    (hL : L.IsHermitian) (hsim : ∀ N K' : ι, d N = d K' → N = K') :
    C * firstOrderUnitary V L d - firstOrderUnitary V L d * Matrix.diagonal (fun K ↦ (d K : ℂ)) =
      V * firstOrderDiagMatrix V L - L * V := by
  let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
  let A : Matrix ι ι ℂ := adiabaticConnection V L d
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hcomm : D₀ * A - A * D₀ = firstOrderDiagMatrix V L - Vᴴ * L * V := by
    ext N K'
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      firstOrderDiagMatrix_def]
    by_cases hNK : N = K'
    · subst hNK
      simp [A, adiabaticConnection_apply_same, firstOrderEigenvalue_eq_entry V hL N]
    · have hne : ((d N - d K' : ℝ) : ℂ) ≠ 0 := by
        intro hz
        apply hNK
        apply hsim N K'
        have hz' : d N - d K' = 0 := by exact_mod_cast hz
        exact sub_eq_zero.mp hz'
      rw [Matrix.diagonal_apply_ne _ hNK, zero_sub]
      dsimp only [A]
      rw [adiabaticConnection_apply_ne V L d hNK]
      have hsub : ((d N : ℂ) - (d K' : ℂ)) = ((d N - d K' : ℝ) : ℂ) := by push_cast; rfl
      calc
        (d N : ℂ) * (-((Vᴴ * L * V) N K') / ((d N - d K' : ℝ) : ℂ)) -
            (-((Vᴴ * L * V) N K') / ((d N - d K' : ℝ) : ℂ)) * (d K' : ℂ)
            = ((d N - d K' : ℝ) : ℂ) *
                (-((Vᴴ * L * V) N K') / ((d N - d K' : ℝ) : ℂ)) := by rw [← hsub]; ring
        _ = -((Vᴴ * L * V) N K') := mul_div_cancel₀ _ hne
  calc
    C * firstOrderUnitary V L d - firstOrderUnitary V L d * D₀
        = (C * V) * A - V * (A * D₀) := by
            rw [firstOrderUnitary_def]; simp only [A, Matrix.mul_assoc]
    _ = V * (D₀ * A - A * D₀) := by
        rw [adiabaticPerturbation_eq0 hV hdiag, Matrix.mul_sub]
        simp only [D₀, Matrix.mul_assoc]
    _ = V * (firstOrderDiagMatrix V L - Vᴴ * L * V) := by rw [hcomm]
    _ = V * firstOrderDiagMatrix V L - (V * Vᴴ) * L * V := by
        rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = V * firstOrderDiagMatrix V L - L * V := by rw [hVV, Matrix.one_mul]

/-! ### 2. Derivative bounds from `IsAdiabaticDiagonalization` and transformed ODE -/

section AdiabaticAPI

private lemma inv_eventually_pos_atTop : ∀ᶠ R : ℝ in atTop, 0 < R :=
  eventually_gt_atTop 0

namespace IsAdiabaticDiagonalization

/-- Eventual $C^2$ smoothness of the matrix-valued function $R \mapsto \mathbb{W}(R)$ for large
$R$. -/
theorem eventually_contDiff_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    ∀ᶠ R in atTop, ContDiffAt ℝ 2 W R := by
  let lm : (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine h.eventually_contDiff.mono fun R hR ↦ ?_
  exact lm.toContinuousLinearMap.contDiff.contDiffAt.comp R
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hR i j)

/-- Boundedness $\mathbb{W}(R) = O(1)$ as $R \to \infty$ from eventual unitarity. -/
theorem isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    W =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 : (fun R : ℝ ↦ V + (R : ℂ)⁻¹ • firstOrderUnitary V L d) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hV_O : (fun _ : ℝ ↦ V) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    have hinv_O : (fun R : ℝ ↦ (R : ℂ)⁻¹ • firstOrderUnitary V L d) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine isBigO_iff.mpr ⟨‖firstOrderUnitary V L d‖,
        (eventually_ge_atTop 1).mono fun R hR ↦ ?_⟩
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_one, mul_one, mul_comm]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
    exact hV_O.add hinv_O
  have h2 : (fun R : ℝ ↦ W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d)) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine h.unitary_expansion.trans
      (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ ?_⟩)
    rw [one_mul, norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.rpow_neg (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  exact (h2.add h1).congr_left fun R ↦ sub_add_cancel (W R) _

/-- Boundedness $\mathbb{W}^\dagger(R) = O(1)$ as $R \to \infty$. -/
theorem conjTranspose_isBigO_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    (fun R ↦ (W R)ᴴ) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp h.isBigO_one
  refine isBigO_iff.mpr ⟨c, hc.mono fun R hR ↦ ?_⟩
  rwa [Matrix.frobenius_norm_conjTranspose]

/-- First-derivative expansion $\mathbb{W}'(R) = -R^{-2}\mathbb{W}^{(1)} + O(R^{-3})$. -/
theorem deriv_sub_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    (fun R : ℝ ↦ deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • firstOrderUnitary V L d)))
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  let A : Matrix ι ι ℂ := adiabaticConnection V L d
  have h1 : (fun R : ℝ ↦ W R * ((W R)ᴴ * deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • A)))) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by simpa using h.isBigO_one.mul h.deriv_expansion
  have h2 : (fun R : ℝ ↦ (W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d)) *
      (-(((R : ℂ) ^ 2)⁻¹ • A))) =O[atTop] (fun R : ℝ ↦ R ^ (-4 : ℝ)) := by
    have hR2 : (fun R : ℝ ↦ -(((R : ℂ) ^ 2)⁻¹ • A)) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
      refine isBigO_iff.mpr ⟨‖A‖, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
      rw [norm_neg, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
    refine (h.unitary_expansion.mul hR2).congr' EventuallyEq.rfl ?_
    filter_upwards [inv_eventually_pos_atTop] with R hR
    change R ^ (-2 : ℝ) * R ^ (-2 : ℝ) = R ^ (-4 : ℝ)
    rw [← Real.rpow_add hR]; norm_num
  have h2' : (fun R : ℝ ↦ (W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d)) *
      (-(((R : ℂ) ^ 2)⁻¹ • A))) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    refine h2.trans (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ ?_⟩)
    have hRpos : 0 < R := by linarith
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have h3 : (fun R : ℝ ↦ ((R : ℂ)⁻¹ • firstOrderUnitary V L d) *
      (-(((R : ℂ) ^ 2)⁻¹ • A))) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    refine isBigO_iff.mpr ⟨‖firstOrderUnitary V L d‖ * ‖A‖,
      inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, smul_neg, norm_neg, norm_smul,
      norm_smul, norm_inv, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      R⁻¹ * ((R ^ 2)⁻¹ * ‖firstOrderUnitary V L d * A‖)
          ≤ R⁻¹ * ((R ^ 2)⁻¹ * (‖firstOrderUnitary V L d‖ * ‖A‖)) := by
            gcongr; exact Matrix.frobenius_norm_mul _ _
      _ = (‖firstOrderUnitary V L d‖ * ‖A‖) * (R ^ 3)⁻¹ := by field_simp
  refine ((h1.add h2').add h3).congr' ?_ EventuallyEq.rfl
  refine h.eventually_unitary.mono fun R hU ↦ ?_
  have hUU : W R * (W R)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  change W R * ((W R)ᴴ * deriv W R - -(((R : ℂ) ^ 2)⁻¹ • A)) +
      (W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d)) * -(((R : ℂ) ^ 2)⁻¹ • A) +
      ((R : ℂ)⁻¹ • firstOrderUnitary V L d) * -(((R : ℂ) ^ 2)⁻¹ • A) =
    deriv W R - -(((R : ℂ) ^ 2)⁻¹ • firstOrderUnitary V L d)
  rw [firstOrderUnitary_def, Matrix.mul_sub, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_neg,
    Matrix.mul_smul]
  abel

/-- Asymptotic order $\mathbb{W}'(R) = O(R^{-2})$. -/
theorem deriv_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    deriv W =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have h3 : (fun R : ℝ ↦ deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • firstOrderUnitary V L d)))
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    refine h.deriv_sub_isBigO.trans
      (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ ?_⟩)
    have hRpos : 0 < R := by linarith
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hlead : (fun R : ℝ ↦ -(((R : ℂ) ^ 2)⁻¹ • firstOrderUnitary V L d)) =O[atTop]
      (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨‖firstOrderUnitary V L d‖, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
    rw [norm_neg, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  exact (h3.add hlead).congr_left fun R ↦ sub_add_cancel (deriv W R) _

/-- First-derivative conjugate-transpose expansion
$(\mathbb{W}^\dagger)'(R) = R^{-2} \mathbb{A}\mathbb{V}^\dagger + O(R^{-3})$ when
$\mathbb{L}$ is Hermitian. -/
theorem deriv_conjTranspose_sub_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) (hL : L.IsHermitian) :
    (fun R : ℝ ↦ deriv (fun r ↦ (W r)ᴴ) R -
        (((R : ℂ) ^ 2)⁻¹ • (adiabaticConnection V L d * Vᴴ)))
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  have hconj : (fun R : ℝ ↦ (deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • firstOrderUnitary V L d)))ᴴ)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp h.deriv_sub_isBigO
    refine isBigO_iff.mpr ⟨c, hc.mono fun R hR ↦ ?_⟩
    rwa [Matrix.frobenius_norm_conjTranspose]
  refine hconj.congr' ?_ EventuallyEq.rfl
  refine (h.eventually_contDiff_matrix.and inv_eventually_pos_atTop).mono fun R ⟨hWR, _⟩ ↦ ?_
  have hcd : deriv (fun t ↦ (W t)ᴴ) R = (deriv W R)ᴴ :=
    (hasDerivAt_conjTranspose (hWR.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hconjR : star (((R : ℂ) ^ 2)⁻¹) = ((R : ℂ) ^ 2)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_pow, Complex.conj_ofReal]
  change (deriv W R - -(((R : ℂ) ^ 2)⁻¹ • firstOrderUnitary V L d))ᴴ =
    deriv (fun r ↦ (W r)ᴴ) R - ((R : ℂ) ^ 2)⁻¹ • (adiabaticConnection V L d * Vᴴ)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    firstOrderUnitary_def, Matrix.conjTranspose_mul, adiabaticConnection_conjTranspose V hL d,
    hconjR, Matrix.neg_mul, smul_neg, neg_neg, hcd]

/-- Asymptotic order $(\mathbb{W}^\dagger)'(R) = O(R^{-2})$. -/
theorem deriv_conjTranspose_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    deriv (fun r ↦ (W r)ᴴ) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  have hconj : (fun R : ℝ ↦ (deriv W R)ᴴ) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp h.deriv_isBigO
    refine isBigO_iff.mpr ⟨c, hc.mono fun R hR ↦ ?_⟩
    rwa [Matrix.frobenius_norm_conjTranspose]
  refine hconj.congr' ?_ EventuallyEq.rfl
  refine h.eventually_contDiff_matrix.mono fun R hWR ↦ ?_
  exact (hasDerivAt_conjTranspose (hWR.differentiableAt (by norm_num)).hasDerivAt).deriv.symm

/-- Asymptotic order $\mathbb{W}''(R) = O(R^{-3})$. -/
theorem deriv2_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    deriv (deriv W) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  have h1 : (fun R : ℝ ↦ W R * ((W R)ᴴ * deriv (deriv W) R -
      ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d))) =O[atTop] (fun R : ℝ ↦ R ^ (-4 : ℝ)) :=
    by simpa using h.isBigO_one.mul h.deriv2_expansion
  have h1' : (fun R : ℝ ↦ W R * ((W R)ᴴ * deriv (deriv W) R -
      ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d))) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    refine h1.trans (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ ?_⟩)
    have hRpos : 0 < R := by linarith
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have h2 : (fun R : ℝ ↦ W R * ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d)) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    have hA : (fun R : ℝ ↦ (2 / (R : ℂ) ^ 3) • adiabaticConnection V L d) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      refine isBigO_iff.mpr ⟨2 * ‖adiabaticConnection V L d‖,
          inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
      rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
        show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_mul_inv]; ring_nf; exact le_rfl
    simpa using h.isBigO_one.mul hA
  refine (h1'.add h2).congr' ?_ EventuallyEq.rfl
  refine h.eventually_unitary.mono fun R hU ↦ ?_
  have hUU : W R * (W R)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  change W R * ((W R)ᴴ * deriv (deriv W) R - (2 / (R : ℂ) ^ 3) • adiabaticConnection V L d) +
      W R * ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d) = deriv (deriv W) R
  rw [Matrix.mul_sub, sub_add_cancel, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- Asymptotic order $(\mathbb{W}^\dagger)''(R) = O(R^{-3})$. -/
theorem deriv2_conjTranspose_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    deriv (deriv (fun r ↦ (W r)ᴴ)) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  have hconj : (fun R : ℝ ↦ (deriv (deriv W) R)ᴴ) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp h.deriv2_isBigO
    refine isBigO_iff.mpr ⟨c, hc.mono fun R hR ↦ ?_⟩
    rwa [Matrix.frobenius_norm_conjTranspose]
  refine hconj.congr' ?_ EventuallyEq.rfl
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp h.eventually_contDiff_matrix
  refine eventually_atTop.mpr ⟨R₀ + 1, fun R hR ↦ ?_⟩
  have h_ball : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 W r :=
    eventually_nhds_iff.mpr ⟨Ioi R₀, fun r hr ↦ hR₀ r hr.le, isOpen_Ioi, show R₀ < R by linarith⟩
  have hEq : deriv (fun r ↦ (W r)ᴴ) =ᶠ[𝓝 R] fun r ↦ (deriv W r)ᴴ :=
    h_ball.mono fun r hr ↦
      (hasDerivAt_conjTranspose (hr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd_eq : deriv (deriv (fun r ↦ (W r)ᴴ)) R = deriv (fun r ↦ (deriv W r)ᴴ) R :=
    hEq.deriv_eq
  have hW' : ContDiffAt ℝ 1 (deriv W) R :=
    (hR₀ R (by linarith)).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hd2 : deriv (fun r ↦ (deriv W r)ᴴ) R = (deriv (deriv W) R)ᴴ :=
    (hasDerivAt_conjTranspose (hW'.differentiableAt (by norm_num)).hasDerivAt).deriv
  dsimp only
  rw [hd_eq, hd2]

end IsAdiabaticDiagonalization

end AdiabaticAPI

end Papers.arxiv_2206_07374
