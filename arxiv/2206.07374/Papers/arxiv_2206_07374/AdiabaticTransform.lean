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

public import Papers.arxiv_2206_07374.AdiabaticPerturbation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transformed Adiabatic-Frame ODE and $O(R^{-3})$ Truncation

Formalization under standard Lean axioms of the adiabatic-frame operator transformation identity
`coulombMatrixResidual_adiabatic_transform` (`Eqs. F-hat`, `F-hat-eq`) and its $O(R^{-3})$
truncation theorem `transformedExactResidual_sub_truncated_isBigO` (`Eq. F-hat-eq-02`), from
Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `coulombMatrixResidual_adiabatic_transform_at`,
  `coulombMatrixResidual_adiabatic_transform`,
  `transformedExactResidual_sub_truncated_isBigO`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 387–468, Eqs. `F-hat`, `F-hat-eq`, `F-hat-eq-02`):
  `coulombMatrixResidual_adiabatic_transform`,
  `transformedExactResidual_sub_truncated_isBigO`.

## Formalization Notes

See `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`) regarding Eq. (`F-hat`):
multiplying by the constant unitary $\mathbb{V}^\dagger$ on the right
(`fun r ↦ W r * F_hat r * Vᴴ`) yields the exact adiabatic-frame operator `transformedExactResidual`
without extra right-derivative coupling terms.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

private lemma inv_eventually_pos_atTop : ∀ᶠ R : ℝ in atTop, 0 < R :=
  eventually_gt_atTop 0

/-- Pointwise adiabatic-frame operator identity with constant right factor $\mathbb{V}^\dagger$:
`coulombMatrixResidual C L P (fun r ↦ W r * F_hat r * Vᴴ) R =
W R * transformedExactResidual W D P F_hat R * Vᴴ` (`Eqs. F-hat`, `F-hat-eq`). -/
theorem coulombMatrixResidual_adiabatic_transform_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C L V : Matrix ι ι ℂ) (W : ℝ → Matrix ι ι ℂ) (D : ℝ → ι → ℝ)
    (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ) {R : ℝ}
    (hW_unit : W R ∈ Matrix.unitaryGroup ι ℂ)
    (hW_diag : (W R)ᴴ * (C + (R : ℂ)⁻¹ • L) * W R = Matrix.diagonal fun K ↦ (D R K : ℂ))
    (hW_cd : ContDiffAt ℝ 2 W R) (hF_cd : ContDiffAt ℝ 2 F_hat R) :
    coulombMatrixResidual C L P (fun r ↦ W r * F_hat r * Vᴴ) R =
      W R * transformedExactResidual W D P F_hat R * Vᴴ := by
  have hWW : W R * (W R)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unit
  have hW_diff : DifferentiableAt ℝ W R := hW_cd.differentiableAt (by norm_num)
  have hF_diff : DifferentiableAt ℝ F_hat R := hF_cd.differentiableAt (by norm_num)
  have hW_ev : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 W r := hW_cd.eventually (by norm_num)
  have hF_ev : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 F_hat r := hF_cd.eventually (by norm_num)
  have hasDerivAt_const_mat : ∀ (r : ℝ) (S : Matrix ι ι ℂ), HasDerivAt (fun _ : ℝ ↦ S) 0 r :=
    fun r S ↦ hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const r (S i j)
  have h1_ev : deriv (fun r ↦ W r * F_hat r * Vᴴ) =ᶠ[𝓝 R]
      fun r ↦ (deriv W r * F_hat r + W r * deriv F_hat r) * Vᴴ := by
    refine (hW_ev.and hF_ev).mono fun r ⟨hrW, hrF⟩ ↦ ?_
    have hd1 : HasDerivAt (fun s ↦ W s * F_hat s)
        (deriv W r * F_hat r + W r * deriv F_hat r) r :=
      hasDerivAt_matrix_mul (hrW.differentiableAt (by norm_num)).hasDerivAt
        (hrF.differentiableAt (by norm_num)).hasDerivAt
    exact (hasDerivAt_matrix_mul hd1 (hasDerivAt_const_mat r Vᴴ)).deriv.trans (by simp)
  rw [coulombMatrixResidual_def]
  have hd_eq : deriv (deriv (fun r ↦ W r * F_hat r * Vᴴ)) R =
      deriv (fun r ↦ (deriv W r * F_hat r + W r * deriv F_hat r) * Vᴴ) R :=
    h1_ev.deriv_eq
  have hW'_diff : DifferentiableAt ℝ (deriv W) R :=
    (hW_cd.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hF'_diff : DifferentiableAt ℝ (deriv F_hat) R :=
    (hF_cd.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hd_t1 : HasDerivAt (fun r ↦ deriv W r * F_hat r)
      (deriv (deriv W) R * F_hat R + deriv W R * deriv F_hat R) R :=
    hasDerivAt_matrix_mul hW'_diff.hasDerivAt hF_diff.hasDerivAt
  have hd_t2 : HasDerivAt (fun r ↦ W r * deriv F_hat r)
      (deriv W R * deriv F_hat R + W R * deriv (deriv F_hat) R) R :=
    hasDerivAt_matrix_mul hW_diff.hasDerivAt hF'_diff.hasDerivAt
  have hd_add : HasDerivAt (fun r ↦ deriv W r * F_hat r + W r * deriv F_hat r)
      ((deriv (deriv W) R * F_hat R + deriv W R * deriv F_hat R) +
        (deriv W R * deriv F_hat R + W R * deriv (deriv F_hat) R)) R :=
    hd_t1.add hd_t2
  have hd_full : HasDerivAt (fun r ↦ (deriv W r * F_hat r + W r * deriv F_hat r) * Vᴴ)
      (((deriv (deriv W) R * F_hat R + deriv W R * deriv F_hat R) +
        (deriv W R * deriv F_hat R + W R * deriv (deriv F_hat) R)) * Vᴴ) R := by
    simpa using hasDerivAt_matrix_mul hd_add (hasDerivAt_const_mat R Vᴴ)
  have hd_val : deriv (fun r ↦ (deriv W r * F_hat r + W r * deriv F_hat r) * Vᴴ) R =
      ((deriv (deriv W) R * F_hat R + deriv W R * deriv F_hat R) +
        (deriv W R * deriv F_hat R + W R * deriv (deriv F_hat) R)) * Vᴴ :=
    hd_full.deriv
  rw [hd_eq, hd_val, transformedExactResidual_def]
  have hCL : ((R : ℂ)⁻¹ • C + ((R : ℂ) ^ 2)⁻¹ • L) * W R =
      (R : ℂ)⁻¹ • ((C + (R : ℂ)⁻¹ • L) * W R) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
      smul_add, smul_smul]; congr 2; ring
  have hCdiag : (C + (R : ℂ)⁻¹ • L) * W R = W R * Matrix.diagonal fun K ↦ (D R K : ℂ) := by
    calc
      (C + (R : ℂ)⁻¹ • L) * W R = (W R * (W R)ᴴ) * ((C + (R : ℂ)⁻¹ • L) * W R) := by
          rw [hWW, Matrix.one_mul]
      _ = W R * ((W R)ᴴ * (C + (R : ℂ)⁻¹ • L) * W R) := by simp only [Matrix.mul_assoc]
      _ = W R * Matrix.diagonal fun K ↦ (D R K : ℂ) := by rw [hW_diag]
  calc
    -(((deriv (deriv W) R * F_hat R + deriv W R * deriv F_hat R) +
          (deriv W R * deriv F_hat R + W R * deriv (deriv F_hat) R)) * Vᴴ) -
        ((P : ℂ) ^ 2) • (W R * F_hat R * Vᴴ) +
        ((R : ℂ)⁻¹ • C + ((R : ℂ) ^ 2)⁻¹ • L) * (W R * F_hat R * Vᴴ)
        = -(deriv (deriv W) R * F_hat R * Vᴴ) - (2 : ℂ) • (deriv W R * deriv F_hat R * Vᴴ) -
            (W R * deriv (deriv F_hat) R * Vᴴ) -
            ((P : ℂ) ^ 2) • (W R * F_hat R * Vᴴ) +
            ((R : ℂ)⁻¹ • C + ((R : ℂ) ^ 2)⁻¹ • L) * W R * F_hat R * Vᴴ := by
          rw [← Matrix.mul_assoc _ _ Vᴴ,
            ← Matrix.mul_assoc ((R : ℂ)⁻¹ • C + ((R : ℂ) ^ 2)⁻¹ • L) _ _]
          rw [show deriv (deriv W) R * F_hat R + deriv W R * deriv F_hat R +
              (deriv W R * deriv F_hat R + W R * deriv (deriv F_hat) R) =
            deriv (deriv W) R * F_hat R + (2 : ℂ) • (deriv W R * deriv F_hat R) +
              W R * deriv (deriv F_hat) R by rw [two_smul]; abel]
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]; abel
    _ = -((W R * (W R)ᴴ) * deriv (deriv W) R * F_hat R * Vᴴ) -
            (2 : ℂ) • ((W R * (W R)ᴴ) * deriv W R * deriv F_hat R * Vᴴ) -
            (W R * deriv (deriv F_hat) R * Vᴴ) -
            (W R * (((P : ℂ) ^ 2) • F_hat R) * Vᴴ) +
            (W R * (((R : ℂ)⁻¹ • Matrix.diagonal fun K ↦ (D R K : ℂ)) * F_hat R) * Vᴴ) := by
          rw [hWW, Matrix.one_mul, hCL, hCdiag]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.one_mul]
    _ = W R * (-deriv (deriv F_hat) R - ((P : ℂ) ^ 2) • F_hat R +
          ((R : ℂ)⁻¹ • Matrix.diagonal fun K ↦ (D R K : ℂ)) * F_hat R -
          (2 : ℂ) • ((W R)ᴴ * deriv W R * deriv F_hat R) -
          (W R)ᴴ * deriv (deriv W) R * F_hat R) * Vᴴ := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
          abel

/-- Asymptotic adiabatic-frame operator identity along any `IsAdiabaticDiagonalization`:
`coulombMatrixResidual C L P (fun r ↦ W r * F_hat r * Vᴴ) R =
W R * transformedExactResidual W D P F_hat R * Vᴴ` eventually as $R \to \infty$ (`Eqs. F-hat`,
`F-hat-eq`). -/
theorem coulombMatrixResidual_adiabatic_transform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C L V d W D) (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ)
    (hF : ∀ᶠ R in atTop, ContDiffAt ℝ 2 F_hat R) :
    ∀ᶠ R in atTop,
      coulombMatrixResidual C L P (fun r ↦ W r * F_hat r * Vᴴ) R =
        W R * transformedExactResidual W D P F_hat R * Vᴴ := by
  refine ((hadiab.eventually_unitary.and hadiab.eventually_diag).and
    (hadiab.eventually_contDiff_matrix.and hF)).mono fun R ⟨⟨hU, hD⟩, hWc, hFc⟩ ↦ ?_
  exact coulombMatrixResidual_adiabatic_transform_at C L V W D P F_hat hU hD hWc hFc

/-- Truncation of the exact adiabatic-frame residual to the $O(R^{-2})$ model equation has error
$O(R^{-3})$ whenever $\hat{\mathbb{F}}(R) = O(1)$ and $\hat{\mathbb{F}}'(R) = O(1)$
(`Eq. F-hat-eq-02`). -/
theorem transformedExactResidual_sub_truncated_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C L V d W D) (P : ℝ) (F_hat : ℝ → Matrix ι ι ℂ)
    (hF : F_hat =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hF' : deriv F_hat =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun R ↦ transformedExactResidual W D P F_hat R -
        transformedTruncatedResidual V L d P F_hat R)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  have hdiff : ∀ R : ℝ,
      transformedExactResidual W D P F_hat R - transformedTruncatedResidual V L d P F_hat R =
        ((R : ℂ)⁻¹ • (Matrix.diagonal (fun K ↦ (D R K : ℂ)) -
          (Matrix.diagonal (fun K ↦ (d K : ℂ)) + (R : ℂ)⁻¹ • firstOrderDiagMatrix V L))) *
            F_hat R -
          (2 : ℂ) • (((W R)ᴴ * deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • adiabaticConnection V L d))) *
            deriv F_hat R) -
          (W R)ᴴ * deriv (deriv W) R * F_hat R := by
    intro R
    rw [transformedExactResidual_def, transformedTruncatedResidual_def]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, smul_add, smul_sub, smul_smul,
      sub_neg_eq_add, div_eq_mul_inv, mul_inv_rev, sq]
    abel
  have hR1 : (fun R : ℝ ↦ (R : ℂ)⁻¹) =O[atTop] (fun R : ℝ ↦ R ^ (-1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
    rw [one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg_one]
  have ht1 : (fun R : ℝ ↦ ((R : ℂ)⁻¹ • (Matrix.diagonal (fun K ↦ (D R K : ℂ)) -
      (Matrix.diagonal (fun K ↦ (d K : ℂ)) + (R : ℂ)⁻¹ • firstOrderDiagMatrix V L))) *
        F_hat R) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    refine ((hR1.smul hadiab.diag_expansion).mul hF).congr' EventuallyEq.rfl ?_
    filter_upwards [inv_eventually_pos_atTop] with R hR
    change (R ^ (-1 : ℝ) • R ^ (-2 : ℝ)) * (1 : ℝ) = R ^ (-3 : ℝ)
    rw [smul_eq_mul, mul_one, ← Real.rpow_add hR]; norm_num
  have ht2 : (fun R : ℝ ↦ (2 : ℂ) • (((W R)ᴴ * deriv W R -
      (-(((R : ℂ) ^ 2)⁻¹ • adiabaticConnection V L d))) * deriv F_hat R)) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp (hadiab.deriv_expansion.mul hF')
    refine isBigO_iff.mpr ⟨‖(2 : ℂ)‖ * c, hc.mono fun R hR ↦ ?_⟩
    rw [norm_smul, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (norm_nonneg (2 : ℂ))
  have hW_d2_O3 : (fun R : ℝ ↦ (W R)ᴴ * deriv (deriv W) R) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    have h2 : (fun R : ℝ ↦ (W R)ᴴ * deriv (deriv W) R -
        ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d)) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      refine hadiab.deriv2_expansion.trans
        (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ ?_⟩)
      have hRpos : 0 < R := by linarith
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _)]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    have hlead : (fun R : ℝ ↦ (2 / (R : ℂ) ^ 3) • adiabaticConnection V L d) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      refine isBigO_iff.mpr ⟨2 * ‖adiabaticConnection V L d‖,
          inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
      rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
        show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_mul_inv]; ring_nf; exact le_rfl
    exact (h2.add hlead).congr_left fun R ↦ sub_add_cancel ((W R)ᴴ * deriv (deriv W) R) _
  have ht3 : (fun R : ℝ ↦ (W R)ᴴ * deriv (deriv W) R * F_hat R) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    simpa using hW_d2_O3.mul hF
  exact ((ht1.sub ht2).sub ht3).congr'
    (Eventually.of_forall fun R ↦ (hdiff R).symm) EventuallyEq.rfl

end Papers.arxiv_2206_07374
