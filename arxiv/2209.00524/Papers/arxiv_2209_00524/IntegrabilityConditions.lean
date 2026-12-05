module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.RecursionOperators

/-!
# Integrability Conditions for Invertible and Singular Quad Systems

This module formalizes Sections 3.1 and 3.2 of Louis Brady and Pavlos Xenitidis,
*"Systems of difference equations, symmetries and integrability conditions"* (`arXiv:2209.00524v1`):

- **Invertible Jacobian matrices (Section 3.1)**: derives the first and second Laurent and Taylor
  integrability conditions (`eq:deteq1L`, `eq:deteq1L2`, `eq:deteq1T`, `eq:deteq1T2`) together
  with their determinant/logarithmic and trace conservation laws (`eq:conlaw1`, `eq:conlaw1a`,
  `eq:conlaw2a`), and provides concrete $1 \times 1$ counterexamples to three typographical slips
  in the printed Taylor formulas (log-det conservation law, second integrability condition, and
  trace conservation law).
- **Singular Jacobian matrices (Section 3.2)**: derives the rearranged first integrability
  conditions (`eq:deteq2a`, `eq:deteq2b`) when $\mathrm{Q}_{(0,0)}, \mathrm{Q}_{(1,1)}$ are
  singular, the local 2-term inverse compositions (`eq:compAB`), and the 3-term triple-product
  integrability conditions (`eq:detallL1`–`eq:detallL3`, `eq:detallT1`–`eq:detallT3`) when all four
  Jacobians are singular.

## Main declarations

- `laurent_conjugacy_of_recop`, `laurent_first_integrability_cond`,
  `laurent_det_conservation_law`, `laurent_log_det_conservation_law`,
  `laurent_second_integrability_cond`, `laurent_trace_conservation_law`,
  `laurent_first_integrability_cond_fwdSymmJac`
- `taylor_conjugacy_of_recop`, `taylor_first_integrability_cond`,
  `taylor_det_conservation_law`, `taylor_log_det_conservation_law`,
  `taylor_second_integrability_cond`, `taylor_trace_conservation_law`,
  `taylor_first_integrability_cond_bwdSymmJac`
- `erratum_taylor_log_det_printed_false`, `erratum_eq_deteq1T2_printed_false`,
  `erratum_eq_conlaw2a_printed_false`
- `singular_rearranged_laurent_cond`, `singular_rearranged_taylor_cond`,
  `local_two_term_inv_comp_laurent`, `singular_local_triple_laurent_conds`,
  `singular_local_triple_taylor_conds`

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`):
  - Section 3 (–)
  - Section 3.1 (–)
  - Section 3.2 (, –)

## Formalization Notes

- In `arXiv:2209.00524v1`, Section 3.1:
  1. Following  (line 537), the logarithmic conservation law prints
     $(\mathcal{T} - 1)\ln\det(\hat{\mathrm{R}}_{-1}) = (\mathcal{S} - 1)\ln\det(\mathrm{G}_0)$
     instead of $-(\mathcal{S} - 1)\mathcal{S}^{-1}\ln\det(\mathrm{G}_0)$.
  2. The second Taylor integrability condition (, line 543) prints
     $\hat{\mathrm{R}}_1$ inside $\mathcal{S}(\mathrm{G}_0^{-1}\hat{\mathrm{R}}_1
     \mathcal{S}^{-1}(\mathrm{G}_1))$ instead of $\hat{\mathrm{R}}_{-1}$.
  3. The Taylor trace conservation law (, line 552) prints
     $\mathcal{S}(\mathrm{G}_1)$ instead of $\mathcal{S}^{-1}(\mathrm{G}_1)$.
  All three printed formulas are refuted on concrete invertible $1 \times 1$ lattice systems in
  `erratum_taylor_log_det_printed_false`, `erratum_eq_deteq1T2_printed_false`, and
  `erratum_eq_conlaw2a_printed_false`, and the repaired identities are proved in
  `taylor_log_det_conservation_law`, `taylor_second_integrability_cond`, and
  `taylor_trace_conservation_law`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

open DifferenceRing

section InvertibleJacobians

/-- Equivalence of $\mathcal{T}(\mathfrak{R}_L) = \mathcal{B}^{-1}_L \mathcal{A}
\mathfrak{R}_L \mathcal{A}^{-1}_L \mathcal{B}$ with $B_L \mathcal{T}(\mathfrak{R}_L) =
\mathfrak{R}_L B_L$ for $B_L = \mathcal{A}^{-1}_L \mathcal{B}$. -/
theorem laurent_conjugacy_of_recop {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val) :
    let BL := LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val
    BL * LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop = Rop * BL := by
  intro BL
  have hB_mul : quadOpBLaurent Q01 Q11.val *
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 = 1 :=
    LaurentDiffOp.mul_firstOrderInv Q01 Q11
  rw [hrec]; calc
    (LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val) *
        (LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
          LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val)
        = LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 *
            ((quadOpBLaurent Q01 Q11.val * LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11) *
              quadOpALaurent Q00 Q10.val) * Rop *
            LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val := by
          simp only [mul_assoc]
    _ = (LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpALaurent Q00 Q10.val) * Rop *
          LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val := by
          rw [hB_mul, one_mul]
    _ = Rop * BL := by
          simp only [BL, quadOpALaurent_def, LaurentDiffOp.firstOrderInv_mul, one_mul, mul_assoc]

/-- First Laurent integrability condition (`eq:deteq1L`):
$\mathcal{T}(\tilde{\mathrm{R}}_1) = \mathrm{B}_0^{-1} \tilde{\mathrm{R}}_1
\mathcal{S}(\mathrm{B}_0)$ with
$\mathrm{B}_0 = \mathcal{S}^{-1}(\mathrm{Q}_{(1,0)}^{-1}\mathrm{Q}_{(1,1)})$. -/
theorem laurent_first_integrability_cond {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val) :
    let B0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ :=
      Units.map ((matShiftS k).symm.toMonoidHom) (Q10⁻¹ * Q11)
    matShiftT k (Rop.coeff 1) = B0.inv * Rop.coeff 1 * matShiftS k B0.val := by
  intro B0
  rcases laurent_invA_mul_B_coeffs Q00 Q01 Q11.val Q10 with ⟨hB_ord, hB0, _⟩
  exact LaurentDiffOp.conjugacy_coeff_one _ Rop (matShiftT k) (matShiftS_comm_matShiftT k)
    hB_ord hR (laurent_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec) B0 hB0

/-- Determinant product conservation law for the leading Laurent coefficient:
$\mathcal{T}(\det \tilde{\mathrm{R}}_1) \cdot \det \mathrm{B}_0 =
\det \tilde{\mathrm{R}}_1 \cdot \mathcal{S}(\det \mathrm{B}_0)$. -/
theorem laurent_det_conservation_law {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val) :
    let B0 := (matShiftS k).symm (Q10.inv * Q11.val)
    gridShiftT (Rop.coeff 1).det * B0.det = (Rop.coeff 1).det * gridShiftS B0.det := by
  rcases laurent_invA_mul_B_coeffs Q00 Q01 Q11.val Q10 with ⟨hB_ord, hB0, _⟩
  have h := LaurentDiffOp.det_conjugacy_coeff_one _ Rop gridShiftT
    (fun _ ↦ rfl) hB_ord hR (laurent_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec)
  simpa [hB0] using h

/-- Logarithmic conservation law (`eq:conlaw1`):
$(\mathcal{T} - 1)\ln\det(\tilde{\mathrm{R}}_1) = (\mathcal{S} - 1)\ln\det(\mathrm{B}_0)$. -/
theorem laurent_log_det_conservation_law {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val)
    (hposR : ∀ nm : ℤ × ℤ, 0 < (Rop.coeff 1).det nm)
    (hposB : ∀ nm : ℤ × ℤ, 0 < ((matShiftS k).symm (Q10.inv * Q11.val)).det nm) (n m : ℤ) :
    Real.log ((Rop.coeff 1).det (n, m + 1)) - Real.log ((Rop.coeff 1).det (n, m)) =
      Real.log (((matShiftS k).symm (Q10.inv * Q11.val)).det (n + 1, m)) -
        Real.log (((matShiftS k).symm (Q10.inv * Q11.val)).det (n, m)) := by
  have hdet := congrFun (laurent_det_conservation_law Q00 Q01 Q10 Q11 Rop hR hrec) (n, m)
  simp only [Pi.mul_apply, gridShiftT_apply, gridShiftS_apply] at hdet
  have hlog := congrArg Real.log hdet
  rw [Real.log_mul (hposR (n, m + 1)).ne' (hposB (n, m)).ne',
    Real.log_mul (hposR (n, m)).ne' (hposB (n + 1, m)).ne'] at hlog
  linarith

/-- Second Laurent integrability condition (`eq:deteq1L2`). -/
theorem laurent_second_integrability_cond {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val)
    (B1 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (hB1 : (matShiftS k).symm (Q10.inv * (Q01 - Q00 * (matShiftS k).symm (Q10.inv * Q11.val))) =
      B1.val) :
    let B0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ :=
      Units.map ((matShiftS k).symm.toMonoidHom) (Q10⁻¹ * Q11)
    matShiftT k (Rop.coeff 0) - B0.inv * Rop.coeff 0 * B0.val =
      B0.inv * Rop.coeff 1 * matShiftS k B1.val -
        B0.inv * B1.val * (matShiftS k).symm (B0.inv * Rop.coeff 1 * matShiftS k B1.val) *
          B1.inv * B0.val := by
  intro B0
  rcases laurent_invA_mul_B_coeffs Q00 Q01 Q11.val Q10 with ⟨hB_ord, hB0, hBm1⟩
  exact LaurentDiffOp.conjugacy_coeff_zero _ Rop (matShiftT k) (matShiftS_comm_matShiftT k)
    hB_ord hR (laurent_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec) B0 B1 hB0 (hBm1.trans hB1)

/-- Laurent trace conservation law (`eq:conlaw1a`):
$(\mathcal{T} - 1)\mathrm{Tr}(\tilde{\mathrm{R}}_0) =
(\mathcal{S} - 1)\mathcal{S}^{-1}\mathrm{Tr}(\mathrm{B}_0^{-1}\tilde{\mathrm{R}}_1
\mathcal{S}(\mathrm{B}_1))$. -/
theorem laurent_trace_conservation_law {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val) :
    let B0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ :=
      Units.map ((matShiftS k).symm.toMonoidHom) (Q10⁻¹ * Q11)
    let B1 := (matShiftS k).symm (Q10.inv * (Q01 - Q00 * B0.val))
    gridShiftT (Rop.coeff 0).trace - (Rop.coeff 0).trace =
      gridShiftS (gridShiftS.symm (B0.inv * Rop.coeff 1 * matShiftS k B1).trace) -
        gridShiftS.symm (B0.inv * Rop.coeff 1 * matShiftS k B1).trace := by
  intro B0 B1
  rcases laurent_invA_mul_B_coeffs Q00 Q01 Q11.val Q10 with ⟨hB_ord, hB0, hBm1⟩
  have h := LaurentDiffOp.trace_conjugacy_coeff_zero _ Rop gridShiftT
    (fun _ ↦ rfl) hB_ord hR (laurent_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec) B0 hB0
  rwa [hBm1] at h

/-- Equivalence of $\mathcal{T}(\mathfrak{R}_T) = \mathcal{B}^{-1}_T \mathcal{A}
\mathfrak{R}_T \mathcal{A}^{-1}_T \mathcal{B}$ with $G_T \mathcal{T}(\mathfrak{R}_T) =
\mathfrak{R}_T G_T$ for $G_T = \mathcal{A}^{-1}_T \mathcal{B}$. -/
theorem taylor_conjugacy_of_recop {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11) :
    let GT := TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11
    GT * TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop = Rop * GT := by
  intro GT
  have hB_mul : quadOpBTaylor Q01.val Q11 *
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 = 1 :=
    TaylorDiffOp.mul_firstOrderInv Q01 Q11
  rw [hrec]; calc
    (TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11) *
        (TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
          TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11)
        = TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 *
            ((quadOpBTaylor Q01.val Q11 * TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11) *
              quadOpATaylor Q00.val Q10) * Rop *
            TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11 := by
          simp only [mul_assoc]
    _ = (TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpATaylor Q00.val Q10) * Rop *
          TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11 := by
          rw [hB_mul, one_mul]
    _ = Rop * GT := by
          simp only [GT, quadOpATaylor_def, TaylorDiffOp.firstOrderInv_mul, one_mul, mul_assoc]

/-- First Taylor integrability condition (`eq:deteq1T`):
$\mathcal{T}(\hat{\mathrm{R}}_{-1}) = \mathrm{G}_0^{-1} \hat{\mathrm{R}}_{-1}
\mathcal{S}^{-1}(\mathrm{G}_0)$ with $\mathrm{G}_0 = \mathrm{Q}_{(0,0)}^{-1}\mathrm{Q}_{(0,1)}$. -/
theorem taylor_first_integrability_cond {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11) :
    let G0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
    matShiftT k (Rop.coeff (-1)) = G0.inv * Rop.coeff (-1) * (matShiftS k).symm G0.val := by
  intro G0
  rcases taylor_invA_mul_B_coeffs Q00 Q10 Q01.val Q11 with ⟨hG_ord, hG0, _⟩
  exact TaylorDiffOp.conjugacy_coeff_neg_one _ Rop (matShiftT k) (matShiftS_comm_matShiftT k)
    hG_ord hR (taylor_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec) G0 hG0

/-- Determinant conservation law for the leading Taylor coefficient:
$\mathcal{T}(\det \hat{\mathrm{R}}_{-1}) \cdot \det \mathrm{G}_0 =
\det \hat{\mathrm{R}}_{-1} \cdot \mathcal{S}^{-1}(\det \mathrm{G}_0)$. -/
theorem taylor_det_conservation_law {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11) :
    let G0 := Q00.inv * Q01.val
    gridShiftT (Rop.coeff (-1)).det * G0.det =
      (Rop.coeff (-1)).det * gridShiftS.symm G0.det := by
  rcases taylor_invA_mul_B_coeffs Q00 Q10 Q01.val Q11 with ⟨hG_ord, hG0, _⟩
  have h := TaylorDiffOp.det_conjugacy_coeff_neg_one _ Rop gridShiftT
    (fun _ ↦ rfl) hG_ord hR (taylor_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec)
  simpa [hG0] using h

/-- Logarithmic conservation law for the leading Taylor coefficient:
$(\mathcal{T} - 1)\ln\det(\hat{\mathrm{R}}_{-1}) =
-(\mathcal{S} - 1)\mathcal{S}^{-1}\ln\det(\mathrm{G}_0)$. -/
theorem taylor_log_det_conservation_law {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11)
    (hposR : ∀ nm : ℤ × ℤ, 0 < (Rop.coeff (-1)).det nm)
    (hposG : ∀ nm : ℤ × ℤ, 0 < (Q00.inv * Q01.val).det nm) (n m : ℤ) :
    Real.log ((Rop.coeff (-1)).det (n, m + 1)) - Real.log ((Rop.coeff (-1)).det (n, m)) =
      Real.log ((Q00.inv * Q01.val).det (n - 1, m)) -
        Real.log ((Q00.inv * Q01.val).det (n, m)) := by
  have hdet := congrFun (taylor_det_conservation_law Q00 Q01 Q10 Q11 Rop hR hrec) (n, m)
  simp only [Pi.mul_apply, gridShiftT_apply, gridShiftS_symm_apply] at hdet
  have hlog := congrArg Real.log hdet
  rw [Real.log_mul (hposR (n, m + 1)).ne' (hposG (n, m)).ne',
    Real.log_mul (hposR (n, m)).ne' (hposG (n - 1, m)).ne'] at hlog
  linarith

/-- Repaired second Taylor integrability condition (`eq:deteq1T2`, replacing the printed
$\hat{\mathrm{R}}_1$ inside $\mathcal{S}(\mathrm{G}_0^{-1}\hat{\mathrm{R}}_1
\mathcal{S}^{-1}(\mathrm{G}_1))$ by $\hat{\mathrm{R}}_{-1}$). -/
theorem taylor_second_integrability_cond {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11)
    (G1 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (hG1 : Q00.inv * (Q11 - Q10 * matShiftS k (Q00.inv * Q01.val)) = G1.val) :
    let G0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
    matShiftT k (Rop.coeff 0) - G0.inv * Rop.coeff 0 * G0.val =
      G0.inv * Rop.coeff (-1) * (matShiftS k).symm G1.val -
        G0.inv * G1.val * matShiftS k (G0.inv * Rop.coeff (-1) * (matShiftS k).symm G1.val) *
          G1.inv * G0.val := by
  intro G0
  rcases taylor_invA_mul_B_coeffs Q00 Q10 Q01.val Q11 with ⟨hG_ord, hG0, hG1'⟩
  exact TaylorDiffOp.conjugacy_coeff_zero _ Rop (matShiftT k) (matShiftS_comm_matShiftT k)
    hG_ord hR (taylor_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec) G0 G1 hG0 (hG1'.trans hG1)

/-- Repaired Taylor trace conservation law (`eq:conlaw2a`, replacing the printed
$\mathcal{S}(\mathrm{G}_1)$ by $\mathcal{S}^{-1}(\mathrm{G}_1)$):
$(\mathcal{T} - 1)\mathrm{Tr}(\hat{\mathrm{R}}_0) =
-(\mathcal{S} - 1)\mathrm{Tr}(\mathrm{G}_0^{-1}\hat{\mathrm{R}}_{-1}
\mathcal{S}^{-1}(\mathrm{G}_1))$. -/
theorem taylor_trace_conservation_law {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11) :
    let G0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
    let G1 := Q00.inv * (Q11 - Q10 * matShiftS k G0.val)
    gridShiftT (Rop.coeff 0).trace - (Rop.coeff 0).trace =
      -(gridShiftS (G0.inv * Rop.coeff (-1) * (matShiftS k).symm G1).trace -
        (G0.inv * Rop.coeff (-1) * (matShiftS k).symm G1).trace) := by
  intro G0 G1
  rcases taylor_invA_mul_B_coeffs Q00 Q10 Q01.val Q11 with ⟨hG_ord, hG0, hG1'⟩
  have h := TaylorDiffOp.trace_conjugacy_coeff_zero _ Rop gridShiftT
    (fun _ ↦ rfl) hG_ord hR (taylor_conjugacy_of_recop Q00 Q01 Q10 Q11 Rop hrec) G0 hG0
  rwa [hG1'] at h

section ErrataCounterexamples

private noncomputable def ceScalarUnit (f : ℤ × ℤ → ℝ) (hf : ∀ nm, f nm ≠ 0) :
    (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ where
  val := Matrix.of fun _ _ ↦ f
  inv := Matrix.of fun _ _ nm ↦ (f nm)⁻¹
  val_inv := by
    ext a b nm; fin_cases a; fin_cases b; simp [Matrix.mul_apply, mul_inv_cancel₀ (hf nm)]
  inv_val := by
    ext a b nm; fin_cases a; fin_cases b; simp [Matrix.mul_apply, inv_mul_cancel₀ (hf nm)]

private def ceG1Fn (nm : ℤ × ℤ) : ℝ := (nm.1 : ℝ) ^ 2 + 1
private def ceQ11Fn (nm : ℤ × ℤ) : ℝ := (nm.1 : ℝ) ^ 2 + 2

private lemma ceG1Fn_ne_zero (nm : ℤ × ℤ) : ceG1Fn nm ≠ 0 := by
  have hsq : (0 : ℝ) ≤ (nm.1 : ℝ) ^ 2 := sq_nonneg _; dsimp [ceG1Fn]; linarith

private lemma ceQ11Fn_ne_zero (nm : ℤ × ℤ) : ceQ11Fn nm ≠ 0 := by
  have hsq : (0 : ℝ) ≤ (nm.1 : ℝ) ^ 2 := sq_nonneg _; dsimp [ceQ11Fn]; linarith

private noncomputable def ceG1Unit := ceScalarUnit ceG1Fn ceG1Fn_ne_zero
private noncomputable def ceQ11Unit := ceScalarUnit ceQ11Fn ceQ11Fn_ne_zero

private noncomputable def ceRop :
    TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1) :=
  TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.inv) * TaylorDiffOp.shiftInv +
    TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.inv)

private lemma ceRop_term0 :
    (TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.inv) *
      (TaylorDiffOp.shiftInv : TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1))) =
      TaylorDiffOp.single (-1) ((matShiftS 1).symm ceG1Unit.inv) := by
  have hs : (TaylorDiffOp.shiftInv :
      TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1)) =
      ((TaylorDiffOp.shiftUnit : (TaylorDiffOp _ _)ˣ) ^ (-1 : ℤ)).val := by
    rw [TaylorDiffOp.shiftUnit_zpow_val]; rfl
  rw [hs, ← TaylorDiffOp.single_eq_C_mul_shiftUnit_zpow]

private lemma ceRop_order : ∀ j < (-1 : ℤ), ceRop.coeff j = 0 := fun j hj ↦ by
  rw [ceRop, TaylorDiffOp.coeff_add, ceRop_term0, TaylorDiffOp.coeff_single, TaylorDiffOp.coeff_C,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

private lemma ceRop_coeffs :
    ceRop.coeff (-1) = (matShiftS 1).symm ceG1Unit.inv ∧
      ceRop.coeff 0 = (matShiftS 1).symm ceG1Unit.inv ∧
      ceRop.coeff 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ceRop, TaylorDiffOp.coeff_add, ceRop_term0]; simp
  · rw [ceRop, TaylorDiffOp.coeff_add, ceRop_term0]; simp
  · rw [ceRop, TaylorDiffOp.coeff_add, ceRop_term0, TaylorDiffOp.coeff_single,
      TaylorDiffOp.coeff_C]; simp

private lemma ceRop_solves_recop :
    TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) ceRop =
      TaylorDiffOp.firstOrderInv (matShiftS 1) (1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ)
          ceQ11Unit.val *
        quadOpATaylor 1 1 * ceRop *
        TaylorDiffOp.firstOrderInv (matShiftS 1) (1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ) 1 *
        quadOpBTaylor 1 ceQ11Unit.val := by
  let I1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ := 1
  let Aop := quadOpATaylor (1 : Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) 1
  let Bop := quadOpBTaylor (1 : Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) ceQ11Unit.val
  let Ainv := TaylorDiffOp.firstOrderInv (matShiftS 1) I1 1
  let Binv := TaylorDiffOp.firstOrderInv (matShiftS 1) I1 ceQ11Unit.val
  let GT := Ainv * Bop
  have hA_mul : Aop * Ainv = 1 := TaylorDiffOp.mul_firstOrderInv I1 1
  have hA_inv_mul : Ainv * Aop = 1 := TaylorDiffOp.firstOrderInv_mul I1 1
  have hB_inv_mul : Binv * Bop = 1 := TaylorDiffOp.firstOrderInv_mul I1 ceQ11Unit.val
  have hGT_def : Aop * GT = Bop := by
    calc Aop * GT = (Aop * Ainv) * Bop := by simp only [GT, mul_assoc]
      _ = Bop := by rw [hA_mul, one_mul]
  have hBop_eq : Bop = Aop + TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.shift := by
    simp only [Bop, Aop, quadOpBTaylor_def, quadOpATaylor_def, ceG1Unit, ceQ11Unit, ceScalarUnit]
    have hmat : (Matrix.of fun _ _ ↦ ceQ11Fn : Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) =
        1 + Matrix.of fun _ _ ↦ ceG1Fn := by
      ext a b nm; fin_cases a; fin_cases b; simp [ceQ11Fn, ceG1Fn]; ring
    rw [hmat, map_add, add_mul, add_assoc]
  have hGT_sub : GT - 1 = Ainv * (TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.shift) := by
    have hA : Aop * (GT - 1) = TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.shift := by
      rw [mul_sub, mul_one, hGT_def, hBop_eq]; abel
    calc GT - 1 = (Ainv * Aop) * (GT - 1) := by rw [hA_inv_mul, one_mul]
      _ = Ainv * (Aop * (GT - 1)) := mul_assoc _ _ _
      _ = Ainv * (TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.shift) := by rw [hA]
  have hRop_factor : ceRop = TaylorDiffOp.shiftInv * TaylorDiffOp.C ceG1Unit.inv * Aop := by
    calc ceRop = TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.inv) * TaylorDiffOp.shiftInv +
          TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.inv) *
            (TaylorDiffOp.shiftInv * TaylorDiffOp.shift) := by
          rw [TaylorDiffOp.shiftInv_mul_shift, mul_one]; rfl
      _ = (TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.inv) * TaylorDiffOp.shiftInv) *
            (1 + TaylorDiffOp.shift) := by simp only [mul_add, mul_one, mul_assoc]
      _ = TaylorDiffOp.shiftInv * TaylorDiffOp.C ceG1Unit.inv * Aop := by
          rw [← TaylorDiffOp.shiftInv_mul_C ceG1Unit.inv]; simp [Aop, quadOpATaylor_def]
  have hGT_sub_Rop : (GT - 1) * ceRop = 1 := by
    rw [hGT_sub, hRop_factor]; calc
      Ainv * (TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.shift) *
          (TaylorDiffOp.shiftInv * TaylorDiffOp.C ceG1Unit.inv * Aop)
          = Ainv * (TaylorDiffOp.C ceG1Unit.val *
              ((TaylorDiffOp.shift * TaylorDiffOp.shiftInv) * TaylorDiffOp.C ceG1Unit.inv)) *
              Aop := by simp only [mul_assoc]
      _ = Ainv * (TaylorDiffOp.C (ceG1Unit.val * ceG1Unit.inv)) * Aop := by
            rw [TaylorDiffOp.shift_mul_shiftInv, one_mul, ← map_mul TaylorDiffOp.C]
      _ = 1 := by rw [ceG1Unit.val_inv, map_one, mul_one, hA_inv_mul]
  have hRop_GT_sub : ceRop * (GT - 1) = 1 := by
    rw [hRop_factor, hGT_sub]; calc
      TaylorDiffOp.shiftInv * TaylorDiffOp.C ceG1Unit.inv * Aop *
          (Ainv * (TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.shift))
          = TaylorDiffOp.shiftInv * (TaylorDiffOp.C ceG1Unit.inv *
              ((Aop * Ainv) * TaylorDiffOp.C ceG1Unit.val)) * TaylorDiffOp.shift := by
            simp only [mul_assoc]
      _ = 1 := by
            rw [hA_mul, one_mul, ← map_mul TaylorDiffOp.C, ceG1Unit.inv_val, map_one, mul_one,
              TaylorDiffOp.shiftInv_mul_shift]
  have hcomm_GT : GT * ceRop = ceRop * GT := by
    have h1 := hGT_sub_Rop.trans hRop_GT_sub.symm
    rw [sub_mul, one_mul, mul_sub, mul_one] at h1; exact sub_left_inj.mp h1
  have hT_Rop :
      TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) ceRop = ceRop := by
    have hmatT : matShiftT 1 ((matShiftS 1).symm ceG1Unit.inv) =
        (matShiftS 1).symm ceG1Unit.inv := by ext a b ⟨n, m⟩; fin_cases a; fin_cases b; rfl
    have hshiftInv : TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
        (TaylorDiffOp.shiftInv :
          TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1)) =
        TaylorDiffOp.shiftInv := by
      calc TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) TaylorDiffOp.shiftInv
            = (TaylorDiffOp.shiftInv * TaylorDiffOp.shift) *
                TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
                  TaylorDiffOp.shiftInv := by rw [TaylorDiffOp.shiftInv_mul_shift, one_mul]
        _ = TaylorDiffOp.shiftInv *
              (TaylorDiffOp.shift *
                TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
                  TaylorDiffOp.shiftInv) := mul_assoc _ _ _
        _ = TaylorDiffOp.shiftInv *
              TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
                (TaylorDiffOp.shift * TaylorDiffOp.shiftInv) := by
              rw [map_mul, TaylorDiffOp.mapRingHom_shift]
        _ = TaylorDiffOp.shiftInv := by rw [TaylorDiffOp.shift_mul_shiftInv, map_one, mul_one]
    simp only [ceRop, map_add, map_mul, TaylorDiffOp.mapRingHom_C, hmatT, hshiftInv]
  rw [hT_Rop]; calc
    ceRop = (Binv * Bop) * ceRop := by rw [hB_inv_mul, one_mul]
    _ = Binv * Aop * (GT * ceRop) := by rw [← hGT_def]; simp only [mul_assoc]
    _ = Binv * Aop * (ceRop * GT) := by rw [hcomm_GT]
    _ = Binv * Aop * ceRop * Ainv * Bop := by simp only [GT, mul_assoc]

/-- Counterexample refuting the printed second Taylor integrability condition (`eq:deteq1T2`) with
$\hat{\mathrm{R}}_1$ inside $\mathcal{S}(\mathrm{G}_0^{-1}\hat{\mathrm{R}}_1
\mathcal{S}^{-1}(\mathrm{G}_1))$ on a concrete invertible $1 \times 1$ lattice system. -/
theorem erratum_eq_deteq1T2_printed_false :
    ∃ (Q00 Q01 Q10 Q11 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ)
      (Rop : TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1))
      (G1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ),
      (∀ j < (-1 : ℤ), Rop.coeff j = 0) ∧
      IsUnit (Rop.coeff (-1)) ∧
      TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) Rop =
        TaylorDiffOp.firstOrderInv (matShiftS 1) Q01 Q11.val * quadOpATaylor Q00.val Q10.val *
          Rop * TaylorDiffOp.firstOrderInv (matShiftS 1) Q00 Q10.val *
          quadOpBTaylor Q01.val Q11.val ∧
      Q00.inv * (Q11.val - Q10.val * matShiftS 1 (Q00.inv * Q01.val)) = G1.val ∧
      let G0 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
      matShiftT 1 (Rop.coeff 0) - G0.inv * Rop.coeff 0 * G0.val ≠
        G0.inv * Rop.coeff (-1) * (matShiftS 1).symm G1.val -
          G0.inv * G1.val * matShiftS 1 (G0.inv * Rop.coeff 1 * (matShiftS 1).symm G1.val) *
            G1.inv * G0.val := by
  refine ⟨1, 1, 1, ceQ11Unit, ceRop, ceG1Unit, ceRop_order, ?_, ceRop_solves_recop, ?_, ?_⟩
  · rw [ceRop_coeffs.1]
    exact (Units.map (matShiftS 1).symm.toMonoidHom ceG1Unit⁻¹).isUnit
  · ext a b nm; fin_cases a; fin_cases b
    simp [ceQ11Unit, ceG1Unit, ceScalarUnit, ceQ11Fn, ceG1Fn]; ring
  · dsimp only
    rcases ceRop_coeffs with ⟨hRm1, hR0, hR1⟩
    intro heq
    have h00 := congrFun (congrFun (congrFun heq 0) 0) (0, 0)
    have h1 : ((1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ)⁻¹ * 1) = 1 := mul_one _
    have h1inv : (1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ).inv = 1 := rfl
    rw [hRm1, hR0, hR1, h1, h1inv] at h00
    simp only [Units.val_one, one_mul, mul_one, mul_zero, zero_mul,
      map_zero, Matrix.sub_apply, Matrix.zero_apply, Pi.sub_apply] at h00
    have hL : matShiftT 1 ((matShiftS 1).symm ceG1Unit.inv) (0 : Fin 1) (0 : Fin 1) (0, 0) -
        ((matShiftS 1).symm ceG1Unit.inv) (0 : Fin 1) (0 : Fin 1) (0, 0) = 0 := by
      simp [ceG1Unit, ceScalarUnit, ceG1Fn]
    have hR : ((matShiftS 1).symm ceG1Unit.inv * (matShiftS 1).symm ceG1Unit.val)
        (0 : Fin 1) (0 : Fin 1) (0, 0) = 1 := by
      rw [← map_mul, ceG1Unit.inv_val, map_one]; rfl
    rw [hL, hR] at h00
    norm_num at h00

/-- Counterexample refuting the printed Taylor trace conservation law (`eq:conlaw2a`) with
$\mathcal{S}(\mathrm{G}_1)$ instead of $\mathcal{S}^{-1}(\mathrm{G}_1)$ on the same concrete
invertible $1 \times 1$ lattice system. -/
theorem erratum_eq_conlaw2a_printed_false :
    ∃ (Q00 Q01 Q10 Q11 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ)
      (Rop : TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1))
      (G1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ),
      (∀ j < (-1 : ℤ), Rop.coeff j = 0) ∧
      IsUnit (Rop.coeff (-1)) ∧
      TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) Rop =
        TaylorDiffOp.firstOrderInv (matShiftS 1) Q01 Q11.val * quadOpATaylor Q00.val Q10.val *
          Rop * TaylorDiffOp.firstOrderInv (matShiftS 1) Q00 Q10.val *
          quadOpBTaylor Q01.val Q11.val ∧
      Q00.inv * (Q11.val - Q10.val * matShiftS 1 (Q00.inv * Q01.val)) = G1.val ∧
      let G0 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
      gridShiftT (Rop.coeff 0).trace - (Rop.coeff 0).trace ≠
        -(gridShiftS (G0.inv * Rop.coeff (-1) * matShiftS 1 G1.val).trace -
          (G0.inv * Rop.coeff (-1) * matShiftS 1 G1.val).trace) := by
  refine ⟨1, 1, 1, ceQ11Unit, ceRop, ceG1Unit, ceRop_order, ?_, ceRop_solves_recop, ?_, ?_⟩
  · rw [ceRop_coeffs.1]
    exact (Units.map (matShiftS 1).symm.toMonoidHom ceG1Unit⁻¹).isUnit
  · ext a b nm; fin_cases a; fin_cases b
    simp [ceQ11Unit, ceG1Unit, ceScalarUnit, ceQ11Fn, ceG1Fn]; ring
  · dsimp only
    rcases ceRop_coeffs with ⟨hRm1, hR0, _⟩
    intro heq
    have h00 := congrFun heq (0, 0)
    rw [hRm1, hR0] at h00
    simp only [inv_one, one_mul, Pi.sub_apply, Pi.neg_apply, gridShiftT_apply, gridShiftS_apply,
      Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at h00
    simp [ceG1Unit, ceScalarUnit, ceG1Fn, Matrix.mul_apply] at h00

private noncomputable def ceLogRopFn (nm : ℤ × ℤ) : ℝ :=
  (ceG1Fn (nm.1 - 1, nm.2) / ceG1Fn nm) ^ nm.2

private lemma ceLogRopFn_pos (nm : ℤ × ℤ) : 0 < ceLogRopFn nm := by
  have h1 : 0 < ceG1Fn (nm.1 - 1, nm.2) := by
    have hsq : (0 : ℝ) ≤ ((nm.1 - 1 : ℤ) : ℝ) ^ 2 := sq_nonneg _
    dsimp [ceG1Fn]; linarith
  have h2 : 0 < ceG1Fn nm := by
    have hsq : (0 : ℝ) ≤ (nm.1 : ℝ) ^ 2 := sq_nonneg _
    dsimp [ceG1Fn]; linarith
  exact zpow_pos (div_pos h1 h2) _

private noncomputable def ceLogRopMat : Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ) :=
  Matrix.of fun _ _ ↦ ceLogRopFn

private noncomputable def ceLogRop :
    TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1) :=
  TaylorDiffOp.C ceLogRopMat * TaylorDiffOp.shiftInv

private lemma ceLogRop_eq_single :
    ceLogRop = TaylorDiffOp.single (-1) ceLogRopMat := by
  have hs : (TaylorDiffOp.shiftInv :
      TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1)) =
      ((TaylorDiffOp.shiftUnit : (TaylorDiffOp _ _)ˣ) ^ (-1 : ℤ)).val := by
    rw [TaylorDiffOp.shiftUnit_zpow_val]; rfl
  rw [ceLogRop, hs, ← TaylorDiffOp.single_eq_C_mul_shiftUnit_zpow]

private lemma ceLogRop_order : ∀ j < (-1 : ℤ), ceLogRop.coeff j = 0 := fun j hj ↦ by
  rw [ceLogRop_eq_single, TaylorDiffOp.coeff_single, ite_eq_right_iff.mpr (by omega)]

private lemma ceLogRop_coeff_neg_one : ceLogRop.coeff (-1) = ceLogRopMat := by
  rw [ceLogRop_eq_single, TaylorDiffOp.coeff_single]; simp

private lemma ceLogRop_solves_recop :
    TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) ceLogRop =
      TaylorDiffOp.firstOrderInv (matShiftS 1) ceG1Unit (matShiftS 1 ceG1Unit.val) *
        quadOpATaylor (1 : Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) 1 * ceLogRop *
        TaylorDiffOp.firstOrderInv (matShiftS 1)
          (1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ) 1 *
        quadOpBTaylor ceG1Unit.val (matShiftS 1 ceG1Unit.val) := by
  let I1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ := 1
  let Aop := quadOpATaylor (1 : Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) 1
  let Bop := quadOpBTaylor ceG1Unit.val (matShiftS 1 ceG1Unit.val)
  let Ainv := TaylorDiffOp.firstOrderInv (matShiftS 1) I1 1
  let Binv := TaylorDiffOp.firstOrderInv (matShiftS 1) ceG1Unit (matShiftS 1 ceG1Unit.val)
  have hA_inv_mul : Ainv * Aop = 1 := TaylorDiffOp.firstOrderInv_mul I1 1
  have hB_inv_mul : Binv * Bop = 1 :=
    TaylorDiffOp.firstOrderInv_mul ceG1Unit (matShiftS 1 ceG1Unit.val)
  have hBop_eq : Bop = Aop * TaylorDiffOp.C ceG1Unit.val := by
    simp only [Bop, Aop, quadOpBTaylor_def, quadOpATaylor_def, map_one, one_mul, add_mul,
      TaylorDiffOp.shift_mul_C]
  have hAinv_Bop : Ainv * Bop = TaylorDiffOp.C ceG1Unit.val := by
    calc Ainv * Bop = Ainv * (Aop * TaylorDiffOp.C ceG1Unit.val) := by rw [hBop_eq]
      _ = (Ainv * Aop) * TaylorDiffOp.C ceG1Unit.val := (mul_assoc _ _ _).symm
      _ = TaylorDiffOp.C ceG1Unit.val := by rw [hA_inv_mul, one_mul]
  have hBinv_Aop : Binv * Aop = TaylorDiffOp.C ceG1Unit.inv := by
    calc Binv * Aop =
          Binv * (Aop * (TaylorDiffOp.C ceG1Unit.val * TaylorDiffOp.C ceG1Unit.inv)) := by
          rw [← map_mul TaylorDiffOp.C, ceG1Unit.val_inv, map_one, mul_one]
      _ = (Binv * (Aop * TaylorDiffOp.C ceG1Unit.val)) * TaylorDiffOp.C ceG1Unit.inv := by
          simp only [mul_assoc]
      _ = (Binv * Bop) * TaylorDiffOp.C ceG1Unit.inv := by rw [← hBop_eq]
      _ = TaylorDiffOp.C ceG1Unit.inv := by rw [hB_inv_mul, one_mul]
  have hconj_mat : matShiftT 1 ceLogRopMat =
      ceG1Unit.inv * ceLogRopMat * (matShiftS 1).symm ceG1Unit.val := by
    ext a b ⟨n, m⟩
    fin_cases a; fin_cases b
    simp only [matShiftT_apply, ceLogRopMat, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.isValue, Pi.mul_apply, matShiftS_symm_apply, ceG1Unit, ceScalarUnit]
    have hg1 : ceG1Fn (n - 1, m + 1) = ceG1Fn (n - 1, m) := rfl
    have hg2 : ceG1Fn (n, m + 1) = ceG1Fn (n, m) := rfl
    have hdiv_ne : ceG1Fn (n - 1, m) / ceG1Fn (n, m) ≠ 0 :=
      div_ne_zero (ceG1Fn_ne_zero _) (ceG1Fn_ne_zero _)
    change ceLogRopFn (n, m + 1) = (ceG1Fn (n, m))⁻¹ * ceLogRopFn (n, m) * ceG1Fn (n - 1, m)
    dsimp [ceLogRopFn]
    rw [hg1, hg2, zpow_add_one₀ hdiv_ne]
    ring
  have hT_Rop : TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) ceLogRop =
      TaylorDiffOp.C (matShiftT 1 ceLogRopMat) * TaylorDiffOp.shiftInv := by
    have hshiftInv : TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
        (TaylorDiffOp.shiftInv :
          TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1)) =
        TaylorDiffOp.shiftInv := by
      calc TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
            TaylorDiffOp.shiftInv
          = (TaylorDiffOp.shiftInv * TaylorDiffOp.shift) *
              TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
                TaylorDiffOp.shiftInv := by rw [TaylorDiffOp.shiftInv_mul_shift, one_mul]
        _ = TaylorDiffOp.shiftInv * (TaylorDiffOp.shift *
              TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1)
                TaylorDiffOp.shiftInv) := mul_assoc _ _ _
        _ = TaylorDiffOp.shiftInv * TaylorDiffOp.mapRingHom (matShiftT 1)
              (matShiftS_comm_matShiftT 1) (TaylorDiffOp.shift * TaylorDiffOp.shiftInv) := by
            rw [map_mul, TaylorDiffOp.mapRingHom_shift]
        _ = TaylorDiffOp.shiftInv := by rw [TaylorDiffOp.shift_mul_shiftInv, map_one, mul_one]
    rw [ceLogRop, map_mul, TaylorDiffOp.mapRingHom_C, hshiftInv]
  rw [hT_Rop, hconj_mat]
  calc TaylorDiffOp.C (ceG1Unit.inv * ceLogRopMat * (matShiftS 1).symm ceG1Unit.val) *
        TaylorDiffOp.shiftInv
      = TaylorDiffOp.C ceG1Unit.inv * TaylorDiffOp.C ceLogRopMat *
          (TaylorDiffOp.C ((matShiftS 1).symm ceG1Unit.val) * TaylorDiffOp.shiftInv) := by
        simp only [map_mul, mul_assoc]
    _ = TaylorDiffOp.C ceG1Unit.inv * (TaylorDiffOp.C ceLogRopMat * TaylorDiffOp.shiftInv) *
          TaylorDiffOp.C ceG1Unit.val := by
        rw [← TaylorDiffOp.shiftInv_mul_C ceG1Unit.val]; simp only [mul_assoc]
    _ = Binv * Aop * ceLogRop * Ainv * Bop := by
        rw [← hBinv_Aop, ← hAinv_Bop]; simp only [ceLogRop, Aop, mul_assoc]

/-- Counterexample refuting the printed Taylor logarithmic conservation law (Section 3.1, line 537
following `eq:deteq1T`), which writes $(\mathcal{S} - 1)\ln\det(\mathrm{G}_0)$ instead of
$-(\mathcal{S} - 1)\mathcal{S}^{-1}\ln\det(\mathrm{G}_0)$, on a concrete positive invertible
$1 \times 1$ lattice system. -/
theorem erratum_taylor_log_det_printed_false :
    ∃ (Q00 Q01 Q10 Q11 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ)
      (Rop : TaylorDiffOp (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ)) (matShiftS 1)),
      (∀ j < (-1 : ℤ), Rop.coeff j = 0) ∧
      TaylorDiffOp.mapRingHom (matShiftT 1) (matShiftS_comm_matShiftT 1) Rop =
        TaylorDiffOp.firstOrderInv (matShiftS 1) Q01 Q11.val * quadOpATaylor Q00.val Q10.val *
          Rop * TaylorDiffOp.firstOrderInv (matShiftS 1) Q00 Q10.val *
          quadOpBTaylor Q01.val Q11.val ∧
      (∀ nm : ℤ × ℤ, 0 < (Rop.coeff (-1)).det nm) ∧
      (∀ nm : ℤ × ℤ, 0 < (Q00.inv * Q01.val).det nm) ∧
      ∃ n m : ℤ,
        Real.log ((Rop.coeff (-1)).det (n, m + 1)) - Real.log ((Rop.coeff (-1)).det (n, m)) ≠
          Real.log ((Q00.inv * Q01.val).det (n + 1, m)) -
            Real.log ((Q00.inv * Q01.val).det (n, m)) := by
  refine ⟨1, ceG1Unit, 1, Units.map (matShiftS 1).toMonoidHom ceG1Unit, ceLogRop, ceLogRop_order,
    ceLogRop_solves_recop, ?_, ?_, 1, 0, ?_⟩
  · intro nm
    rw [ceLogRop_coeff_neg_one, Matrix.det_fin_one]
    exact ceLogRopFn_pos nm
  · intro nm
    have h1inv : (1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ).inv = 1 := rfl
    rw [h1inv, one_mul, Matrix.det_fin_one]
    have hsq : (0 : ℝ) ≤ (nm.1 : ℝ) ^ 2 := sq_nonneg _
    change 0 < ceG1Fn nm; dsimp [ceG1Fn]; linarith
  · have h1inv : (1 : (Matrix (Fin 1) (Fin 1) (ℤ × ℤ → ℝ))ˣ).inv = 1 := rfl
    rw [ceLogRop_coeff_neg_one, h1inv, one_mul, Matrix.det_fin_one, Matrix.det_fin_one]
    change Real.log (ceLogRopFn (1, 1)) - Real.log (ceLogRopFn (1, 0)) ≠
      Real.log (ceG1Fn (2, 0)) - Real.log (ceG1Fn (1, 0))
    have hL1 : ceLogRopFn (1, 1) = 1 / 2 := by
      simp [ceLogRopFn, ceG1Fn]; norm_num
    have hL0 : ceLogRopFn (1, 0) = 1 := by
      simp [ceLogRopFn]
    have hR2 : ceG1Fn (2, 0) = 5 := by dsimp [ceG1Fn]; norm_num
    have hR1 : ceG1Fn (1, 0) = 2 := by dsimp [ceG1Fn]; norm_num
    rw [hL1, hL0, hR2, hR1, Real.log_one, sub_zero]
    have hneg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hpos : Real.log (2 : ℝ) < Real.log (5 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

end ErrataCounterexamples

/-- First-order symmetry leading-term specialization (eqs. `\eqref{eq:RLsym}` and
`\eqref{eq:deteq1L}`): when a Laurent recursion operator has leading $\mathcal{S}^1$ coefficient
given by the forward Jacobian $\partial \boldsymbol{F}/\partial \boldsymbol{u}_{1,0}$
(`fwdSymmJac F`) along `u`, `laurent_first_integrability_cond` yields the matrix determining
equation for `fwdSymmJac F`. -/
theorem laurent_first_integrability_cond_fwdSymmJac {k : ℕ}
    (Q00 Q01 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 Q11 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (F : JetFn k (Fin k → ℝ)) (u : ℤ × ℤ → Fin k → ℝ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hlead : Rop.coeff 1 = Matrix.of fun i j nm ↦ (fwdSymmJac F).eval u nm i j)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      LaurentDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpALaurent Q00 Q10.val * Rop *
        LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11.val) :
    let B0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ :=
      Units.map ((matShiftS k).symm.toMonoidHom) (Q10⁻¹ * Q11)
    let R1 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) :=
      Matrix.of fun i j nm ↦ (fwdSymmJac F).eval u nm i j
    matShiftT k R1 = B0.inv * R1 * matShiftS k B0.val := by
  simpa only [hlead] using laurent_first_integrability_cond Q00 Q01 Q10 Q11 Rop hR hrec

/-- First-order symmetry leading-term specialization (eqs. `\eqref{eq:RTsym}` and
`\eqref{eq:deteq1T}`): when a Taylor recursion operator has leading $\mathcal{S}^{-1}$ coefficient
given by the backward Jacobian $\partial \boldsymbol{F}/\partial \boldsymbol{u}_{-1,0}$
(`bwdSymmJac F`) along `u`, `taylor_first_integrability_cond` yields the matrix determining
equation for `bwdSymmJac F`. -/
theorem taylor_first_integrability_cond_bwdSymmJac {k : ℕ}
    (Q00 Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (F : JetFn k (Fin k → ℝ)) (u : ℤ × ℤ → Fin k → ℝ)
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hlead : Rop.coeff (-1) = Matrix.of fun i j nm ↦ (bwdSymmJac F).eval u nm i j)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00.val Q10 * Rop *
        TaylorDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBTaylor Q01.val Q11) :
    let G0 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ := Q00⁻¹ * Q01
    let Rm1 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) :=
      Matrix.of fun i j nm ↦ (bwdSymmJac F).eval u nm i j
    matShiftT k Rm1 = G0.inv * Rm1 * (matShiftS k).symm G0.val := by
  simpa only [hlead] using taylor_first_integrability_cond Q00 Q01 Q10 Q11 Rop hR hrec

end InvertibleJacobians

section SingularJacobians

/-- Rearranged first Laurent integrability condition (`eq:deteq2a`) when $\mathrm{Q}_{(0,0)}$ and
$\mathrm{Q}_{(1,1)}$ may be singular while $\mathrm{Q}_{(1,0)}$ is invertible:
$\mathrm{A}_0 \mathcal{T}(\tilde{\mathrm{R}}_1) = \tilde{\mathrm{R}}_1 \mathcal{S}(\mathrm{A}_0)$
with $\mathrm{A}_0 = \mathcal{S}^{-1}(\mathrm{Q}_{(1,0)}^{-1}\mathrm{Q}_{(1,1)})$. -/
theorem singular_rearranged_laurent_cond {k : ℕ}
    (Q00 Q01 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q10 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hconj : (LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11) *
        LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      Rop * (LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11)) :
    let A0 := (matShiftS k).symm (Q10.inv * Q11)
    A0 * matShiftT k (Rop.coeff 1) = Rop.coeff 1 * matShiftS k A0 := by
  intro A0
  let AL := LaurentDiffOp.firstOrderInv (matShiftS k) Q00 Q10 * quadOpBLaurent Q01 Q11
  rcases laurent_invA_mul_B_coeffs Q00 Q01 Q11 Q10 with ⟨hA_ord, hA0, _⟩
  change ∀ n > (0 : ℤ), AL.coeff n = 0 at hA_ord
  change AL.coeff 0 = A0 at hA0
  have hTR : ∀ j > (1 : ℤ),
      (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff j = 0 :=
    fun j hj ↦ by simp [hR j hj]
  have hL : (AL * LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff 1 =
      AL.coeff 0 * matShiftT k (Rop.coeff 1) := by
    rw [LaurentDiffOp.coeff_mul_eq_sum_Icc _ _ hA_ord hTR 1, show (1 : ℤ) - 1 = 0 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (1 : ℤ) - 0 = 1 from rfl, zpow_zero,
      LaurentDiffOp.coeff_mapRingHom]; rfl
  have hR1 : (Rop * AL).coeff 1 = Rop.coeff 1 * matShiftS k (AL.coeff 0) := by
    rw [LaurentDiffOp.coeff_mul_eq_sum_Icc _ _ hR hA_ord 1, show (1 : ℤ) - 0 = 1 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (1 : ℤ) - 1 = 0 from rfl, zpow_one]
  have h1 := hL.symm.trans ((congrArg (fun P : LaurentDiffOp _ _ ↦ P.coeff 1) hconj).trans hR1)
  rwa [hA0] at h1

/-- Rearranged first Taylor integrability condition (`eq:deteq2b`) when $\mathrm{Q}_{(0,0)}$ and
$\mathrm{Q}_{(1,1)}$ may be singular while $\mathrm{Q}_{(0,1)}$ is invertible:
$\mathcal{T}(\hat{\mathrm{R}}_{-1}) \mathcal{S}^{-1}(\mathrm{B}_0) =
\mathrm{B}_0 \hat{\mathrm{R}}_{-1}$ with
$\mathrm{B}_0 = \mathrm{Q}_{(0,1)}^{-1}\mathrm{Q}_{(0,0)}$. -/
theorem singular_rearranged_taylor_cond {k : ℕ}
    (Q00 Q10 Q11 : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (Q01 : (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))ˣ)
    (Rop : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hconj : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop *
        (TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00 Q10) =
      (TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00 Q10) * Rop) :
    let B0 := Q01.inv * Q00
    matShiftT k (Rop.coeff (-1)) * (matShiftS k).symm B0 = B0 * Rop.coeff (-1) := by
  intro B0
  let BT := TaylorDiffOp.firstOrderInv (matShiftS k) Q01 Q11 * quadOpATaylor Q00 Q10
  rcases taylor_invA_mul_B_coeffs Q01 Q11 Q00 Q10 with ⟨hB_ord, hB0, _⟩
  change ∀ n < (0 : ℤ), BT.coeff n = 0 at hB_ord
  change BT.coeff 0 = B0 at hB0
  have hTR : ∀ j < (-1 : ℤ),
      (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff j = 0 :=
    fun j hj ↦ by simp [hR j hj]
  have hL :
      (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop * BT).coeff (-1) =
      matShiftT k (Rop.coeff (-1)) * (matShiftS k).symm (BT.coeff 0) := by
    rw [TaylorDiffOp.coeff_mul_eq_sum_Icc _ _ hTR hB_ord (-1), show (-1 : ℤ) - 0 = -1 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (-1 : ℤ) - (-1) = 0 from rfl, zpow_neg_one,
      TaylorDiffOp.coeff_mapRingHom]; rfl
  have hR1 : (BT * Rop).coeff (-1) = BT.coeff 0 * Rop.coeff (-1) := by
    rw [TaylorDiffOp.coeff_mul_eq_sum_Icc _ _ hB_ord hR (-1), show (-1 : ℤ) - (-1) = 0 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (-1 : ℤ) - 0 = -1 from rfl, zpow_zero]; rfl
  have h1 := hL.symm.trans ((congrArg (fun P : TaylorDiffOp _ _ ↦ P.coeff (-1)) hconj).trans hR1)
  rwa [hB0] at h1

/-- Composition of a local 2-term singular inverse $H \mathcal{S}^{-1} + Z$ with a local linear
operator $X + Y \mathcal{S}$ in `LaurentDiffOp` produces a 3-term operator supported in
$\{-1, 0, 1\}$ (`eq:compAB`). -/
theorem local_two_term_inv_comp_laurent {R : Type*} [Ring R] (σ : R ≃+* R) (H Z X Y : R) :
    let P : LaurentDiffOp R σ := (LaurentDiffOp.C H * LaurentDiffOp.shiftInv + LaurentDiffOp.C Z) *
      (LaurentDiffOp.C X + LaurentDiffOp.C Y * LaurentDiffOp.shift)
    (∀ i, i < -1 ∨ 1 < i → P.coeff i = 0) ∧
      P.coeff (-1) = H * σ.symm X ∧
      P.coeff 0 = H * σ.symm Y + Z * X ∧
      P.coeff 1 = Z * Y := by
  intro P
  have hP : P = LaurentDiffOp.C (H * σ.symm X) * LaurentDiffOp.shiftInv +
      LaurentDiffOp.C (H * σ.symm Y + Z * X) +
      LaurentDiffOp.C (Z * Y) * LaurentDiffOp.shift := by
    have h1 : (LaurentDiffOp.C H * (LaurentDiffOp.shiftInv : LaurentDiffOp R σ)) *
        LaurentDiffOp.C X = LaurentDiffOp.C (H * σ.symm X) * LaurentDiffOp.shiftInv := by
      rw [mul_assoc, LaurentDiffOp.shiftInv_mul_C X, ← mul_assoc, ← map_mul]
    have h2 : (LaurentDiffOp.C H * (LaurentDiffOp.shiftInv : LaurentDiffOp R σ)) *
        (LaurentDiffOp.C Y * LaurentDiffOp.shift) = LaurentDiffOp.C (H * σ.symm Y) := by
      rw [mul_assoc, ← mul_assoc LaurentDiffOp.shiftInv (LaurentDiffOp.C Y) LaurentDiffOp.shift,
        LaurentDiffOp.shiftInv_mul_C Y,
        mul_assoc (LaurentDiffOp.C (σ.symm Y)) LaurentDiffOp.shiftInv LaurentDiffOp.shift,
        LaurentDiffOp.shiftInv_mul_shift, mul_one, ← map_mul]
    have h3 : (LaurentDiffOp.C Z : LaurentDiffOp R σ) * LaurentDiffOp.C X =
        LaurentDiffOp.C (Z * X) := (map_mul LaurentDiffOp.C Z X).symm
    have h4 : (LaurentDiffOp.C Z : LaurentDiffOp R σ) *
        (LaurentDiffOp.C Y * LaurentDiffOp.shift) =
        LaurentDiffOp.C (Z * Y) * LaurentDiffOp.shift := by rw [← mul_assoc, ← map_mul]
    calc P = (LaurentDiffOp.C H * LaurentDiffOp.shiftInv) * LaurentDiffOp.C X +
            (LaurentDiffOp.C H * LaurentDiffOp.shiftInv) *
              (LaurentDiffOp.C Y * LaurentDiffOp.shift) +
            (LaurentDiffOp.C Z * LaurentDiffOp.C X +
              LaurentDiffOp.C Z * (LaurentDiffOp.C Y * LaurentDiffOp.shift)) := by
          dsimp [P]; simp only [add_mul, mul_add]; abel_nf
      _ = LaurentDiffOp.C (H * σ.symm X) * LaurentDiffOp.shiftInv +
            LaurentDiffOp.C (H * σ.symm Y + Z * X) +
            LaurentDiffOp.C (Z * Y) * LaurentDiffOp.shift := by
          rw [h1, h2, h3, h4, map_add]; abel_nf
  have hSinv : ∀ r : R, (LaurentDiffOp.C r * (LaurentDiffOp.shiftInv : LaurentDiffOp R σ)) =
      LaurentDiffOp.single (-1) r := fun r ↦ by
    apply LaurentDiffOp.toTaylor_injective
    have h1 : (LaurentDiffOp.C r : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C r :=
      LaurentDiffOp.toTaylor_ofTaylor _
    have h2 : (LaurentDiffOp.shiftInv : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shift :=
      LaurentDiffOp.toTaylor_ofTaylor _
    have h3 : (LaurentDiffOp.single (-1) r : LaurentDiffOp R σ).toTaylor =
        TaylorDiffOp.single 1 r := LaurentDiffOp.toTaylor_ofTaylor _
    have hs : (TaylorDiffOp.shift : TaylorDiffOp R σ.symm) =
        ((TaylorDiffOp.shiftUnit : (TaylorDiffOp R σ.symm)ˣ) ^ (1 : ℤ)).val := by
      rw [TaylorDiffOp.shiftUnit_zpow_val]; rfl
    rw [LaurentDiffOp.toTaylor_mul, h1, h2, h3, hs, ← TaylorDiffOp.single_eq_C_mul_shiftUnit_zpow]
  have hS : ∀ r : R, (LaurentDiffOp.C r * (LaurentDiffOp.shift : LaurentDiffOp R σ)) =
      LaurentDiffOp.single 1 r := fun r ↦ by
    apply LaurentDiffOp.toTaylor_injective
    have h1 : (LaurentDiffOp.C r : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C r :=
      LaurentDiffOp.toTaylor_ofTaylor _
    have h2 : (LaurentDiffOp.shift : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shiftInv :=
      LaurentDiffOp.toTaylor_ofTaylor _
    have h3 : (LaurentDiffOp.single 1 r : LaurentDiffOp R σ).toTaylor =
        TaylorDiffOp.single (-1) r := LaurentDiffOp.toTaylor_ofTaylor _
    have hs : (TaylorDiffOp.shiftInv : TaylorDiffOp R σ.symm) =
        ((TaylorDiffOp.shiftUnit : (TaylorDiffOp R σ.symm)ˣ) ^ (-1 : ℤ)).val := by
      rw [TaylorDiffOp.shiftUnit_zpow_val]; rfl
    rw [LaurentDiffOp.toTaylor_mul, h1, h2, h3, hs, ← TaylorDiffOp.single_eq_C_mul_shiftUnit_zpow]
  rw [hP, hSinv, hS]
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rcases hi with hlt | hgt <;>
      rw [LaurentDiffOp.coeff_add, LaurentDiffOp.coeff_add, LaurentDiffOp.coeff_single,
        LaurentDiffOp.coeff_C, LaurentDiffOp.coeff_single,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), add_zero, add_zero]
  · simp only [LaurentDiffOp.coeff_add, LaurentDiffOp.coeff_single, LaurentDiffOp.coeff_C]; simp
  · simp only [LaurentDiffOp.coeff_add, LaurentDiffOp.coeff_single, LaurentDiffOp.coeff_C]; simp
  · simp only [LaurentDiffOp.coeff_add, LaurentDiffOp.coeff_single, LaurentDiffOp.coeff_C]; simp

/-- Local 3-term Laurent integrability conditions (`eq:detallL1`–`eq:detallL3`) when all four
Jacobian matrices are singular and $\mathcal{T}(\mathfrak{R}_L) = A \mathfrak{R}_L B$ with
$A = \mathrm{A}_{-1}\mathcal{S}^{-1} + \mathrm{A}_0 + \mathrm{A}_1\mathcal{S}$ and
$B = \mathrm{B}_{-1}\mathcal{S}^{-1} + \mathrm{B}_0 + \mathrm{B}_1\mathcal{S}$. -/
theorem singular_local_triple_laurent_conds {k : ℕ}
    (A Rop B : LaurentDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hA : ∀ i, i < -1 ∨ 1 < i → A.coeff i = 0)
    (hB : ∀ j, j < -1 ∨ 1 < j → B.coeff j = 0)
    (hR : ∀ j > (1 : ℤ), Rop.coeff j = 0)
    (hrec : LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      A * Rop * B) :
    A.coeff 1 * matShiftS k (Rop.coeff 1) * matShiftS k (matShiftS k (B.coeff 1)) = 0 ∧
      A.coeff 1 * matShiftS k (Rop.coeff 1) * matShiftS k (matShiftS k (B.coeff 0)) +
        (A.coeff 0 * Rop.coeff 1 + A.coeff 1 * matShiftS k (Rop.coeff 0)) *
          matShiftS k (B.coeff 1) = 0 ∧
      matShiftT k (Rop.coeff 1) =
        A.coeff 1 * matShiftS k (Rop.coeff 1) * matShiftS k (matShiftS k (B.coeff (-1))) +
          (A.coeff 0 * Rop.coeff 1 + A.coeff 1 * matShiftS k (Rop.coeff 0)) *
            matShiftS k (B.coeff 0) +
          (A.coeff (-1) * (matShiftS k).symm (Rop.coeff 1) + A.coeff 0 * Rop.coeff 0 +
            A.coeff 1 * matShiftS k (Rop.coeff (-1))) * B.coeff 1 := by
  rcases LaurentDiffOp.localTriple_coeffs A Rop B hA hB hR with ⟨hc3, hc2, hc1⟩
  have h3 : (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff 3 =
      (A * Rop * B).coeff 3 := congrArg (fun P : LaurentDiffOp _ _ ↦ P.coeff 3) hrec
  have h2 : (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff 2 =
      (A * Rop * B).coeff 2 := congrArg (fun P : LaurentDiffOp _ _ ↦ P.coeff 2) hrec
  have h1 : (LaurentDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff 1 =
      (A * Rop * B).coeff 1 := congrArg (fun P : LaurentDiffOp _ _ ↦ P.coeff 1) hrec
  rw [LaurentDiffOp.coeff_mapRingHom, hR 3 (by omega), map_zero, hc3] at h3
  rw [LaurentDiffOp.coeff_mapRingHom, hR 2 (by omega), map_zero, hc2] at h2
  rw [LaurentDiffOp.coeff_mapRingHom, hc1] at h1
  exact ⟨h3.symm, h2.symm, h1⟩

/-- Local 3-term Taylor integrability conditions (`eq:detallT1`–`eq:detallT3`) when all four
Jacobian matrices are singular and $\mathcal{T}(\mathfrak{R}_T) = A \mathfrak{R}_T B$ with
$A = \mathrm{A}_{-1}\mathcal{S}^{-1} + \mathrm{A}_0 + \mathrm{A}_1\mathcal{S}$ and
$B = \mathrm{B}_{-1}\mathcal{S}^{-1} + \mathrm{B}_0 + \mathrm{B}_1\mathcal{S}$. -/
theorem singular_local_triple_taylor_conds {k : ℕ}
    (A Rop B : TaylorDiffOp (Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ)) (matShiftS k))
    (hA : ∀ i, i < -1 ∨ 1 < i → A.coeff i = 0)
    (hB : ∀ j, j < -1 ∨ 1 < j → B.coeff j = 0)
    (hR : ∀ j < (-1 : ℤ), Rop.coeff j = 0)
    (hrec : TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop =
      A * Rop * B) :
    A.coeff (-1) * (matShiftS k).symm (Rop.coeff (-1)) *
        (matShiftS k).symm ((matShiftS k).symm (B.coeff (-1))) = 0 ∧
      A.coeff (-1) * (matShiftS k).symm (Rop.coeff (-1)) *
          (matShiftS k).symm ((matShiftS k).symm (B.coeff 0)) +
        (A.coeff 0 * Rop.coeff (-1) + A.coeff (-1) * (matShiftS k).symm (Rop.coeff 0)) *
          (matShiftS k).symm (B.coeff (-1)) = 0 ∧
      matShiftT k (Rop.coeff (-1)) =
        A.coeff (-1) * (matShiftS k).symm (Rop.coeff (-1)) *
            (matShiftS k).symm ((matShiftS k).symm (B.coeff 1)) +
          (A.coeff 0 * Rop.coeff (-1) + A.coeff (-1) * (matShiftS k).symm (Rop.coeff 0)) *
            (matShiftS k).symm (B.coeff 0) +
          (A.coeff (-1) * (matShiftS k).symm (Rop.coeff 1) + A.coeff 0 * Rop.coeff 0 +
            A.coeff 1 * matShiftS k (Rop.coeff (-1))) * B.coeff (-1) := by
  rcases TaylorDiffOp.localTriple_coeffs A Rop B hA hB hR with ⟨hcm3, hcm2, hcm1⟩
  have h3 : (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff (-3) =
      (A * Rop * B).coeff (-3) := congrArg (fun P : TaylorDiffOp _ _ ↦ P.coeff (-3)) hrec
  have h2 : (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff (-2) =
      (A * Rop * B).coeff (-2) := congrArg (fun P : TaylorDiffOp _ _ ↦ P.coeff (-2)) hrec
  have h1 : (TaylorDiffOp.mapRingHom (matShiftT k) (matShiftS_comm_matShiftT k) Rop).coeff (-1) =
      (A * Rop * B).coeff (-1) := congrArg (fun P : TaylorDiffOp _ _ ↦ P.coeff (-1)) hrec
  rw [TaylorDiffOp.coeff_mapRingHom, hR (-3) (by omega), map_zero, hcm3] at h3
  rw [TaylorDiffOp.coeff_mapRingHom, hR (-2) (by omega), map_zero, hcm2] at h2
  rw [TaylorDiffOp.coeff_mapRingHom, hcm1] at h1
  exact ⟨h3.symm, h2.symm, h1⟩

end SingularJacobians

end Papers.arxiv_2209_00524
