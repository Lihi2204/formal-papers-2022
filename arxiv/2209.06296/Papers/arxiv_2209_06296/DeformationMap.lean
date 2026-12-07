module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06296.LagrangianIntegration
import Mathlib.Data.Matrix.Block

/-!
# Hamiltonian and Lagrangian $2\gamma$ Deformation Maps

Formalizes Section 6 of `arXiv:2209.06296v2`: the nonlinear
Hamiltonian $2\gamma$ deformation map `hamDeformMatrix` / `(hamDeformP, hamDeformQ)`, its action on
`dualityCharge` and `rotCharge`, the gradient-norm identity
for $H(2\gamma)$, the Lagrangian quadratic-form matrix `lagQuadMatrix`, the $4 \times 4$ deformation
matrix `lagDeformMatrix` and metric `lagMetricG`, doubling identities for $(C_1, C_2)$, the
congruence $M^T g M = Q(2\gamma)$, and the $2\gamma$ Lagrangian gradient-norm identity under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.hamDeformMatrix`, `hamDeformP`, `hamDeformQ`,
  `hamDeformMatrix_mulVec_phaseVec`, `dualityCharge_hamDeform_eq_deformedHamiltonian`,
  `deformedHamiltonian_two_mul_eq_norm_grad`: Hamiltonian $2\gamma$ deformation map and gradient
  identity.
* `Papers.arxiv_2209_06296.lagQuadMatrix`, `lagDeformMatrix`, `lagMetricG`, `lagDeformV`,
  `lagDeformQ`, `lagDeformVec`, `lagQuadMatrix_quadForm`, `coeffC1_two_mul`, `coeffC2_two_mul`,
  `lagDeformMatrix_transpose_mul_lagMetricG_mul_lagDeformMatrix`,
  `deformedLagrangian_two_mul_eq_matrix`, `deformedLagrangian_two_mul_eq_metric`,
  `deformedLagrangian_two_mul_eq_norm_grad`: Lagrangian $2\gamma$ matrix congruence, doubled
  coefficients, and gradient identity.

## Source correspondence

* Section 6.1 (`2209.06296v2.tex:544-601`): Hamiltonian
  $2\gamma$ deformation map and gradient identity.
* Section 6.2 (`2209.06296v2.tex:603-683`): Lagrangian $4 \times 4$ deformation
  matrix, congruence, and doubled-parameter Lagrangian.

## Formalization notes

* In `2209.06296v2.tex:604` (Footnote 2), the Lagrangian $2\gamma$ gradient identity is printed
  with leading sign $-\frac{1}{2}$; under the paper's conventions
  $L_0 = \frac{1}{2}(\|v\|^2 - \|q\|^2)$ and $L(\gamma) = L_0 \cosh\gamma + \sinh\gamma
  \sqrt{E_0^2 - J_0^2}$, the exact coefficient is $+\frac{1}{2}$
  (`deformedLagrangian_two_mul_eq_norm_grad`; see `Papers/arxiv_2209_06296/README.md`).
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace Matrix

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 6.1: Hamiltonian $2\gamma$ deformation map -/

/-- The $4 \times 4$ Hamiltonian deformation matrix $\mathbf{M}(\gamma) = C(A(\gamma), B(\gamma))$
(`2209.06296v2.tex:572`). -/
noncomputable def hamDeformMatrix (γ : ℝ) (q p : Vec2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  hamMatrixC (freqA γ q p) (freqB γ q p)

theorem hamDeformMatrix_def :
    hamDeformMatrix = fun γ q p ↦ hamMatrixC (freqA γ q p) (freqB γ q p) := (rfl)

@[simp] theorem hamDeformMatrix_apply (γ : ℝ) (q p : Vec2) :
    hamDeformMatrix γ q p = hamMatrixC (freqA γ q p) (freqB γ q p) := (rfl)

theorem hamDeformMatrix_eq_fromBlocks (γ : ℝ) (q p : Vec2) :
    hamDeformMatrix γ q p =
      Matrix.fromBlocks (freqB γ q p • symplecticJ2) (-(freqA γ q p • 1))
        (freqA γ q p • 1) (freqB γ q p • symplecticJ2) :=
  hamMatrixC_apply _ _

/-- Transformed momentum $\widehat{p} = B(\gamma, q, p) J_2 p - A(\gamma, q, p) q$. -/
noncomputable def hamDeformP (γ : ℝ) (q p : Vec2) : Vec2 :=
  freqB γ q p • rot90 p - freqA γ q p • q

theorem hamDeformP_def :
    hamDeformP = fun γ q p ↦ freqB γ q p • rot90 p - freqA γ q p • q := (rfl)

@[simp] theorem hamDeformP_apply (γ : ℝ) (q p : Vec2) :
    hamDeformP γ q p = freqB γ q p • rot90 p - freqA γ q p • q := (rfl)

/-- Transformed position $\widehat{q} = A(\gamma, q, p) p + B(\gamma, q, p) J_2 q$. -/
noncomputable def hamDeformQ (γ : ℝ) (q p : Vec2) : Vec2 :=
  freqA γ q p • p + freqB γ q p • rot90 q

theorem hamDeformQ_def :
    hamDeformQ = fun γ q p ↦ freqA γ q p • p + freqB γ q p • rot90 q := (rfl)

@[simp] theorem hamDeformQ_apply (γ : ℝ) (q p : Vec2) :
    hamDeformQ γ q p = freqA γ q p • p + freqB γ q p • rot90 q := (rfl)

theorem hamDeformQ_eq_hamiltonianVelocity (γ : ℝ) (q p : Vec2) :
    hamDeformQ γ q p = hamiltonianVelocity γ q p := by
  rw [hamDeformQ_apply, hamiltonianVelocity_apply]

/-- Action of $\mathbf{M}(\gamma)$ on `(p, q)` produces `(hamDeformP, hamDeformQ)`
(`2209.06296v2.tex:560`). -/
theorem hamDeformMatrix_mulVec_phaseVec (γ : ℝ) (q p : Vec2) :
    hamDeformMatrix γ q p *ᵥ phaseVec p q = phaseVec (hamDeformP γ q p) (hamDeformQ γ q p) := by
  rw [hamDeformMatrix_apply, hamMatrixC_mulVec_phaseVec, hamDeformP_apply, hamDeformQ_apply,
    sub_eq_neg_add]

theorem hamDeformQ_eq_symm_fderiv_p (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    hamDeformQ γ q p =
      (InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun u ↦ deformedHamiltonian γ q u) p) := by
  rw [(hasFDerivAt_deformedHamiltonian_p γ hpos).fderiv, LinearIsometryEquiv.symm_apply_apply,
    hamDeformQ_apply]

theorem neg_hamDeformP_eq_symm_fderiv_q (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    -hamDeformP γ q p =
      (InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun y ↦ deformedHamiltonian γ y p) q) := by
  rw [(hasFDerivAt_deformedHamiltonian_q γ hpos).fderiv, LinearIsometryEquiv.symm_apply_apply,
    hamDeformP_apply, neg_sub]

theorem hamiltonianVectorField_deformedHamiltonian_eq_hamDeform (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (cotangentObs (deformedHamiltonian γ)) (toCotangent q p) =
      toCotangent (hamDeformQ γ q p) (hamDeformP γ q p) := by
  rw [hamiltonianVectorField_deformedHamiltonian γ hpos, hamDeformQ_apply, hamDeformP_apply,
    sub_eq_neg_add]

/-- Undeformed oscillator energy $H_0(\widehat{q}, \widehat{p}) = (A^2 + B^2) s + 2 A B j$
(`2209.06296v2.tex:582`). -/
theorem dualityCharge_hamDeform (γ : ℝ) (q p : Vec2) :
    dualityCharge (hamDeformQ γ q p) (hamDeformP γ q p) =
      (freqA γ q p ^ 2 + freqB γ q p ^ 2) * dualityCharge q p +
        2 * freqA γ q p * freqB γ q p * rotCharge q p := by
  rw [dualityCharge_apply, hamDeformP_apply, hamDeformQ_apply, norm_sub_sq_real, norm_add_sq_real,
    norm_smul, norm_smul, norm_smul, norm_smul, norm_rot90, norm_rot90,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_rot90_left p q]
  simp only [dualityCharge_apply, rotCharge_apply, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Rotational charge under the deformation map:
$j(\widehat{q}, \widehat{p}) = (A^2 + B^2) j + 2 A B s$. -/
theorem rotCharge_hamDeform (γ : ℝ) (q p : Vec2) :
    rotCharge (hamDeformQ γ q p) (hamDeformP γ q p) =
      (freqA γ q p ^ 2 + freqB γ q p ^ 2) * rotCharge q p +
        2 * freqA γ q p * freqB γ q p * dualityCharge q p := by
  rw [rotCharge_apply, hamDeformP_apply, hamDeformQ_apply, map_add, map_smul, map_smul,
    rot90_rot90]
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_neg_right, real_inner_self_eq_norm_sq, norm_rot90, inner_rot90_left p q,
    dualityCharge_apply, rotCharge_apply]
  rw [real_inner_comm (rot90 p) q, inner_rot90_left p q]
  ring

/-- Algebraic $2\gamma$ doubling identity $(A^2 + B^2) s + 2 A B j = H(2\gamma, q, p)$ on
$s^2 - j^2 > 0$ (`2209.06296v2.tex:582`). -/
theorem freqA_sq_add_freqB_sq_dualityCharge_add_rotCharge (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    (freqA γ q p ^ 2 + freqB γ q p ^ 2) * dualityCharge q p +
        2 * freqA γ q p * freqB γ q p * rotCharge q p =
      deformedHamiltonian (2 * γ) q p := by
  set s := dualityCharge q p; set j := rotCharge q p; set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hj2 : j ^ 2 = s ^ 2 - Δ ^ 2 := by linarith [Real.sq_sqrt (le_of_lt hpos)]
  rw [freqA_apply, freqB_apply, deformedHamiltonian_apply, Real.cosh_two_mul, Real.sinh_two_mul]
  change ((Real.cosh γ - s * Real.sinh γ / Δ) ^ 2 + (j * Real.sinh γ / Δ) ^ 2) * s +
      2 * (Real.cosh γ - s * Real.sinh γ / Δ) * (j * Real.sinh γ / Δ) * j =
    s * (Real.cosh γ ^ 2 + Real.sinh γ ^ 2) - Δ * (2 * Real.sinh γ * Real.cosh γ)
  field_simp [hΔ_ne]
  rw [hj2]; ring

/-- Equivalent $(A(2\gamma), B(2\gamma))$ form (`2209.06296v2.tex:587`). -/
theorem freqA_sq_add_freqB_sq_dualityCharge_add_rotCharge_eq_two_mul (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    (freqA γ q p ^ 2 + freqB γ q p ^ 2) * dualityCharge q p +
        2 * freqA γ q p * freqB γ q p * rotCharge q p =
      freqA (2 * γ) q p * dualityCharge q p + freqB (2 * γ) q p * rotCharge q p := by
  rw [freqA_sq_add_freqB_sq_dualityCharge_add_rotCharge γ hpos,
    deformedHamiltonian_eq_freqA_freqB (2 * γ) hpos]

/-- One-step $2\gamma$ Hamiltonian deformation $H_0(\widehat{q}, \widehat{p}) = H(2\gamma, q, p)$
(`2209.06296v2.tex:582, 587`). -/
theorem dualityCharge_hamDeform_eq_deformedHamiltonian (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    dualityCharge (hamDeformQ γ q p) (hamDeformP γ q p) = deformedHamiltonian (2 * γ) q p := by
  rw [dualityCharge_hamDeform, freqA_sq_add_freqB_sq_dualityCharge_add_rotCharge γ hpos]

/-- Invariance of the rotational charge $j(\widehat{q}, \widehat{p}) = j(q, p)$ on
$s^2 - j^2 > 0$. -/
theorem rotCharge_hamDeform_eq_rotCharge (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    rotCharge (hamDeformQ γ q p) (hamDeformP γ q p) = rotCharge q p := by
  set s := dualityCharge q p; set j := rotCharge q p; set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hj2 : j ^ 2 = s ^ 2 - Δ ^ 2 := by linarith [Real.sq_sqrt (le_of_lt hpos)]
  have hhyp : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  rw [rotCharge_hamDeform, freqA_apply, freqB_apply]
  change ((Real.cosh γ - s * Real.sinh γ / Δ) ^ 2 + (j * Real.sinh γ / Δ) ^ 2) * j +
      2 * (Real.cosh γ - s * Real.sinh γ / Δ) * (j * Real.sinh γ / Δ) * s = j
  field_simp [hΔ_ne]
  rw [hj2]; linear_combination j * Δ ^ 2 * hhyp

/-- Hamiltonian $2\gamma$ gradient-norm identity (`2209.06296v2.tex:599`):
$H(2\gamma, q, p) = \frac{1}{2}(\|\nabla_p H(\gamma)\|^2 + \|\nabla_q H(\gamma)\|^2)$. -/
theorem deformedHamiltonian_two_mul_eq_norm_grad (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    deformedHamiltonian (2 * γ) q p =
      (1 / 2 : ℝ) *
        (‖(InnerProductSpace.toDual ℝ Vec2).symm
            (fderiv ℝ (fun u ↦ deformedHamiltonian γ q u) p)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ Vec2).symm
            (fderiv ℝ (fun y ↦ deformedHamiltonian γ y p) q)‖ ^ 2) := by
  rw [← hamDeformQ_eq_symm_fderiv_p γ hpos, ← neg_hamDeformP_eq_symm_fderiv_q γ hpos, norm_neg,
    add_comm (‖hamDeformQ γ q p‖ ^ 2), ← dualityCharge_apply,
    dualityCharge_hamDeform_eq_deformedHamiltonian γ hpos]

/-! ### Section 6.2: Lagrangian $2\gamma$ deformation map -/

/-- Quadratic $(C_1, C_2)$ expansion of `deformedLagrangian` (`2209.06296v2.tex:619`):
$L = \frac{1}{2} C_1 \left(\|v\|^2 + \frac{C_2^2 - 1}{C_1^2}\|q\|^2\right) + C_2 J_0(q, v)$. -/
theorem deformedLagrangian_eq_coeffC1_quad (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    deformedLagrangian γ q v =
      (1 / 2 : ℝ) * coeffC1 γ q v * (‖v‖ ^ 2 + (coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v ^ 2 *
        ‖q‖ ^ 2) + coeffC2 γ q v * angMom0 q v := by
  have hid := coeffC1_sq_sub_coeffC2_sq_add_one γ hpos
  rw [deformedLagrangian_eq_coeffC1_coeffC2 γ hpos, energy0_apply]
  field_simp [hc1]
  linear_combination ‖q‖ ^ 2 * hid

/-- The $4 \times 4$ quadratic-form matrix of $L(\gamma, q, v)$ on `phaseVec v q`
(`2209.06296v2.tex:630`). -/
noncomputable def lagQuadMatrix (γ : ℝ) (q v : Vec2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (coeffC1 γ q v • 1) (coeffC2 γ q v • symplecticJ2)
    (-(coeffC2 γ q v • symplecticJ2)) (((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • 1)

theorem lagQuadMatrix_def :
    lagQuadMatrix = fun γ q v ↦
      Matrix.fromBlocks (coeffC1 γ q v • 1) (coeffC2 γ q v • symplecticJ2)
        (-(coeffC2 γ q v • symplecticJ2)) (((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • 1) :=
  (rfl)

@[simp] theorem lagQuadMatrix_apply (γ : ℝ) (q v : Vec2) :
    lagQuadMatrix γ q v =
      Matrix.fromBlocks (coeffC1 γ q v • 1) (coeffC2 γ q v • symplecticJ2)
        (-(coeffC2 γ q v • symplecticJ2)) (((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • 1) :=
  (rfl)

/-- The $4 \times 4$ Lagrangian deformation matrix $M(\gamma)$ (`2209.06296v2.tex:656`). -/
noncomputable def lagDeformMatrix (γ : ℝ) (q v : Vec2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (coeffC1 γ q v • 1) (coeffC2 γ q v • symplecticJ2)
    (coeffC2 γ q v • symplecticJ2) (-(((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • 1))

theorem lagDeformMatrix_def :
    lagDeformMatrix = fun γ q v ↦
      Matrix.fromBlocks (coeffC1 γ q v • 1) (coeffC2 γ q v • symplecticJ2)
        (coeffC2 γ q v • symplecticJ2) (-(((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • 1)) :=
  (rfl)

@[simp] theorem lagDeformMatrix_apply (γ : ℝ) (q v : Vec2) :
    lagDeformMatrix γ q v =
      Matrix.fromBlocks (coeffC1 γ q v • 1) (coeffC2 γ q v • symplecticJ2)
        (coeffC2 γ q v • symplecticJ2) (-(((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • 1)) :=
  (rfl)

/-- The split-signature $4 \times 4$ metric $g^{ab} = \mathrm{diag}(I_2, -I_2)$
(`2209.06296v2.tex:660`). -/
def lagMetricG : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem lagMetricG_def : lagMetricG = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (-1) :=
  (rfl)

@[simp] theorem lagMetricG_apply :
    lagMetricG = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (-1) := (rfl)

/-- Upper block $\widehat{v}_1 = C_1 v + C_2 J_2 q = p(\gamma, q, v)$ of $\widehat{v} = M v$. -/
noncomputable def lagDeformV (γ : ℝ) (q v : Vec2) : Vec2 :=
  coeffC1 γ q v • v + coeffC2 γ q v • rot90 q

theorem lagDeformV_def :
    lagDeformV = fun γ q v ↦ coeffC1 γ q v • v + coeffC2 γ q v • rot90 q := (rfl)

@[simp] theorem lagDeformV_apply (γ : ℝ) (q v : Vec2) :
    lagDeformV γ q v = coeffC1 γ q v • v + coeffC2 γ q v • rot90 q := (rfl)

theorem lagDeformV_eq_lagrangianMomentum (γ : ℝ) (q v : Vec2) :
    lagDeformV γ q v = lagrangianMomentum γ q v := by
  rw [lagDeformV_apply, lagrangianMomentum_apply]

/-- Lower block $\widehat{v}_2 = C_2 J_2 v - \frac{C_2^2 - 1}{C_1} q = -\mathrm{lagrangianForce}$
of $\widehat{v} = M v$. -/
noncomputable def lagDeformQ (γ : ℝ) (q v : Vec2) : Vec2 :=
  coeffC2 γ q v • rot90 v - ((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q

theorem lagDeformQ_def :
    lagDeformQ = fun γ q v ↦
      coeffC2 γ q v • rot90 v - ((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q := (rfl)

@[simp] theorem lagDeformQ_apply (γ : ℝ) (q v : Vec2) :
    lagDeformQ γ q v =
      coeffC2 γ q v • rot90 v - ((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q := (rfl)

theorem lagDeformQ_eq_neg_lagrangianForce (γ : ℝ) (q v : Vec2) :
    lagDeformQ γ q v = -lagrangianForce γ q v := by
  rw [lagDeformQ_apply, lagrangianForce_apply, neg_sub]

/-- Transformed $4$-vector $\widehat{v} = M(\gamma) v$ (`2209.06296v2.tex:675`). -/
noncomputable def lagDeformVec (γ : ℝ) (q v : Vec2) : Fin 2 ⊕ Fin 2 → ℝ :=
  lagDeformMatrix γ q v *ᵥ phaseVec v q

theorem lagDeformVec_def :
    lagDeformVec = fun γ q v ↦ lagDeformMatrix γ q v *ᵥ phaseVec v q := (rfl)

@[simp] theorem lagDeformVec_apply (γ : ℝ) (q v : Vec2) :
    lagDeformVec γ q v = lagDeformMatrix γ q v *ᵥ phaseVec v q := (rfl)

private lemma symplecticJ2_transpose : symplecticJ2.transpose = -symplecticJ2 := by
  rw [symplecticJ2_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma symplecticJ2_transpose_mul_self : symplecticJ2.transpose * symplecticJ2 = 1 := by
  rw [symplecticJ2_transpose, neg_mul, symplecticJ2_mul_self, neg_neg]

private lemma dotProduct_vec (u w : Vec2) :
    dotProduct (fun i ↦ u i) (fun i ↦ w i) = ⟪u, w⟫ := by
  simp [dotProduct, Fin.sum_univ_two, inner_eq_two]

private lemma dotProduct_phaseVec (a₁ b₁ a₂ b₂ : Vec2) :
    dotProduct (phaseVec a₁ b₁) (phaseVec a₂ b₂) = ⟪a₁, a₂⟫ + ⟪b₁, b₂⟫ := by
  simp only [dotProduct, Fintype.sum_sum_type, phaseVec_inl, phaseVec_inr,
    ← dotProduct_vec a₁ a₂, ← dotProduct_vec b₁ b₂]

private lemma lagMetricG_mulVec_phaseVec (a b : Vec2) :
    lagMetricG *ᵥ phaseVec a b = phaseVec a (-b) := by
  rw [lagMetricG_apply, phaseVec_def, Matrix.fromBlocks_mulVec]
  ext x; cases x with
  | inl i => simp [Matrix.one_mulVec]
  | inr i => simp [Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Explicit component formula `lagDeformVec γ q v = phaseVec (lagDeformV γ q v)
(lagDeformQ γ q v)`. -/
theorem lagDeformVec_eq (γ : ℝ) (q v : Vec2) :
    lagDeformVec γ q v = phaseVec (lagDeformV γ q v) (lagDeformQ γ q v) := by
  have hjv := congr_fun (symplecticJ2_mulVec v)
  have hjq := congr_fun (symplecticJ2_mulVec q)
  rw [lagDeformVec_apply, lagDeformMatrix_apply, phaseVec_def, Matrix.fromBlocks_mulVec]
  ext x; cases x with
  | inl i =>
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hjq i, lagDeformV_apply,
      PiLp.add_apply, PiLp.smul_apply]
  | inr i =>
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.smul_mulVec,
      Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hjv i,
      lagDeformQ_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      sub_eq_add_neg]

/-- Canonical momentum-force representation `M(γ) (v, q) = (p(γ, q, v), -F(γ, q, v))`
(`2209.06296v2.tex:675`). -/
theorem lagDeformVec_eq_momentum_force (γ : ℝ) (q v : Vec2) :
    lagDeformMatrix γ q v *ᵥ phaseVec v q =
      phaseVec (lagrangianMomentum γ q v) (-lagrangianForce γ q v) := by
  rw [← lagDeformVec_apply, lagDeformVec_eq, lagDeformV_eq_lagrangianMomentum,
    lagDeformQ_eq_neg_lagrangianForce]

/-- Matrix quadratic form realization of `deformedLagrangian` (`2209.06296v2.tex:624-636`). -/
theorem lagQuadMatrix_quadForm (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    (1 / 2 : ℝ) * dotProduct (phaseVec v q) (lagQuadMatrix γ q v *ᵥ phaseVec v q) =
      deformedLagrangian γ q v := by
  have hjv := congr_fun (symplecticJ2_mulVec v)
  have hjq := congr_fun (symplecticJ2_mulVec q)
  have hmul : lagQuadMatrix γ q v *ᵥ phaseVec v q =
      phaseVec (coeffC1 γ q v • v + coeffC2 γ q v • rot90 q)
        (((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q - coeffC2 γ q v • rot90 v) := by
    rw [lagQuadMatrix_apply, phaseVec_def, Matrix.fromBlocks_mulVec]
    ext x; cases x with
    | inl i =>
      simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hjq i,
        PiLp.add_apply, PiLp.smul_apply]
    | inr i =>
      simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
        Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, hjv i, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        sub_eq_add_neg, add_comm]
  rw [hmul, dotProduct_phaseVec, inner_add_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (rot90 v) q,
    inner_rot90_left v q, ← angMom0_apply, deformedLagrangian_eq_coeffC1_quad γ hpos hc1]
  field_simp [hc1]; ring

/-- Doubling identity $C_1(2\gamma, q, v) = C_1(\gamma, q, v)^2 - C_2(\gamma, q, v)^2$ on
$E_0^2 - J_0^2 > 0$. -/
theorem coeffC1_two_mul (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    coeffC1 (2 * γ) q v = coeffC1 γ q v ^ 2 - coeffC2 γ q v ^ 2 := by
  set σ := energy0 q v; set ρ := angMom0 q v; set Δ := Real.sqrt (σ ^ 2 - ρ ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hρ2 : ρ ^ 2 = σ ^ 2 - Δ ^ 2 := by linarith [Real.sq_sqrt (le_of_lt hpos)]
  rw [coeffC1_apply, coeffC1_apply, coeffC2_apply, Real.cosh_two_mul, Real.sinh_two_mul]
  change Real.cosh γ ^ 2 + Real.sinh γ ^ 2 + σ * (2 * Real.sinh γ * Real.cosh γ) / Δ =
    (Real.cosh γ + σ * Real.sinh γ / Δ) ^ 2 - (-(ρ * Real.sinh γ / Δ)) ^ 2
  field_simp [hΔ_ne]
  rw [hρ2]; ring

/-- Doubling identity $C_2(2\gamma, q, v) = 2 \cosh\gamma \, C_2(\gamma, q, v)$. -/
theorem coeffC2_two_mul (γ : ℝ) (q v : Vec2) :
    coeffC2 (2 * γ) q v = 2 * Real.cosh γ * coeffC2 γ q v := by
  rw [coeffC2_apply, coeffC2_apply, Real.sinh_two_mul]; ring

/-- Equivalent fraction form $C_2(2\gamma) = C_2 (C_1^2 - C_2^2 + 1) / C_1$ on
$E_0^2 - J_0^2 > 0$, $C_1 \neq 0$. -/
theorem coeffC2_two_mul_eq_frac (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    coeffC2 γ q v * (coeffC1 γ q v ^ 2 - coeffC2 γ q v ^ 2 + 1) / coeffC1 γ q v =
      coeffC2 (2 * γ) q v := by
  rw [coeffC1_sq_sub_coeffC2_sq_add_one γ hpos, coeffC2_two_mul]
  field_simp [hc1]

/-- Strict positivity of $C_1(2\gamma, q, v)$ for $\gamma \ge 0$. -/
theorem coeffC1_two_mul_pos_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (q v : Vec2) :
    0 < coeffC1 (2 * γ) q v :=
  coeffC1_pos_of_nonneg (mul_nonneg zero_le_two hγ) q v

/-- Matrix congruence $M(\gamma)^T g M(\gamma) = Q(2\gamma)$ (`2209.06296v2.tex:656-670`). -/
theorem lagDeformMatrix_transpose_mul_lagMetricG_mul_lagDeformMatrix (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0)
    (hc1_two : coeffC1 (2 * γ) q v ≠ 0) :
    (lagDeformMatrix γ q v).transpose * lagMetricG * lagDeformMatrix γ q v =
      lagQuadMatrix (2 * γ) q v := by
  set d := (coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v
  have hc1_sq : coeffC1 γ q v ^ 2 - coeffC2 γ q v ^ 2 = coeffC1 (2 * γ) q v :=
    (coeffC1_two_mul γ hpos).symm
  have h12 : coeffC1 γ q v * coeffC2 γ q v - coeffC2 γ q v * d = coeffC2 (2 * γ) q v := by
    rw [← coeffC2_two_mul_eq_frac γ hpos hc1]; dsimp only [d]; field_simp [hc1]; ring
  have h22 : coeffC2 γ q v ^ 2 - d ^ 2 =
      (coeffC2 (2 * γ) q v ^ 2 - 1) / coeffC1 (2 * γ) q v := by
    have h2γ := coeffC1_sq_sub_coeffC2_sq_add_one (2 * γ) hpos
    have hid := coeffC1_sq_sub_coeffC2_sq_add_one γ hpos
    have hd : d = coeffC1 γ q v - 2 * Real.cosh γ := by
      dsimp only [d]; field_simp [hc1]; linear_combination -hid
    have h2 : coeffC2 γ q v ^ 2 - d ^ 2 = coeffC1 (2 * γ) q v - 2 * Real.cosh (2 * γ) := by
      rw [hd, Real.cosh_two_mul, ← hc1_sq]
      have hsq : Real.cosh γ ^ 2 + Real.sinh γ ^ 2 = 2 * Real.cosh γ ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq γ]
      rw [hsq]; linear_combination -2 * hid
    rw [h2]; field_simp [hc1_two]; linear_combination h2γ
  dsimp only [d] at hc1_sq h12 h22
  rw [lagDeformMatrix_apply, lagMetricG_apply, lagQuadMatrix_apply,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_neg,
    symplecticJ2_transpose, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    symplecticJ2_mul_self, smul_neg, add_zero, zero_add, neg_neg]
  congr 1
  · rw [← hc1_sq, ← sq, ← sq, ← neg_smul, ← add_smul, ← sub_eq_add_neg]
  · rw [← h12, ← neg_smul, ← add_smul]; congr 1; ring
  · rw [← h12, ← neg_smul, ← neg_smul, ← add_smul]; congr 1; ring
  · rw [← h22, ← sq, ← sq, ← neg_smul, ← add_smul, ← sub_eq_add_neg]

/-- Congruence identity for $\gamma \ge 0$ (where $C_1(2\gamma) > 0$ holds automatically). -/
theorem lagDeformMatrix_transpose_mul_lagMetricG_mul_lagDeformMatrix_of_nonneg {γ : ℝ}
    (hγ : 0 ≤ γ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    (lagDeformMatrix γ q v).transpose * lagMetricG * lagDeformMatrix γ q v =
      lagQuadMatrix (2 * γ) q v :=
  lagDeformMatrix_transpose_mul_lagMetricG_mul_lagDeformMatrix γ hpos
    (ne_of_gt (coeffC1_pos_of_nonneg hγ q v)) (ne_of_gt (coeffC1_two_mul_pos_of_nonneg hγ q v))

/-- Doubled Lagrangian as the undeformed harmonic Lagrangian on `(lagDeformQ, lagDeformV)`. -/
theorem deformedLagrangian_two_mul_eq_lagrangian0 (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    deformedLagrangian (2 * γ) q v = lagrangian0 (lagDeformQ γ q v) (lagDeformV γ q v) := by
  have hid := coeffC1_sq_sub_coeffC2_sq_add_one γ hpos
  have hQ : lagDeformQ γ q v =
      coeffC2 γ q v • rot90 v - (coeffC1 γ q v - 2 * Real.cosh γ) • q := by
    rw [lagDeformQ_eq_neg_lagrangianForce, lagrangianForce_eq γ hpos hc1, neg_sub]
  rw [lagrangian0_apply, hQ, lagDeformV_apply, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, norm_smul, norm_smul, norm_rot90, norm_rot90,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_rot90_left v q, ← angMom0_apply,
    deformedLagrangian_eq_coeffC1_coeffC2 (2 * γ) hpos, coeffC1_two_mul γ hpos,
    coeffC2_two_mul, energy0_apply, Real.cosh_two_mul]
  have hhyp : Real.cosh γ ^ 2 + Real.sinh γ ^ 2 = 2 * Real.cosh γ ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq γ]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hhyp]
  linear_combination ‖q‖ ^ 2 * hid

/-- Doubled Lagrangian as `lagrangian0 (lagrangianForce γ q v) (lagrangianMomentum γ q v)`. -/
theorem deformedLagrangian_two_mul_eq_lagrangian0_force_momentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    deformedLagrangian (2 * γ) q v =
      lagrangian0 (lagrangianForce γ q v) (lagrangianMomentum γ q v) := by
  rw [deformedLagrangian_two_mul_eq_lagrangian0 γ hpos hc1,
    lagDeformQ_eq_neg_lagrangianForce, lagDeformV_eq_lagrangianMomentum,
    lagrangian0_apply, lagrangian0_apply, norm_neg]

/-- Doubled Lagrangian in terms of the transformed vector $\widehat{v} = M v$ and metric $g$
(`2209.06296v2.tex:680`): $L(2\gamma, q, v) = \frac{1}{2} \widehat{v}^T g \widehat{v}$. -/
theorem deformedLagrangian_two_mul_eq_metric (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    deformedLagrangian (2 * γ) q v =
      (1 / 2 : ℝ) * dotProduct (lagDeformVec γ q v) (lagMetricG *ᵥ lagDeformVec γ q v) := by
  rw [lagDeformVec_eq, lagMetricG_mulVec_phaseVec, dotProduct_phaseVec, inner_neg_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sub_eq_add_neg,
    ← lagrangian0_apply, deformedLagrangian_two_mul_eq_lagrangian0 γ hpos hc1]

/-- Doubled Lagrangian via the matrix congruence $L(2\gamma) = \frac{1}{2} v^T (M^T g M) v$
(`2209.06296v2.tex:669`). -/
theorem deformedLagrangian_two_mul_eq_matrix (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    deformedLagrangian (2 * γ) q v =
      (1 / 2 : ℝ) * dotProduct (phaseVec v q)
        (((lagDeformMatrix γ q v).transpose * lagMetricG * lagDeformMatrix γ q v) *ᵥ
          phaseVec v q) := by
  rw [deformedLagrangian_two_mul_eq_metric γ hpos hc1, lagDeformVec_apply,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.dotProduct_mulVec (phaseVec v q) (lagDeformMatrix γ q v).transpose,
    Matrix.vecMul_transpose]

/-- Repaired Lagrangian $2\gamma$ gradient-norm identity (`2209.06296v2.tex:604`, Footnote 2, with
exact coefficient $+\frac{1}{2}$):
$L(2\gamma, q, v) = \frac{1}{2}(\|\nabla_v L(\gamma)\|^2 - \|\nabla_q L(\gamma)\|^2)$. -/
theorem deformedLagrangian_two_mul_eq_norm_grad (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    deformedLagrangian (2 * γ) q v =
      (1 / 2 : ℝ) *
        (‖(InnerProductSpace.toDual ℝ Vec2).symm
            (fderiv ℝ (fun u ↦ deformedLagrangian γ q u) v)‖ ^ 2 -
          ‖(InnerProductSpace.toDual ℝ Vec2).symm
            (fderiv ℝ (fun y ↦ deformedLagrangian γ y v) q)‖ ^ 2) := by
  have hv_eq : (fun u ↦ deformedLagrangian γ q u) = fun u ↦ lagrangianPair γ (q, u) :=
    funext fun u ↦ (lagrangianPair_apply γ (q, u)).symm
  have hq_eq : (fun y ↦ deformedLagrangian γ y v) = fun y ↦ lagrangianPair γ (y, v) :=
    funext fun y ↦ (lagrangianPair_apply γ (y, v)).symm
  have hid := coeffC1_sq_sub_coeffC2_sq_add_one γ hpos
  have hhyp : Real.cosh γ ^ 2 + Real.sinh γ ^ 2 = 2 * Real.cosh γ ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq γ]
  have hqv : ⟪q, rot90 v⟫ = -angMom0 q v := by
    rw [real_inner_comm, inner_rot90_left, angMom0_apply]
  rw [hv_eq, hq_eq, (hasFDerivAt_lagrangianPair_v γ hpos).fderiv,
    (hasFDerivAt_lagrangianPair_q γ hpos).fderiv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    lagrangianMomentum_apply, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, norm_smul, norm_smul, norm_rot90, norm_rot90,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hqv, ← angMom0_apply,
    deformedLagrangian_eq_coeffC1_coeffC2 (2 * γ) hpos, coeffC1_two_mul γ hpos,
    coeffC2_two_mul, energy0_apply, Real.cosh_two_mul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hhyp]
  linear_combination ‖q‖ ^ 2 * hid

end Papers.arxiv_2209_06296
