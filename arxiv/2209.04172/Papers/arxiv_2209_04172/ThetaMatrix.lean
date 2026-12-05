module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Papers.arxiv_2209_04172.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow

/-!
# Matrix Cayley-Type Mapping $\Theta$ and Rectangular-Diagonal Derivative

This module formalizes the algebraic, topological, and smooth foundations of the Cayley-type
matrix mapping $\Theta$ (Section 3.3 and Appendix D) of Cuevas, Álvarez-Vizoso, Beltrán,
Santamaría, Tuček, and Peters, *"Constellations on the Sphere with Efficient Encoding-Decoding
for Noncoherent Communications"* (`arXiv:2209.04172v1`), under standard Lean axioms:

1. **Algebraic identities and global bijection**: positive definiteness of
   $\mathbf{I}_q + \mathbf{A}\mathbf{A}^{\mathrm{H}}$ and
   $\mathbf{I}_M - \Theta(\mathbf{A})^{\mathrm{H}}\Theta(\mathbf{A})$, the power law
   $(\mathbf{I}_M - \Theta(\mathbf{A})^{\mathrm{H}}\Theta(\mathbf{A}))^s =
   (\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-s}$, mapping into the open
   operator-norm unit ball $\mathbb{B}_{\mathrm{op}}$, mutual inverse identities for $\Theta$ and
   $\Theta^{-1}$, injectivity, and left/right unitary equivariance.
2. **Smoothness and rectangular-diagonal derivative**: openness of $\mathbb{B}_{\mathrm{op}}$,
   $C^\infty$ regularity of $\Theta$ on $\mathbb{C}^{q \times M}$ and $\Theta^{-1}$ on
   $\mathbb{B}_{\mathrm{op}}$, and directional derivatives of $\Theta$ at rectangular diagonal
   matrices.

## Main declarations

* `posDef_one_add_mul_conjTranspose_self`, `matRpow_mul_self_eq_one_add`,
  `one_sub_conjTranspose_thetaMatrix_mul_self`,
  `matRpow_one_sub_conjTranspose_thetaMatrix_mul_self`, `thetaMatrix_mem_opUnitBall`,
  `thetaMatrixInv_thetaMatrix`, `thetaMatrix_thetaMatrixInv`, `thetaMatrix_injective`,
  `thetaMatrix_unitary_equivariant`.
* `isOpen_opUnitBall`, `contDiff_thetaMatrix`, `contDiffOn_thetaMatrixInv`, `rectDiag`,
  `rectDiag_def`, `rectDiag_apply`, `one_add_conjTranspose_rectDiag_mul_self`,
  `fderiv_thetaMatrix_rectDiag`.

## Source correspondence

* Section 3.3: `thetaMatrix_mem_opUnitBall`,
  `thetaMatrixInv_thetaMatrix`, `thetaMatrix_thetaMatrixInv`, `contDiff_thetaMatrix`,
  `contDiffOn_thetaMatrixInv`.
* Appendix D: `thetaMatrix_unitary_equivariant`,
  `fderiv_thetaMatrix_rectDiag`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Module Filter
open scoped Topology ENNReal NNReal ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_04172

/-! ### 1. Algebraic Identities, Unit-Ball Mapping, and Unitary Equivariance -/

/-- For any matrix $\mathbf{A} \in \mathbb{C}^{q \times M}$, the left Gram-shifted matrix
$\mathbf{I}_q + \mathbf{A} \mathbf{A}^{\mathrm{H}}$ is positive definite. -/
theorem posDef_one_add_mul_conjTranspose_self {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) + A * Aᴴ).PosDef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    posDef_one_add_conjTranspose_mul_self Aᴴ

/-- Squaring $(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}} \mathbf{A})^{1/2}$ recovers
$\mathbf{I}_M + \mathbf{A}^{\mathrm{H}} \mathbf{A}$. -/
theorem matRpow_mul_self_eq_one_add {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    matRpow (1 + Aᴴ * A) (1 / 2 : ℝ) * matRpow (1 + Aᴴ * A) (1 / 2 : ℝ) = 1 + Aᴴ * A := by
  have hpos := posDef_one_add_conjTranspose_mul_self A
  rw [matRpow_mul_matRpow hpos, add_halves, matRpow_one hpos]

private theorem matRpow_matRpow {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef)
    (a b : ℝ) :
    matRpow (matRpow P a) b = matRpow P (a * b) := by
  have hPa : (matRpow P a).PosDef := posDef_matRpow hP a
  rw [matRpow_eq_exp_smul_cfc_log hPa, matRpow_eq_exp_smul_cfc_log hP,
    matRpow_eq_exp_smul_cfc_log hP]
  have hlog0 : (cfc Real.log P).IsHermitian := by
    let : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.l2OpNormedAlgebraReal
    exact Matrix.isHermitian_iff_isSelfAdjoint.2 (cfc_predicate Real.log P)
  have hlog : (a • cfc Real.log P).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hlog0.apply]
  rw [hlog.cfc_log_exp, smul_smul, mul_comm b a]

/-- For every $\mathbf{A} \in \mathbb{C}^{q \times M}$,
$\mathbf{I}_M - \Theta(\mathbf{A})^{\mathrm{H}} \Theta(\mathbf{A}) =
(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}} \mathbf{A})^{-1}$. -/
theorem one_sub_conjTranspose_thetaMatrix_mul_self {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    (1 : Matrix (Fin M) (Fin M) ℂ) - (thetaMatrix A)ᴴ * thetaMatrix A =
      matRpow (1 + Aᴴ * A) (-1 : ℝ) := by
  set P : Matrix (Fin M) (Fin M) ℂ := 1 + Aᴴ * A
  have hP : P.PosDef := posDef_one_add_conjTranspose_mul_self A
  set S : Matrix (Fin M) (Fin M) ℂ := matRpow P (-(1 / 2 : ℝ))
  have hS : S.IsHermitian := isHermitian_matRpow hP (-(1 / 2 : ℝ))
  have hSPS : S * P * S = 1 := by
    have h1 : S * P = matRpow P (1 / 2 : ℝ) := by
      calc S * P = matRpow P (-(1 / 2 : ℝ)) * matRpow P 1 := by rw [matRpow_one hP]
        _ = matRpow P (-(1 / 2 : ℝ) + 1) := matRpow_mul_matRpow hP _ _
        _ = matRpow P (1 / 2 : ℝ) := by norm_num
    rw [h1, matRpow_mul_matRpow hP]
    norm_num
    exact matRpow_zero hP
  have hSS : S * S = matRpow P (-1 : ℝ) := by
    rw [matRpow_mul_matRpow hP]
    norm_num
  have hAA : Aᴴ * A = P - 1 := by simp [P]
  calc (1 : Matrix (Fin M) (Fin M) ℂ) - (thetaMatrix A)ᴴ * thetaMatrix A
      = 1 - (A * S)ᴴ * (A * S) := by rw [thetaMatrix_def]
    _ = 1 - S * (Aᴴ * A) * S := by
      rw [Matrix.conjTranspose_mul, hS.eq]
      simp only [Matrix.mul_assoc]
    _ = 1 - (S * P * S - S * S) := by
      rw [hAA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = matRpow P (-1 : ℝ) := by
      rw [hSPS, hSS]
      abel

/-- For every $\mathbf{A} \in \mathbb{C}^{q \times M}$ and $s \in \mathbb{R}$,
$(\mathbf{I}_M - \Theta(\mathbf{A})^{\mathrm{H}} \Theta(\mathbf{A}))^s =
(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}} \mathbf{A})^{-s}$. -/
theorem matRpow_one_sub_conjTranspose_thetaMatrix_mul_self {q M : ℕ}
    (A : Matrix (Fin q) (Fin M) ℂ) (s : ℝ) :
    matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - (thetaMatrix A)ᴴ * thetaMatrix A) s =
      matRpow (1 + Aᴴ * A) (-s) := by
  rw [one_sub_conjTranspose_thetaMatrix_mul_self A,
    matRpow_matRpow (posDef_one_add_conjTranspose_mul_self A) (-1 : ℝ) s, neg_one_mul]

private theorem mem_opUnitBall_iff_posDef {q M : ℕ} (W : Matrix (Fin q) (Fin M) ℂ) :
    W ∈ opUnitBall q M ↔ ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W).PosDef := by
  refine ⟨posDef_one_sub_conjTranspose_mul_self, fun hH => ?_⟩
  rw [mem_opUnitBall_iff, matOpNorm_eq_norm]
  let T : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin q) (n := Fin M)).trans
      LinearMap.toContinuousLinearMap W
  change ‖T‖ < 1
  rcases isEmpty_or_nonempty (Fin M) with hM | hM
  · have hle : ‖T‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun x => ?_
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    linarith
  · obtain ⟨i₀⟩ := hM
    have : Nontrivial (EuclideanSpace ℂ (Fin M)) :=
      ⟨⟨EuclideanSpace.single i₀ (1 : ℂ), 0, fun h => by
        have := congr_fun (congr_arg WithLp.ofLp h) i₀
        simp at this⟩⟩
    obtain ⟨x₀, hx₀mem, hx₀max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin M)) 1).exists_isMaxOn
        (NormedSpace.sphere_nonempty.2 zero_le_one) T.continuous.norm.continuousOn
    have hx₀norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.1 hx₀mem
    have hx₀ne : x₀ ≠ 0 := fun h => by simp [h] at hx₀norm
    have hdot1 : star x₀.ofLp ⬝ᵥ ((1 : Matrix (Fin M) (Fin M) ℂ) *ᵥ x₀.ofLp) =
        ((‖x₀‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply,
        RCLike.star_def, RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    have hdot2 : star x₀.ofLp ⬝ᵥ ((Wᴴ * W) *ᵥ x₀.ofLp) = ((‖T x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      simp only [T, LinearMap.coe_toContinuousLinearMap', LinearEquiv.trans_apply,
        Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply,
        RCLike.star_def, RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    have hpos : (0 : ℝ) < 1 - ‖T x₀‖ ^ 2 := by
      have hv : x₀.ofLp ≠ 0 := fun h => hx₀ne (PiLp.ext fun i => congr_fun h i)
      have hquad := (Matrix.posDef_iff_dotProduct_mulVec.1 hH).2 hv
      rw [Matrix.sub_mulVec, dotProduct_sub, hdot1, hdot2, hx₀norm, one_pow, Complex.ofReal_one]
        at hquad
      exact_mod_cast hquad
    have hTx₀_lt : ‖T x₀‖ < 1 := by
      nlinarith [norm_nonneg (T x₀)]
    have hbound : ‖T‖ ≤ ‖T x₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (T x₀)) fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hxpos.le,
            inv_mul_cancel₀ hxpos.ne']
        have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T x₀‖ := hx₀max hmem
        rw [T.map_smul_of_tower, norm_smul, norm_inv, Real.norm_of_nonneg hxpos.le] at hle
        rw [mul_comm]
        exact (inv_mul_le_iff₀ hxpos).1 hle
    exact hbound.trans_lt hTx₀_lt

/-- The image of $\Theta$ lies in the open operator-norm unit ball
$\{\mathbf{W} \in \mathbb{C}^{q \times M} : \|\mathbf{W}\|_{\mathrm{op}} < 1\}$. -/
theorem thetaMatrix_mem_opUnitBall {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    thetaMatrix A ∈ opUnitBall q M := by
  rw [mem_opUnitBall_iff_posDef, one_sub_conjTranspose_thetaMatrix_mul_self]
  exact posDef_matRpow (posDef_one_add_conjTranspose_mul_self A) (-1 : ℝ)

/-- Left inverse identity $\Theta^{-1}(\Theta(\mathbf{A})) = \mathbf{A}$ on
$\mathbb{C}^{q \times M}$. -/
theorem thetaMatrixInv_thetaMatrix {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    thetaMatrixInv (thetaMatrix A) = A := by
  rw [thetaMatrixInv_def, matRpow_one_sub_conjTranspose_thetaMatrix_mul_self A (-(1 / 2 : ℝ)),
    neg_neg, thetaMatrix_def, Matrix.mul_assoc,
    matRpow_mul_matRpow (posDef_one_add_conjTranspose_mul_self A), neg_add_cancel,
    matRpow_zero (posDef_one_add_conjTranspose_mul_self A), Matrix.mul_one]

/-- Right inverse identity $\Theta(\Theta^{-1}(\mathbf{W})) = \mathbf{W}$ on the open
operator-norm unit ball. -/
theorem thetaMatrix_thetaMatrixInv {q M : ℕ} {W : Matrix (Fin q) (Fin M) ℂ}
    (hW : W ∈ opUnitBall q M) :
    thetaMatrix (thetaMatrixInv W) = W := by
  set Q : Matrix (Fin M) (Fin M) ℂ := 1 - Wᴴ * W
  have hQ : Q.PosDef := posDef_one_sub_conjTranspose_mul_self hW
  set R : Matrix (Fin M) (Fin M) ℂ := matRpow Q (-(1 / 2 : ℝ))
  have hR : R.IsHermitian := isHermitian_matRpow hQ (-(1 / 2 : ℝ))
  have hRQR : R * Q * R = 1 := by
    have h1 : R * Q = matRpow Q (1 / 2 : ℝ) := by
      calc R * Q = matRpow Q (-(1 / 2 : ℝ)) * matRpow Q 1 := by rw [matRpow_one hQ]
        _ = matRpow Q (-(1 / 2 : ℝ) + 1) := matRpow_mul_matRpow hQ _ _
        _ = matRpow Q (1 / 2 : ℝ) := by norm_num
    rw [h1, matRpow_mul_matRpow hQ]
    norm_num
    exact matRpow_zero hQ
  have hRR : R * R = matRpow Q (-1 : ℝ) := by
    rw [matRpow_mul_matRpow hQ]
    norm_num
  have hgram : 1 + (thetaMatrixInv W)ᴴ * thetaMatrixInv W = matRpow Q (-1 : ℝ) := by
    have hWW : Wᴴ * W = 1 - Q := by simp [Q]
    calc 1 + (thetaMatrixInv W)ᴴ * thetaMatrixInv W
        = 1 + (W * R)ᴴ * (W * R) := by rw [thetaMatrixInv_def]
      _ = 1 + R * (Wᴴ * W) * R := by
        rw [Matrix.conjTranspose_mul, hR.eq]
        simp only [Matrix.mul_assoc]
      _ = 1 + (R * R - R * Q * R) := by
        rw [hWW, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = matRpow Q (-1 : ℝ) := by
        rw [hRQR, hRR]
        abel
  rw [thetaMatrix_def, hgram, matRpow_matRpow hQ (-1 : ℝ) (-(1 / 2 : ℝ)), neg_mul_neg, one_mul,
    thetaMatrixInv_def, Matrix.mul_assoc, matRpow_mul_matRpow hQ, neg_add_cancel,
    matRpow_zero hQ, Matrix.mul_one]

/-- Injectivity of $\Theta$ on $\mathbb{C}^{q \times M}$. -/
theorem thetaMatrix_injective {q M : ℕ} :
    Function.Injective (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) :=
  Function.LeftInverse.injective thetaMatrixInv_thetaMatrix

private theorem matRpow_eq_cfc {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef) (s : ℝ) :
    matRpow P s = cfc (fun x : ℝ => x ^ s) P := by
  let : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.l2OpNormedAlgebraReal
  change P ^ s = cfc (fun x : ℝ => x ^ s) P
  exact CFC.rpow_eq_cfc_real hP.posSemidef.nonneg

/-- Left and right unitary equivariance $\Theta(\mathbf{U} \mathbf{A} \mathbf{V}) =
\mathbf{U} \Theta(\mathbf{A}) \mathbf{V}$ for $\mathbf{U} \in U(q)$ and
$\mathbf{V} \in U(M)$. -/
theorem thetaMatrix_unitary_equivariant {q M : ℕ} (U : Matrix.unitaryGroup (Fin q) ℂ)
    (V : Matrix.unitaryGroup (Fin M) ℂ) (A : Matrix (Fin q) (Fin M) ℂ) :
    thetaMatrix (U.1 * A * V.1) = U.1 * thetaMatrix A * V.1 := by
  set P₁ : Matrix (Fin M) (Fin M) ℂ := 1 + (U.1 * A * V.1)ᴴ * (U.1 * A * V.1)
  set P₂ : Matrix (Fin M) (Fin M) ℂ := 1 + Aᴴ * A
  have hP₁ : P₁.PosDef := posDef_one_add_conjTranspose_mul_self (U.1 * A * V.1)
  have hP₂ : P₂.PosDef := posDef_one_add_conjTranspose_mul_self A
  have hUU : U.1ᴴ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
  have hVV : V.1ᴴ * V.1 = 1 := Unitary.star_mul_self_of_mem V.2
  have hVVstar : V.1 * V.1ᴴ = 1 := Unitary.mul_star_self_of_mem V.2
  have hP₁_eq : P₁ = V.1ᴴ * P₂ * V.1 := by
    calc P₁ = 1 + V.1ᴴ * Aᴴ * (U.1ᴴ * U.1) * A * V.1 := by
          simp only [P₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V.1ᴴ * V.1 + V.1ᴴ * (Aᴴ * A) * V.1 := by
          rw [hUU, Matrix.mul_one, hVV]
          simp only [Matrix.mul_assoc]
      _ = V.1ᴴ * P₂ * V.1 := by
          simp only [P₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hinter : P₂ * V.1 = V.1 * P₁ := by
    rw [hP₁_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVVstar, Matrix.one_mul]
  have hrpow : matRpow P₁ (-(1 / 2 : ℝ)) = V.1ᴴ * matRpow P₂ (-(1 / 2 : ℝ)) * V.1 := by
    have hcfc : cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P₂ * V.1 =
        V.1 * cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P₁ :=
      hP₂.isHermitian.cfc_mul_eq_mul_cfc hP₁.isHermitian hinter (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
    rw [matRpow_eq_cfc hP₁, matRpow_eq_cfc hP₂]
    calc cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P₁
        = 1 * cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P₁ := (Matrix.one_mul _).symm
      _ = V.1ᴴ * (V.1 * cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P₁) := by
        rw [← hVV, Matrix.mul_assoc]
      _ = V.1ᴴ * cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P₂ * V.1 := by
        rw [← hcfc, Matrix.mul_assoc]
  calc thetaMatrix (U.1 * A * V.1)
      = (U.1 * A * V.1) * matRpow P₁ (-(1 / 2 : ℝ)) := thetaMatrix_def _
    _ = (U.1 * A * V.1) * (V.1ᴴ * matRpow P₂ (-(1 / 2 : ℝ)) * V.1) := by rw [hrpow]
    _ = U.1 * A * (V.1 * V.1ᴴ) * matRpow P₂ (-(1 / 2 : ℝ)) * V.1 := by
      simp only [Matrix.mul_assoc]
    _ = U.1 * (A * matRpow P₂ (-(1 / 2 : ℝ))) * V.1 := by
      rw [hVVstar, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = U.1 * thetaMatrix A * V.1 := by rw [← thetaMatrix_def]

/-! ### 2. Smoothness and Fréchet Derivatives of Matrix Operations -/

private def conjTransposeCLM (q M : ℕ) :
    Matrix (Fin q) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin q) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by
        ext i j
        simp [Matrix.conjTranspose_apply] }

private def matrixMulCLM (q M N : ℕ) :
    Matrix (Fin q) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin N) ℂ →L[ℝ]
      Matrix (Fin q) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A =>
        LinearMap.toContinuousLinearMap
          { toFun := fun B => A * B
            map_add' := Matrix.mul_add A
            map_smul' := fun r B => by
              ext i j
              simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
      map_add' := fun A₁ A₂ => by
        ext B i j
        simp [Matrix.add_mul]
      map_smul' := fun r A => by
        ext B i j
        simp [Matrix.mul_apply, Finset.mul_sum] }

private theorem contDiff_matrixMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q M N : ℕ} {f : E → Matrix (Fin q) (Fin M) ℂ} {g : E → Matrix (Fin M) (Fin N) ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f x * g x) :=
  ((matrixMulCLM q M N).contDiff.comp hf).clm_apply hg

private theorem contDiffOn_matrixMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q M N : ℕ} {f : E → Matrix (Fin q) (Fin M) ℂ} {g : E → Matrix (Fin M) (Fin N) ℂ}
    {s : Set E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x * g x) s :=
  ((matrixMulCLM q M N).contDiff.comp_contDiffOn hf).clm_apply hg

private theorem hasFDerivAt_matrixMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q M N : ℕ} {f : E → Matrix (Fin q) (Fin M) ℂ} {g : E → Matrix (Fin M) (Fin N) ℂ}
    {f' : E →L[ℝ] Matrix (Fin q) (Fin M) ℂ} {g' : E →L[ℝ] Matrix (Fin M) (Fin N) ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ L : E →L[ℝ] Matrix (Fin q) (Fin N) ℂ,
      HasFDerivAt (fun y => f y * g y) L x ∧ ∀ h, L h = f x * g' h + f' h * g x :=
  ⟨_, ((matrixMulCLM q M N).hasFDerivAt.comp x hf).clm_apply hg, fun _ => rfl⟩

private def toHermitianCLM (M : ℕ) :
    Matrix (Fin M) (Fin M) ℂ →L[ℝ] selfAdjoint (Matrix (Fin M) (Fin M) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ⟨(1 / 2 : ℝ) • (X + Xᴴ), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, star_trivial, add_comm]⟩
      map_add' := fun X Y => by
        ext i j
        simp [Matrix.conjTranspose_add]
        ring
      map_smul' := fun r X => by
        ext i j
        simp [Complex.real_smul]
        ring }

private theorem coe_toHermitianCLM_of_isHermitian {M : ℕ} {X : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.IsHermitian) :
    (toHermitianCLM M X : Matrix (Fin M) (Fin M) ℂ) = X := by
  ext i j
  change ((1 / 2 : ℝ) • (X + Xᴴ)) i j = X i j
  simp [hX.apply i j, Complex.real_smul]
  ring

private def saValCLM (M : ℕ) :
    selfAdjoint (Matrix (Fin M) (Fin M) ℂ) →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
  (selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)).subtypeL

private def posDefSA (M : ℕ) : Set (selfAdjoint (Matrix (Fin M) (Fin M) ℂ)) :=
  {P | (P : Matrix (Fin M) (Fin M) ℂ).PosDef}

private theorem isOpen_posDefSA (M : ℕ) : IsOpen (posDefSA M) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint

private def matRpowSA (M : ℕ) (s : ℝ) :
    selfAdjoint (Matrix (Fin M) (Fin M) ℂ) → Matrix (Fin M) (Fin M) ℂ :=
  fun P => matRpow (P : Matrix (Fin M) (Fin M) ℂ) s

private theorem contDiffOn_matRpowSA (M : ℕ) (s : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matRpowSA M s) (posDefSA M) := by
  have hrpow : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun Q : Matrix (Fin M) (Fin M) ℂ => Q ^ s) {Q | Q.PosDef} :=
    (Matrix.contDiffOn_rpow (n := Fin M) (𝕜 := ℂ) s).restrict_scalars ℝ
  exact hrpow.comp (saValCLM M).contDiff.contDiffOn (fun _ hP => hP)

private def gramAddSA (q M : ℕ) (A : Matrix (Fin q) (Fin M) ℂ) :
    selfAdjoint (Matrix (Fin M) (Fin M) ℂ) :=
  toHermitianCLM M (1 + Aᴴ * A)

private theorem coe_gramAddSA {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    (gramAddSA q M A : Matrix (Fin M) (Fin M) ℂ) = 1 + Aᴴ * A :=
  coe_toHermitianCLM_of_isHermitian (posDef_one_add_conjTranspose_mul_self A).isHermitian

private theorem gramAddSA_mem_posDefSA {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    gramAddSA q M A ∈ posDefSA M := by
  rw [posDefSA, Set.mem_ofPred_eq, coe_gramAddSA]
  exact posDef_one_add_conjTranspose_mul_self A

private theorem contDiff_gramAddSA (q M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (gramAddSA q M) := by
  refine (toHermitianCLM M).contDiff.comp ?_
  exact contDiff_const.add (contDiff_matrixMul (conjTransposeCLM q M).contDiff contDiff_id)

private def gramSubSA (q M : ℕ) (W : Matrix (Fin q) (Fin M) ℂ) :
    selfAdjoint (Matrix (Fin M) (Fin M) ℂ) :=
  toHermitianCLM M (1 - Wᴴ * W)

private theorem coe_gramSubSA {q M : ℕ} (W : Matrix (Fin q) (Fin M) ℂ) :
    (gramSubSA q M W : Matrix (Fin M) (Fin M) ℂ) = 1 - Wᴴ * W := by
  refine coe_toHermitianCLM_of_isHermitian ?_
  simp [Matrix.IsHermitian]

private theorem gramSubSA_mem_posDefSA {q M : ℕ} {W : Matrix (Fin q) (Fin M) ℂ}
    (hW : W ∈ opUnitBall q M) :
    gramSubSA q M W ∈ posDefSA M := by
  rw [posDefSA, Set.mem_ofPred_eq, coe_gramSubSA]
  exact posDef_one_sub_conjTranspose_mul_self hW

private theorem contDiff_gramSubSA (q M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (gramSubSA q M) := by
  refine (toHermitianCLM M).contDiff.comp ?_
  exact contDiff_const.sub (contDiff_matrixMul (conjTransposeCLM q M).contDiff contDiff_id)

/-- The operator-norm unit ball `opUnitBall q M` is open in `Matrix (Fin q) (Fin M) ℂ`. -/
theorem isOpen_opUnitBall (q M : ℕ) : IsOpen (opUnitBall q M) := by
  have heq : opUnitBall q M = {W : Matrix (Fin q) (Fin M) ℂ | ‖W‖ < 1} := by
    ext W
    simp only [mem_opUnitBall_iff, matOpNorm_eq_norm, Set.mem_ofPred_eq]
  rw [heq]
  exact isOpen_lt continuous_norm continuous_const

/-- Smoothness ($C^\infty$) of $\Theta$ on $\mathbb{C}^{q \times M}$. -/
theorem contDiff_thetaMatrix {q M : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞)
      (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) := by
  have heq : (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) =
      fun A => A * matRpowSA M (-(1 / 2 : ℝ)) (gramAddSA q M A) := by
    ext A i j
    simp [thetaMatrix_def, matRpowSA, coe_gramAddSA]
  rw [heq]
  refine contDiff_matrixMul contDiff_id ?_
  exact (contDiffOn_matRpowSA M (-(1 / 2 : ℝ))).comp_contDiff (contDiff_gramAddSA q M)
    gramAddSA_mem_posDefSA

/-- Smoothness ($C^\infty$) of $\Theta^{-1}$ on the open operator-norm unit ball. -/
theorem contDiffOn_thetaMatrixInv {q M : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (thetaMatrixInv : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ)
      (opUnitBall q M) := by
  have heq : (thetaMatrixInv : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ) =
      fun W => W * matRpowSA M (-(1 / 2 : ℝ)) (gramSubSA q M W) := by
    ext W i j
    simp [thetaMatrixInv_def, matRpowSA, coe_gramSubSA]
  rw [heq]
  refine contDiffOn_matrixMul contDiffOn_id ?_
  exact (contDiffOn_matRpowSA M (-(1 / 2 : ℝ))).comp (contDiff_gramSubSA q M).contDiffOn
    fun _ hW => gramSubSA_mem_posDefSA hW

/-! ### 3. Derivative at Rectangular Diagonal Matrices and Jacobian Determinant -/

private theorem matRpow_diagonal {M : ℕ} (v : Fin M → ℝ) (hv : ∀ j, 0 < v j) (s : ℝ) :
    matRpow (Matrix.diagonal (fun j => (v j : ℂ))) s =
      Matrix.diagonal (fun j => ((v j ^ s : ℝ) : ℂ)) := by
  have hD : (Matrix.diagonal (fun j => (v j : ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun j => Complex.zero_lt_real.2 (hv j))
  let L : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun j => ((Real.log (v j) : ℝ) : ℂ))
  have hL : L.IsHermitian := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [L]
    · simp [L, hij, hij.symm]
  have hexpL : NormedSpace.exp L = Matrix.diagonal (fun j => (v j : ℂ)) := by
    dsimp [L]
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log (hv i)]
  have hlog : cfc Real.log (Matrix.diagonal (fun j => (v j : ℂ))) = L := by
    rw [← hexpL, hL.cfc_log_exp]
  rw [matRpow_eq_exp_smul_cfc_log hD, hlog]
  have hsL : s • L = Matrix.diagonal (fun j => ((s * Real.log (v j) : ℝ) : ℂ)) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [L, Complex.real_smul]
    · simp [L, hij]
  rw [hsL, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.rpow_def_of_pos (hv i),
    mul_comm]

private theorem diag_rpow_half_inv {M : ℕ} (ρ : Fin M → ℝ) (hρ : ∀ j, 0 < ρ j) :
    matRpowSA M (-(1 / 2 : ℝ))
      ⟨Matrix.diagonal (fun j => ((ρ j ^ 2 : ℝ) : ℂ)),
        (Matrix.PosDef.diagonal (fun j =>
          Complex.zero_lt_real.2 (sq_pos_of_pos (hρ j)))).isHermitian⟩ =
      Matrix.diagonal (fun j => ((ρ j : ℂ))⁻¹) := by
  simp only [matRpowSA]
  rw [matRpow_diagonal (fun j => ρ j ^ 2) (fun j => sq_pos_of_pos (hρ j)) (-(1 / 2 : ℝ))]
  congr 1
  ext i
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hρ i).le]
  norm_num
  rw [Real.rpow_neg_one, Complex.ofReal_inv]

private theorem fderiv_matRpowSA_neg_half_diagonal {M : ℕ} (ρ : Fin M → ℝ) (hρ : ∀ j, 0 < ρ j)
    (P₀ : selfAdjoint (Matrix (Fin M) (Fin M) ℂ))
    (hP₀ : (P₀ : Matrix (Fin M) (Fin M) ℂ) = Matrix.diagonal (fun j => ((ρ j ^ 2 : ℝ) : ℂ)))
    (H : selfAdjoint (Matrix (Fin M) (Fin M) ℂ)) (a b : Fin M) :
    fderiv ℝ (matRpowSA M (-(1 / 2 : ℝ))) P₀ H a b =
      - ((H : Matrix (Fin M) (Fin M) ℂ) a b) /
        ((ρ a : ℂ) * (ρ b : ℂ) * ((ρ a : ℂ) + (ρ b : ℂ))) := by
  have hP₀mem : P₀ ∈ posDefSA M := by
    rw [posDefSA, Set.mem_ofPred_eq, hP₀]
    exact Matrix.PosDef.diagonal (fun j => Complex.zero_lt_real.2 (sq_pos_of_pos (hρ j)))
  have hnhds : posDefSA M ∈ 𝓝 P₀ := (isOpen_posDefSA M).mem_nhds hP₀mem
  let R := matRpowSA M (1 / 2 : ℝ)
  let S := matRpowSA M (-(1 / 2 : ℝ))
  have hRdiff : DifferentiableAt ℝ R P₀ :=
    ((contDiffOn_matRpowSA M (1 / 2 : ℝ)).differentiableOn (by simp) P₀ hP₀mem).differentiableAt
      hnhds
  have hSdiff : DifferentiableAt ℝ S P₀ :=
    ((contDiffOn_matRpowSA M (-(1 / 2 : ℝ))).differentiableOn (by simp) P₀ hP₀mem).differentiableAt
      hnhds
  have hRP₀ : R P₀ = Matrix.diagonal (fun j => (ρ j : ℂ)) := by
    simp only [R, matRpowSA, hP₀]
    rw [matRpow_diagonal (fun j => ρ j ^ 2) (fun j => sq_pos_of_pos (hρ j)) (1 / 2 : ℝ)]
    congr 1
    ext i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hρ i).le]
    norm_num
  have hSP₀ : S P₀ = Matrix.diagonal (fun j => ((ρ j : ℂ))⁻¹) := by
    have hP₀' : P₀ = ⟨Matrix.diagonal (fun j => ((ρ j ^ 2 : ℝ) : ℂ)),
        (Matrix.PosDef.diagonal (fun j =>
          Complex.zero_lt_real.2 (sq_pos_of_pos (hρ j)))).isHermitian⟩ := Subtype.ext hP₀
    rw [hP₀']
    exact diag_rpow_half_inv ρ hρ
  have heqRR : ∀ᶠ P in 𝓝 P₀, R P * R P = (P : Matrix (Fin M) (Fin M) ℂ) := by
    filter_upwards [hnhds] with P hP
    simp only [R, matRpowSA]
    rw [matRpow_mul_matRpow hP, add_halves, matRpow_one hP]
  have hderivRR :
      R P₀ * fderiv ℝ R P₀ H + fderiv ℝ R P₀ H * R P₀ =
        (H : Matrix (Fin M) (Fin M) ℂ) := by
    obtain ⟨L, h1, hL⟩ := hasFDerivAt_matrixMul hRdiff.hasFDerivAt hRdiff.hasFDerivAt
    have h2 : HasFDerivAt (fun P => R P * R P) (saValCLM M) P₀ :=
      (saValCLM M).hasFDerivAt.congr_of_eventuallyEq heqRR
    have hu := congrArg (fun M' => M' H) (h1.unique h2)
    rw [hL H] at hu
    exact hu
  have heqRS : ∀ᶠ P in 𝓝 P₀, R P * S P = (1 : Matrix (Fin M) (Fin M) ℂ) := by
    filter_upwards [hnhds] with P hP
    simp only [R, S, matRpowSA]
    rw [matRpow_mul_matRpow hP, add_neg_cancel, matRpow_zero hP]
  have hderivRS : R P₀ * fderiv ℝ S P₀ H + fderiv ℝ R P₀ H * S P₀ = 0 := by
    obtain ⟨L, h1, hL⟩ := hasFDerivAt_matrixMul hRdiff.hasFDerivAt hSdiff.hasFDerivAt
    have h2 : HasFDerivAt (fun P => R P * S P)
        (0 : selfAdjoint (Matrix (Fin M) (Fin M) ℂ) →L[ℝ] Matrix (Fin M) (Fin M) ℂ) P₀ :=
      (hasFDerivAt_const _ _).congr_of_eventuallyEq heqRS
    have hu := congrArg (fun M' => M' H) (h1.unique h2)
    rw [hL H] at hu
    exact hu
  have hDR_ab : fderiv ℝ R P₀ H a b =
      (H : Matrix (Fin M) (Fin M) ℂ) a b / ((ρ a : ℂ) + (ρ b : ℂ)) := by
    have hab := congr_fun (congr_fun hderivRR a) b
    rw [Matrix.add_apply, hRP₀, Matrix.diagonal_mul, Matrix.mul_diagonal] at hab
    have hne : (ρ a : ℂ) + (ρ b : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos (hρ a) (hρ b)).ne'
    apply eq_div_of_mul_eq hne
    linear_combination hab
  have hab2 := congr_fun (congr_fun hderivRS a) b
  rw [Matrix.add_apply, Matrix.zero_apply, hRP₀, hSP₀, Matrix.diagonal_mul,
    Matrix.mul_diagonal] at hab2
  have ha_ne : (ρ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ a).ne'
  have hb_ne : (ρ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ b).ne'
  have hab_ne : (ρ a : ℂ) + (ρ b : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (hρ a) (hρ b)).ne'
  rw [hDR_ab] at hab2
  field_simp at hab2 ⊢
  linear_combination hab2

/-- Rectangular diagonal matrix of shape `q × M` with diagonal entries `(d i : ℂ)`. -/
def rectDiag (q M : ℕ) (d : ℕ → ℝ) : Matrix (Fin q) (Fin M) ℂ :=
  Matrix.of fun (i : Fin q) (j : Fin M) => if (i : ℕ) = (j : ℕ) then (d i : ℂ) else 0

/-- Definitional formula for `rectDiag`. -/
theorem rectDiag_def (q M : ℕ) (d : ℕ → ℝ) :
    rectDiag q M d =
      Matrix.of fun (i : Fin q) (j : Fin M) => if (i : ℕ) = (j : ℕ) then (d i : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `rectDiag`. -/
@[simp, grind =]
theorem rectDiag_apply (q M : ℕ) (d : ℕ → ℝ) (i : Fin q) (j : Fin M) :
    rectDiag q M d i j = if (i : ℕ) = (j : ℕ) then (d i : ℂ) else 0 := by
  rfl

private theorem sum_rectDiag_mul {q M : ℕ} (d : ℕ → ℝ) (f : Fin q → ℂ) (a : Fin M) :
    (∑ r : Fin q, (if (r : ℕ) = (a : ℕ) then (d r : ℂ) else 0) * f r) =
      if ha : (a : ℕ) < q then (d a : ℂ) * f ⟨a, ha⟩ else 0 := by
  by_cases ha : (a : ℕ) < q
  · rw [Finset.sum_eq_single ⟨(a : ℕ), ha⟩]
    · simp [ha]
    · intro r _ hr
      have hra : (r : ℕ) ≠ (a : ℕ) := fun h => hr (Fin.ext h)
      simp [hra]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [ha]
    · intro r _
      have hra : (r : ℕ) ≠ (a : ℕ) := fun h => ha (h ▸ r.2)
      simp [hra]

/-- Gram-shifted diagonal identity $\mathbf{I}_M + D^{\mathrm{H}} D$ for a rectangular
diagonal matrix $D = \mathrm{rectDiag}\, q\, M\, d$. -/
theorem one_add_conjTranspose_rectDiag_mul_self (q M : ℕ) (d : ℕ → ℝ) :
    (1 : Matrix (Fin M) (Fin M) ℂ) + (rectDiag q M d)ᴴ * rectDiag q M d =
      Matrix.diagonal (fun k : Fin M =>
        ((1 + (if (k : ℕ) < q then d k else 0) ^ 2 : ℝ) : ℂ)) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, rectDiag_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp only [↓reduceIte, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
    congr 1
    have hsum : (∑ x : Fin q,
        star (if (x : ℕ) = (a : ℕ) then (d x : ℂ) else 0) *
          (if (x : ℕ) = (a : ℕ) then (d x : ℂ) else 0)) =
        ∑ x : Fin q, (if (x : ℕ) = (a : ℕ) then (d x : ℂ) else 0) *
          (if (x : ℕ) = (a : ℕ) then (d x : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hsum, sum_rectDiag_mul]
    by_cases ha : (a : ℕ) < q <;> simp [ha, sq]
  · have hab' : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
    simp only [hab, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hra : (r : ℕ) = (a : ℕ)
    · simp [hra, hab']
    · simp [hra]

/-- Directional derivative entries of $\Theta$ at a rectangular diagonal matrix
`rectDiag q M d`. -/
theorem fderiv_thetaMatrix_rectDiag {q M : ℕ} (d : ℕ → ℝ)
    (H : Matrix (Fin q) (Fin M) ℂ) (i : Fin q) (j : Fin M) :
    let dTil : Fin M → ℝ := fun k => if (k : ℕ) < q then d k else 0
    let ρ : Fin M → ℝ := fun k => Real.sqrt (1 + dTil k ^ 2)
    let Hext : Fin M → Fin M → ℂ := fun a b => if ha : (a : ℕ) < q then H ⟨a, ha⟩ b else 0
    (fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → Matrix (Fin q) (Fin M) ℂ)
      (rectDiag q M d) H) i j =
      if hi : (i : ℕ) < M then
        let iM : Fin M := ⟨i, hi⟩
        (((1 + ρ iM * ρ j) / (ρ iM * ρ j * (ρ iM + ρ j)) : ℝ) : ℂ) * H i j -
          (((d i * dTil j) / (ρ iM * ρ j * (ρ iM + ρ j)) : ℝ) : ℂ) * star (Hext j iM)
      else
        (((1 / ρ j : ℝ) : ℂ)) * H i j := by
  intro dTil ρ Hext
  set D := rectDiag q M d
  have hρ_pos : ∀ k : Fin M, 0 < ρ k := fun k => Real.sqrt_pos.2 (by positivity)
  have hρ_sq : ∀ k : Fin M, ρ k ^ 2 = 1 + dTil k ^ 2 := fun k =>
    Real.sq_sqrt (by positivity)
  set P₀ := gramAddSA q M D
  have hP₀ : (P₀ : Matrix (Fin M) (Fin M) ℂ) =
      Matrix.diagonal (fun k => ((ρ k ^ 2 : ℝ) : ℂ)) := by
    rw [coe_gramAddSA, one_add_conjTranspose_rectDiag_mul_self]
    congr 1
    funext k
    rw [hρ_sq k]
  have hP₀mem : P₀ ∈ posDefSA M := gramAddSA_mem_posDefSA D
  let S := matRpowSA M (-(1 / 2 : ℝ))
  have hSdiff : DifferentiableAt ℝ S P₀ :=
    ((contDiffOn_matRpowSA M (-(1 / 2 : ℝ))).differentiableOn (by simp) P₀ hP₀mem).differentiableAt
      ((isOpen_posDefSA M).mem_nhds hP₀mem)
  have hgdiff : DifferentiableAt ℝ (gramAddSA q M) D :=
    (contDiff_gramAddSA q M).differentiable (by simp) D
  have hgram_fderiv : fderiv ℝ (gramAddSA q M) D H = toHermitianCLM M (Dᴴ * H + Hᴴ * D) := by
    obtain ⟨L, hmul, hL⟩ :=
      hasFDerivAt_matrixMul (conjTransposeCLM q M).hasFDerivAt (hasFDerivAt_id D)
    have h2 : HasFDerivAt (gramAddSA q M) ((toHermitianCLM M).comp (0 + L)) D :=
      (toHermitianCLM M).hasFDerivAt.comp D
        ((hasFDerivAt_const (1 : Matrix (Fin M) (Fin M) ℂ) D).add hmul)
    rw [h2.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, zero_apply,
      zero_add]
    congr 1
    simpa [conjTransposeCLM, add_comm] using hL H
  have htheta_fderiv : fderiv ℝ (thetaMatrix : Matrix (Fin q) (Fin M) ℂ →
      Matrix (Fin q) (Fin M) ℂ) D H =
      H * S P₀ + D * fderiv ℝ S P₀ (fderiv ℝ (gramAddSA q M) D H) := by
    have hcomp := hSdiff.hasFDerivAt.comp D hgdiff.hasFDerivAt
    obtain ⟨L, hmul, hL⟩ := hasFDerivAt_matrixMul (hasFDerivAt_id D) hcomp
    have hmul' : HasFDerivAt (thetaMatrix : Matrix (Fin q) (Fin M) ℂ →
        Matrix (Fin q) (Fin M) ℂ) L D := by
      convert hmul using 1
      ext A r c
      simp [thetaMatrix_def, S, matRpowSA, coe_gramAddSA]
    rw [hmul'.fderiv]
    have hLH := hL H
    change L H = D * fderiv ℝ S (gramAddSA q M D) (fderiv ℝ (gramAddSA q M) D H) +
      H * S (gramAddSA q M D) at hLH
    rw [hLH, add_comm]
  have hSP₀ : S P₀ = Matrix.diagonal (fun k => ((ρ k : ℂ))⁻¹) := by
    have hP₀' : P₀ = ⟨Matrix.diagonal (fun j => ((ρ j ^ 2 : ℝ) : ℂ)),
        (Matrix.PosDef.diagonal (fun j =>
          Complex.zero_lt_real.2 (sq_pos_of_pos (hρ_pos j)))).isHermitian⟩ := Subtype.ext hP₀
    rw [hP₀']
    exact diag_rpow_half_inv ρ hρ_pos
  have hHerm_dot : (Dᴴ * H + Hᴴ * D).IsHermitian := by
    simp [Matrix.IsHermitian, add_comm]
  have hdot_ab : ∀ a b : Fin M,
      ((fderiv ℝ (gramAddSA q M) D H : selfAdjoint (Matrix (Fin M) (Fin M) ℂ)) :
        Matrix (Fin M) (Fin M) ℂ) a b =
        (dTil a : ℂ) * Hext a b + (dTil b : ℂ) * star (Hext b a) := by
    intro a b
    rw [hgram_fderiv, coe_toHermitianCLM_of_isHermitian hHerm_dot]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      D, rectDiag_apply]
    have h1 : (∑ x : Fin q,
        star (if (x : ℕ) = (a : ℕ) then (d x : ℂ) else 0) * H x b) =
        ∑ x : Fin q, (if (x : ℕ) = (a : ℕ) then (d x : ℂ) else 0) * H x b := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have h2 : (∑ x : Fin q,
        star (H x a) * (if (x : ℕ) = (b : ℕ) then (d x : ℂ) else 0)) =
        ∑ x : Fin q, (if (x : ℕ) = (b : ℕ) then (d x : ℂ) else 0) * star (H x a) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mul_comm]
    rw [h1, h2, sum_rectDiag_mul, sum_rectDiag_mul]
    congr 1
    · split_ifs with ha <;> simp [dTil, Hext, ha]
    · split_ifs with hb <;> simp [dTil, Hext, hb]
  rw [htheta_fderiv, Matrix.add_apply, hSP₀, Matrix.mul_diagonal]
  split_ifs with hi
  · set iM : Fin M := ⟨i, hi⟩
    have hDDS : (D * fderiv ℝ S P₀ (fderiv ℝ (gramAddSA q M) D H)) i j =
        (d i : ℂ) * fderiv ℝ S P₀ (fderiv ℝ (gramAddSA q M) D H) iM j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single iM]
      · simp [D, rectDiag, iM]
      · intro a _ ha
        have hai : (i : ℕ) ≠ a := fun h => ha (Fin.ext h.symm)
        simp [D, rectDiag, hai]
      · simp
    rw [hDDS, fderiv_matRpowSA_neg_half_diagonal ρ hρ_pos P₀ hP₀ _ iM j, hdot_ab iM j]
    have hiM_sq : ρ iM ^ 2 = 1 + d i ^ 2 := by
      simpa [iM, dTil, i.2] using hρ_sq iM
    have hiM_ext : Hext iM j = H i j := by
      simp [Hext, iM, i.2]
    rw [hiM_ext]
    have hρi_ne : (ρ iM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ_pos iM).ne'
    have hρj_ne : (ρ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ_pos j).ne'
    have hρij_ne : (ρ iM : ℂ) + (ρ j : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos (hρ_pos iM) (hρ_pos j)).ne'
    have hdTil_i : (dTil iM : ℂ) = (d i : ℂ) := by
      simp [dTil, iM, i.2]
    rw [hdTil_i]
    push_cast
    have hsqC : (ρ iM : ℂ) ^ 2 = 1 + (d i : ℂ) ^ 2 := by exact_mod_cast hiM_sq
    field_simp
    linear_combination (H i j) * hsqC
  · have hDDS : (D * fderiv ℝ S P₀ (fderiv ℝ (gramAddSA q M) D H)) i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hia : (i : ℕ) ≠ a := fun h => hi (h ▸ a.2)
      simp [D, rectDiag, hia]
    rw [hDDS, add_zero]
    push_cast
    ring


end Papers.arxiv_2209_04172
