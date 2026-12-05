module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2212_06932.GaudinDefs
public import Papers.arxiv_2212_06932.GaudinSymmetry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_06932.GaussianWick
import Papers.arxiv_2212_06932.ParametricDiff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Gaudin Trace Formulas and Conjugated Eigenvalue `Ω_r`

This module formalizes Lemmas 3.3 (`LemGaudinOnA`) and 3.4 (`LemOmega`) of Daniil Klyuev and
Sanjay Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus Zero*
(`arXiv:2212.06932`).

## Main results

* `gaudinTraceRHS` and `gaudinTraceRHS_literal`: the full-sum trace expression derived in the
  proof of Lemma 3.3 and the literal restricted-index expression written in the statement.
* `lemGaudinOnA_posDef`: Lemma 3.3 proved directly via Gaussian integration under the integral
  sign (`lemExponentIsGood_linear_det_inv_sqrt`) and Wick's theorem on the positive-definite locus.
* `lemGaudinOnA_real_abs_det`: Lemma 3.3 for `y' ↦ |(A y').det| ^ (-1/2)` at every invertible
  real matrix `A y`, proved via Jacobi's determinant formula.
* `lemGaudinOnA_complex_abs_det`: Lemma 3.3 for the complex kernel `y' ↦ (‖(A y').det‖ : ℂ)⁻¹`
  at every invertible complex matrix `A y`, proved via Wirtinger differentiation and Jacobi's
  formula.
* `lemGaudinOnA_literal_counterexample`: explicit `n = 3` Gaiotto matrix counterexample showing
  that restricting the inner sums to `m ≠ r, p ≠ s` or omitting the `(det A)^(-1/2)` factor on
  the right-hand side makes the identity fail.
* `trace_gaiottoD_mul_of_ne`, `trace_gaiottoD_diag`, `trace_gaiottoD_mul_gaiottoD_mul_of_ne`,
  `sum_z_gaiottoD_eq`, and `lemOmega_trace_eq`: exact trace evaluations and the algebraic identity
  `gaudinTraceRHS (gaiottoD x t) y z t B r = 4 * omegaR x y z t B r` over any field.
* `lemOmega_real` and `lemOmega_complex`: analytic Lemma 3.4 over `ℝ` and `ℂ`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2212_06932

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Operator

public section

/-! ## Section 1: Trace Expressions `gaudinTraceRHS` and `gaudinTraceRHS_literal` -/

/-- The trace expression on the right-hand side of Lemma 3.3 (`LemGaudinOnA`), with the full sums
over `m : Fin n` and `p : Fin n` produced in the proof of Eq. `EqGaudinTraces`. -/
def gaudinTraceRHS {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜)
    (y z t : Fin n → 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r, ((y r - y s) / (t r - t s)) *
    ∑ m : Fin n, z m *
      (-(∑ p : Fin n, (y r - y s) * z p *
        ((D r m * B).trace * (D s p * B).trace + 2 * (D r m * B * D s p * B).trace)) -
      2 * ((D r m - D s m) * B).trace)

/-- Unapplied definitional equation for `gaudinTraceRHS`. -/
theorem gaudinTraceRHS_def {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜)
    (y z t : Fin n → 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    gaudinTraceRHS D y z t B r =
      ∑ s ∈ Finset.univ.erase r, ((y r - y s) / (t r - t s)) *
        ∑ m : Fin n, z m *
          (-(∑ p : Fin n, (y r - y s) * z p *
            ((D r m * B).trace * (D s p * B).trace + 2 * (D r m * B * D s p * B).trace)) -
          2 * ((D r m - D s m) * B).trace) := by rfl

/-- The literal restricted-index trace expression written in the statement of Lemma 3.3,
restricting the inner sums to `m ≠ r` and `p ≠ s`. -/
def gaudinTraceRHS_literal {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜)
    (y z t : Fin n → 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r, ((y r - y s) / (t r - t s)) *
    ∑ m ∈ Finset.univ.erase r, z m *
      (-(∑ p ∈ Finset.univ.erase s, (y r - y s) * z p *
        ((D r m * B).trace * (D s p * B).trace + 2 * (D r m * B * D s p * B).trace)) -
      2 * ((D r m - D s m) * B).trace)

/-- Unapplied definitional equation for `gaudinTraceRHS_literal`. -/
theorem gaudinTraceRHS_literal_def {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜)
    (y z t : Fin n → 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    gaudinTraceRHS_literal D y z t B r =
      ∑ s ∈ Finset.univ.erase r, ((y r - y s) / (t r - t s)) *
        ∑ m ∈ Finset.univ.erase r, z m *
          (-(∑ p ∈ Finset.univ.erase s, (y r - y s) * z p *
            ((D r m * B).trace * (D s p * B).trace + 2 * (D r m * B * D s p * B).trace)) -
          2 * ((D r m - D s m) * B).trace) := by rfl

end

/-! ## Private Shared Algebraic & Calculus Helpers -/

private theorem gaudinTraceRHS_eq_sum_M {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜)
    (y z t : Fin n → 𝕜) (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    let M : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun k ↦ ∑ m : Fin n, z m • D k m
    gaudinTraceRHS D y z t B r =
      ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        (-(y r - y s) ^ 2 *
          ((M r * B).trace * (M s * B).trace + 2 * (M r * B * M s * B).trace) -
        2 * (y r - y s) * ((M r * B).trace - (M s * B).trace)) := by
  intro M
  rw [gaudinTraceRHS_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have htrM (k : Fin n) : (M k * B).trace = ∑ m : Fin n, z m * (D k m * B).trace := by
    simp [M, Finset.sum_mul, smul_eq_mul]
  have htrMM : (M r * B * M s * B).trace =
      ∑ m : Fin n, ∑ p : Fin n, (z m * z p) * (D r m * B * D s p * B).trace := by
    have hexp : M r * B * M s * B =
        ∑ m : Fin n, ∑ p : Fin n, (z m * z p) • (D r m * B * D s p * B) := by
      simp only [M, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm (z p) (z m)]
    rw [hexp, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.trace_smul, smul_eq_mul]
  have htr_prod : (M r * B).trace * (M s * B).trace =
      ∑ m : Fin n, ∑ p : Fin n, (z m * z p) * ((D r m * B).trace * (D s p * B).trace) := by
    rw [htrM r, htrM s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hinner :
      (∑ m : Fin n, z m *
        (-(∑ p : Fin n, (y r - y s) * z p *
          ((D r m * B).trace * (D s p * B).trace + 2 * (D r m * B * D s p * B).trace)) -
        2 * ((D r m - D s m) * B).trace)) =
      -(y r - y s) *
        ((M r * B).trace * (M s * B).trace + 2 * (M r * B * M s * B).trace) -
      2 * ((M r * B).trace - (M s * B).trace) := by
    simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · rw [neg_mul, neg_inj, htr_prod, htrMM, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    · rw [htrM r, htrM s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.sub_mul, Matrix.trace_sub]
      ring
  rw [hinner, div_eq_mul_inv]
  ring

private theorem bilinear_eq_linearMatrixFamily {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜) (y z : Fin n → 𝕜) :
    (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m) =
      ∑ k : Fin n, y k • ∑ m : Fin n, z m • D k m := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul]

private theorem hasFDerivAt_matrix_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hdet : A.det ≠ 0) :
    HasFDerivAt (Inv.inv : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
      (-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix (Fin n) (Fin n) 𝕜) A⁻¹ A⁻¹) A := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, rfl⟩ := hunit
  have hinv_eq : (Inv.inv : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  rw [hinv_eq, Ring.inverse_unit]
  exact hasFDerivAt_ringInverse (𝕜 := 𝕜) u

private theorem hasFDerivAt_of_linear_bound {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : 𝕜) x, f (c • x) = c • f x)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : E) :
    ∃ L : E →L[𝕜] F, HasFDerivAt f L x ∧ ∀ v, L v = f v := by
  let L : E →L[𝕜] F := LinearMap.mkContinuous
    { toFun := f, map_add' := hadd, map_smul' := hsmul } C hC
  exact ⟨L, L.hasFDerivAt, fun _ ↦ rfl⟩

private theorem hasFDerivAt_linearMatrix {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) 𝕜) (y : Fin n → 𝕜) :
    ∃ L : (Fin n → 𝕜) →L[𝕜] Matrix (Fin n) (Fin n) 𝕜,
      HasFDerivAt (fun w : Fin n → 𝕜 ↦ ∑ k : Fin n, w k • M k) L y ∧
        ∀ v : Fin n → 𝕜, L v = ∑ k : Fin n, v k • M k :=
  hasFDerivAt_of_linear_bound (fun w : Fin n → 𝕜 ↦ ∑ k : Fin n, w k • M k)
    (fun x z ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib])
    (fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul])
    (∑ k : Fin n, ‖M k‖)
    (fun w ↦ calc
      ‖∑ k : Fin n, w k • M k‖ ≤ ∑ k : Fin n, ‖w k • M k‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, ‖w k‖ * ‖M k‖ :=
            Finset.sum_congr rfl fun k _ ↦ norm_smul (w k) (M k)
      _ ≤ ∑ k : Fin n, ‖w‖ * ‖M k‖ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (norm_le_pi_norm w k) (norm_nonneg _)
      _ = (∑ k : Fin n, ‖M k‖) * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]) y

private theorem hasFDerivAt_trace_matrix {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ L : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] 𝕜,
      HasFDerivAt (Matrix.trace : Matrix (Fin n) (Fin n) 𝕜 → 𝕜) L A ∧
        ∀ H : Matrix (Fin n) (Fin n) 𝕜, L H = H.trace := by
  let f : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c X ↦ by simp }
  exact ⟨f.toContinuousLinearMap, f.toContinuousLinearMap.hasFDerivAt, fun _ ↦ rfl⟩

private theorem single_sum_smul_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    ∑ k : Fin n, (Pi.single r (1 : 𝕜) : Fin n → 𝕜) k • M k = M r := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkr; simp [Pi.single_eq_of_ne hkr]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

private theorem fderiv_det_linearMatrix {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) 𝕜)
    {y : Fin n → 𝕜} (hdet : (∑ k : Fin n, y k • M k).det ≠ 0) :
    DifferentiableAt 𝕜 (fun w : Fin n → 𝕜 ↦ (∑ k : Fin n, w k • M k).det) y ∧
      ∀ k : Fin n,
        fderiv 𝕜 (fun w : Fin n → 𝕜 ↦ (∑ j : Fin n, w j • M j).det) y (Pi.single k 1) =
          (∑ j : Fin n, y j • M j).det * (M k * (∑ j : Fin n, y j • M j)⁻¹).trace := by
  obtain ⟨LA, hLA, hLA_apply⟩ := hasFDerivAt_linearMatrix M y
  have hcomp : HasFDerivAt (fun w : Fin n → 𝕜 ↦ (∑ j : Fin n, w j • M j).det)
      ((fderiv 𝕜 Matrix.det (∑ j : Fin n, y j • M j)).comp LA) y :=
    (Matrix.differentiable_det (∑ j : Fin n, y j • M j)).hasFDerivAt.comp y hLA
  refine ⟨hcomp.differentiableAt, fun k ↦ ?_⟩
  rw [hcomp.fderiv]
  change (fderiv 𝕜 Matrix.det (∑ j : Fin n, y j • M j)) (LA (Pi.single k 1)) = _
  rw [hLA_apply, single_sum_smul_eq,
    Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr hdet) (M k),
    Matrix.trace_mul_comm _ (M k)]

private theorem fderiv_trace_mul_inv_linearMatrix {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) 𝕜)
    {y : Fin n → 𝕜} (hdet : (∑ k : Fin n, y k • M k).det ≠ 0) (s : Fin n) :
    DifferentiableAt 𝕜 (fun w : Fin n → 𝕜 ↦ (M s * (∑ k : Fin n, w k • M k)⁻¹).trace) y ∧
      ∀ r : Fin n,
        fderiv 𝕜 (fun w : Fin n → 𝕜 ↦ (M s * (∑ j : Fin n, w j • M j)⁻¹).trace) y
            (Pi.single r 1) =
          -(M r * (∑ j : Fin n, y j • M j)⁻¹ * M s * (∑ j : Fin n, y j • M j)⁻¹).trace := by
  let A : (Fin n → 𝕜) → Matrix (Fin n) (Fin n) 𝕜 := fun w ↦ ∑ k : Fin n, w k • M k
  obtain ⟨LA, hLA, hLA_apply⟩ := hasFDerivAt_linearMatrix M y
  have hinv_comp := (hasFDerivAt_matrix_inv hdet).comp y hLA
  have hmul_comp := (ContinuousLinearMap.mul 𝕜 (Matrix (Fin n) (Fin n) 𝕜) (M s)).hasFDerivAt.comp
    y hinv_comp
  obtain ⟨Ltr, hLtr, hLtr_apply⟩ := hasFDerivAt_trace_matrix (M s * (A y)⁻¹)
  have htr_comp := hLtr.comp y hmul_comp
  have htr_fun :
      (Matrix.trace ∘ ⇑(ContinuousLinearMap.mul 𝕜 (Matrix (Fin n) (Fin n) 𝕜) (M s)) ∘
        Inv.inv ∘ fun w : Fin n → 𝕜 ↦ ∑ k : Fin n, w k • M k) =
      fun w : Fin n → 𝕜 ↦ (M s * (∑ k : Fin n, w k • M k)⁻¹).trace := rfl
  rw [htr_fun] at htr_comp
  refine ⟨htr_comp.differentiableAt, fun r ↦ ?_⟩
  rw [htr_comp.fderiv]
  change Ltr (M s * (-((A y)⁻¹ * LA (Pi.single r 1) * (A y)⁻¹))) = _
  rw [hLtr_apply, hLA_apply, single_sum_smul_eq, Matrix.mul_neg, Matrix.trace_neg]
  congr 1
  have hcyc := Matrix.trace_mul_comm (M s * (A y)⁻¹) (M r * (A y)⁻¹)
  simpa [Matrix.mul_assoc] using hcyc

private theorem hasDerivAt_abs_rpow_neg_half {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * |x| ^ (-(1 / 2 : ℝ)) * x⁻¹) x := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
    have h1 : HasDerivAt (fun u : ℝ ↦ (-u) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ) * (-x) ^ (-(1 / 2 : ℝ) - 1)) * (-1)) x := by
      have hr := Real.hasDerivAt_rpow_const (x := -x) (p := -(1 / 2 : ℝ)) (Or.inl hneg_pos.ne')
      exact hr.comp x (hasDerivAt_id x).neg
    have hev : (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) =ᶠ[nhds x] fun u ↦ (-u) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [gt_mem_nhds hx_neg] with u hu
      rw [abs_of_neg hu]
    have hval : (-(1 / 2 : ℝ) * (-x) ^ (-(1 / 2 : ℝ) - 1)) * (-1) =
        -(1 / 2 : ℝ) * |x| ^ (-(1 / 2 : ℝ)) * x⁻¹ := by
      rw [Real.rpow_sub hneg_pos, Real.rpow_one, abs_of_neg hx_neg]
      field_simp [hx]
    exact hval ▸ h1.congr_of_eventuallyEq hev
  · have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')
    have hev : (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) =ᶠ[nhds x] fun u ↦ u ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [lt_mem_nhds hx_pos] with u hu
      rw [abs_of_pos hu]
    have hval : -(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1) =
        -(1 / 2 : ℝ) * |x| ^ (-(1 / 2 : ℝ)) * x⁻¹ := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one, abs_of_pos hx_pos]
      field_simp [hx]
    exact hval ▸ h1.congr_of_eventuallyEq hev

private theorem hasFDerivAt_inv_norm_complex {w₀ : ℂ} (hw : w₀ ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ((‖w‖ : ℝ) : ℂ)⁻¹)
      (Complex.ofRealCLM.comp
        ((-(‖w₀‖⁻¹ * (‖w₀‖ ^ 2)⁻¹)) • (w₀.re • Complex.reCLM + w₀.im • Complex.imCLM))) w₀ := by
  have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw
  have hsq_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hnorm_sq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w ↦ w.re ^ 2 + w.im ^ 2 := by
    ext w
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hfd_sq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM) w₀ := by
    rw [hnorm_sq]
    have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * w₀.re) • Complex.reCLM) w₀ := by
      have h := (hasDerivAt_pow 2 w₀.re).comp_hasFDerivAt w₀ Complex.reCLM.hasFDerivAt
      simpa [Function.comp_def, pow_one, mul_assoc] using h
    have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * w₀.im) • Complex.imCLM) w₀ := by
      have h := (hasDerivAt_pow 2 w₀.im).comp_hasFDerivAt w₀ Complex.imCLM.hasFDerivAt
      simpa [Function.comp_def, pow_one, mul_assoc] using h
    exact hre.add him
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1)) (‖w₀‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hsq_pos.ne')
  have hcomp_real : HasFDerivAt (fun w : ℂ ↦ (‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * (‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1)) •
        ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM)) w₀ := by
    simpa [Function.comp_def] using hrpow.comp_hasFDerivAt w₀ hfd_sq
  have hreal_eq : (fun w : ℂ ↦ (‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))) = fun w : ℂ ↦ ‖w‖⁻¹ := by
    ext w
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
    norm_num
    rw [Real.rpow_neg_one]
  have hderiv_eq : (-(1 / 2 : ℝ) * (‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1)) •
        ((2 * w₀.re) • Complex.reCLM + (2 * w₀.im) • Complex.imCLM) =
      (-(‖w₀‖⁻¹ * (‖w₀‖ ^ 2)⁻¹)) • (w₀.re • Complex.reCLM + w₀.im • Complex.imCLM) := by
    have hpow : (‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = ‖w₀‖⁻¹ * (‖w₀‖ ^ 2)⁻¹ := by
      rw [Real.rpow_sub hsq_pos, Real.rpow_one, div_eq_mul_inv]
      congr 1
      rw [← Real.rpow_natCast ‖w₀‖ 2, ← Real.rpow_mul (norm_nonneg w₀)]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hpow]
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [hreal_eq, hderiv_eq] at hcomp_real
  have hfull := Complex.ofRealCLM.hasFDerivAt.comp w₀ hcomp_real
  refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [Complex.ofRealCLM_apply]

private theorem wirtingerDeriv_inv_norm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : DifferentiableAt ℂ g y) (hgy : g y ≠ 0) (v : E) :
    DifferentiableAt ℝ (fun y' ↦ ((‖g y'‖ : ℝ) : ℂ)⁻¹) y ∧
      TauCeti.wirtingerDeriv (fun y' ↦ ((‖g y'‖ : ℝ) : ℂ)⁻¹) y v =
        -(1 / 2 : ℂ) * ((‖g y‖ : ℝ) : ℂ)⁻¹ * (g y)⁻¹ * fderiv ℂ g y v := by
  have hg_real : HasFDerivAt g ((fderiv ℂ g y).restrictScalars ℝ) y :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y' ↦ ((‖g y'‖ : ℝ) : ℂ)⁻¹)
      ((Complex.ofRealCLM.comp
        ((-(‖g y‖⁻¹ * (‖g y‖ ^ 2)⁻¹)) •
          ((g y).re • Complex.reCLM + (g y).im • Complex.imCLM))).comp
        ((fderiv ℂ g y).restrictScalars ℝ)) y :=
    (hasFDerivAt_inv_norm_complex hgy).comp y hg_real
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [TauCeti.wirtingerDeriv_apply, hcomp.fderiv]
  set w₀ : ℂ := g y
  set u : ℂ := fderiv ℂ g y v
  have hIv : (fderiv ℂ g y).restrictScalars ℝ (Complex.I • v) = Complex.I * u := by
    simp [u, map_smul, smul_eq_mul]
  have hnorm_sq_ne : ((‖w₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hgy)).ne'
  have hmul_conj : w₀ * conj w₀ = ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinv_eq : w₀⁻¹ = conj w₀ * (((‖w₀‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    apply mul_left_cancel₀ hgy
    rw [mul_inv_cancel₀ hgy, ← mul_assoc, hmul_conj, mul_inv_cancel₀ hnorm_sq_ne]
  have hlin : ((((w₀.re * u.re + w₀.im * u.im : ℝ) : ℂ)) -
      Complex.I * (((w₀.re * (Complex.I * u).re + w₀.im * (Complex.I * u).im : ℝ) : ℂ))) =
      conj w₀ * u := by
    apply Complex.ext <;> simp; ring
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_restrictScalars', hIv,
    smul_eq_mul]
  change (2 : ℂ)⁻¹ * ((((-(‖w₀‖⁻¹ * (‖w₀‖ ^ 2)⁻¹) * (w₀.re * u.re + w₀.im * u.im) : ℝ) : ℂ)) -
      Complex.I * (((-(‖w₀‖⁻¹ * (‖w₀‖ ^ 2)⁻¹) *
        (w₀.re * (Complex.I * u).re + w₀.im * (Complex.I * u).im) : ℝ) : ℂ))) =
    -(1 / 2 : ℂ) * ((‖w₀‖ : ℝ) : ℂ)⁻¹ * w₀⁻¹ * u
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  have hfactor : ∀ (c a b : ℂ), c * a - Complex.I * (c * b) = c * (a - Complex.I * b) := by
    intro c a b; ring
  rw [hfactor, hlin, hinv_eq]
  push_cast
  ring

public section

/-! ## Section 2: Lemma 3.3 (`LemGaudinOnA`) — Three Faithful Formulations -/

/-- **Lemma 3.3 (`LemGaudinOnA`), Version A (Gaussian integration and Wick's theorem)**:
for symmetric matrices `D k m` and `A(y') = ∑ k, ∑ m, (y' k * z m) • D k m` positive-definite at
`y`, differentiating under the Gaussian integral sign (`lemExponentIsGood_linear_det_inv_sqrt`)
and applying Wick's theorem (`gaussian_quadForm_integral`,
`gaussian_quadForm_mul_integral_of_isSymm`) yields
`4 * G_r^y ((det A)^(-1/2)) = (det A)^(-1/2) * gaudinTraceRHS D y z t A⁻¹ r`. -/
theorem lemGaudinOnA_posDef {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hD_symm : ∀ k m, (D k m).IsSymm)
    (y z t : Fin n → ℝ)
    (hpos : (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m).PosDef)
    (r : Fin n) :
    4 * realGaudinOpNoConst t r
        (fun y' ↦ (∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • D k m).det ^ (-(1 / 2 : ℝ))) y =
      (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m).det ^ (-(1 / 2 : ℝ)) *
        gaudinTraceRHS D y z t (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m)⁻¹ r := by
  let M : Fin n → Matrix (Fin n) (Fin n) ℝ := fun k ↦ ∑ m : Fin n, z m • D k m
  have hA_eq : ∀ y' : Fin n → ℝ,
      (∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • D k m) = linearMatrixFamily M y' := fun y' ↦ by
    rw [bilinear_eq_linearMatrixFamily, linearMatrixFamily_def]
  have hM_symm : ∀ k : Fin n, (M k).IsSymm := fun k ↦ by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(hD_symm k m).apply i j]
  have hpos' : (linearMatrixFamily M y).PosDef := hA_eq y ▸ hpos
  obtain ⟨_, hiter, _⟩ := lemExponentIsGood_linear_det_inv_sqrt hM_symm hpos'
  have hquad : ∀ (y' : Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n)),
      -(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M y').toEuclideanLin u⟫_ℝ =
        ∑ k : Fin n, (-(1 / 2 : ℝ) * ⟪u, (M k).toEuclideanLin u⟫_ℝ) * y' k := by
    intro y' u
    have hlin : (linearMatrixFamily M y').toEuclideanLin u =
        ∑ k : Fin n, y' k • (M k).toEuclideanLin u := by
      ext i
      simp [linearMatrixFamily_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum]
    rw [hlin, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right]
    ring
  let QCLM : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) →L[ℝ] ℝ := fun u ↦
    ∑ k : Fin n, (-(1 / 2 : ℝ) * ⟪u, (M k).toEuclideanLin u⟫_ℝ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hQ_eq : ∀ (u : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ),
      -(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ = QCLM u w := by
    intro u w
    rw [hquad w u]
    simp [QCLM, sum_apply, smul_apply, smul_eq_mul]
  have hQ_fderiv : ∀ (u : EuclideanSpace ℝ (Fin n)) (y' : Fin n → ℝ),
      HasFDerivAt (fun w : Fin n → ℝ ↦
          -(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ)
        (QCLM u) y' := fun u y' ↦ by
    have hfun : (fun w : Fin n → ℝ ↦
        -(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ) = QCLM u :=
      funext (hQ_eq u)
    rw [hfun]
    exact (QCLM u).hasFDerivAt
  have hQ_partial : ∀ (u : EuclideanSpace ℝ (Fin n)) (k : Fin n),
      QCLM u (Pi.single k 1) = -(1 / 2 : ℝ) * ⟪u, (M k).toEuclideanLin u⟫_ℝ := by
    intro u k
    simp only [QCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hexp_d1 : ∀ (k : Fin n) (u : EuclideanSpace ℝ (Fin n)) (y' : Fin n → ℝ),
      iteratedPartial [k] (fun w ↦ Real.exp
          (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ)) y' =
        -(1 / 2 : ℝ) * ⟪u, (M k).toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M y').toEuclideanLin u⟫_ℝ) := by
    intro k u y'
    rw [iteratedPartial_cons, iteratedPartial_nil_def, (hQ_fderiv u y').exp.fderiv]
    simp only [smul_apply, smul_eq_mul, hQ_partial u k]
    ring
  have hexp_d2 : ∀ (k l : Fin n) (u : EuclideanSpace ℝ (Fin n)),
      iteratedPartial [k, l] (fun w ↦ Real.exp
          (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ)) y =
        (1 / 4 : ℝ) * (⟪u, (M k).toEuclideanLin u⟫_ℝ * ⟪u, (M l).toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M y).toEuclideanLin u⟫_ℝ)) := by
    intro k l u
    rw [iteratedPartial_cons]
    have hfun : iteratedPartial [l] (fun w ↦ Real.exp
          (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ)) =
        fun w ↦ (-(1 / 2 : ℝ) * ⟪u, (M l).toEuclideanLin u⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ) :=
      funext fun w ↦ hexp_d1 l u w
    have hfd : HasFDerivAt
        (fun w ↦ (-(1 / 2 : ℝ) * ⟪u, (M l).toEuclideanLin u⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M w).toEuclideanLin u⟫_ℝ))
        ((-(1 / 2 : ℝ) * ⟪u, (M l).toEuclideanLin u⟫_ℝ) •
          (Real.exp (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily M y).toEuclideanLin u⟫_ℝ) •
            QCLM u)) y :=
      (hQ_fderiv u y).exp.const_mul (-(1 / 2 : ℝ) * ⟪u, (M l).toEuclideanLin u⟫_ℝ)
    rw [hfun, hfd.fderiv]
    simp only [smul_apply, smul_eq_mul, hQ_partial u k]
    ring
  have hd1 : ∀ k : Fin n,
      realPartial k (fun y' ↦ (linearMatrixFamily M y').det ^ (-(1 / 2 : ℝ))) y =
        -(1 / 2 : ℝ) * (M k * (linearMatrixFamily M y)⁻¹).trace *
          (linearMatrixFamily M y).det ^ (-(1 / 2 : ℝ)) := by
    intro k
    have h1 : realPartial k (fun y' ↦ (linearMatrixFamily M y').det ^ (-(1 / 2 : ℝ))) y =
        iteratedPartial [k] (fun y' ↦ (linearMatrixFamily M y').det ^ (-(1 / 2 : ℝ))) y := by
      rw [realPartial_apply, iteratedPartial_cons, iteratedPartial_nil_def]
    rw [h1, hiter [k]]
    simp_rw [hexp_d1 k, mul_assoc, MeasureTheory.integral_const_mul]
    have hwick := gaussian_quadForm_integral hpos' (M k)
    linear_combination -(1 / 2 : ℝ) * hwick
  have hd2 : ∀ s : Fin n,
      realPartial r (realPartial s (fun y' ↦ (linearMatrixFamily M y').det ^ (-(1 / 2 : ℝ)))) y =
        (1 / 4 : ℝ) * ((M r * (linearMatrixFamily M y)⁻¹).trace *
            (M s * (linearMatrixFamily M y)⁻¹).trace +
          2 * (M r * (linearMatrixFamily M y)⁻¹ * M s * (linearMatrixFamily M y)⁻¹).trace) *
          (linearMatrixFamily M y).det ^ (-(1 / 2 : ℝ)) := by
    intro s
    have h2 : realPartial r (realPartial s (fun y' ↦
          (linearMatrixFamily M y').det ^ (-(1 / 2 : ℝ)))) y =
        iteratedPartial [r, s] (fun y' ↦ (linearMatrixFamily M y').det ^ (-(1 / 2 : ℝ))) y := by
      rw [realPartial_apply, iteratedPartial_cons]
      congr 2
      ext y'
      rw [realPartial_apply, iteratedPartial_cons, iteratedPartial_nil_def]
    rw [h2, hiter [r, s]]
    simp_rw [hexp_d2 r s, MeasureTheory.integral_const_mul]
    have hwick := gaussian_quadForm_mul_integral_of_isSymm hpos' (M r) (hM_symm s)
    linear_combination (1 / 4 : ℝ) * hwick
  simp_rw [hA_eq]
  rw [realGaudinOpNoConst_apply, gaudinTraceRHS_eq_sum_M, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hd2 s, hd1 r, hd1 s]
  ring

/-- **Lemma 3.3 (`LemGaudinOnA`), Version B (Jacobi's formula on all invertible real matrices)**:
for arbitrary real matrices `D k m` and `A(y') = ∑ k, ∑ m, (y' k * z m) • D k m` with
`det (A y) ≠ 0`,
`4 * G_r^y (|det A|^(-1/2)) = |det A|^(-1/2) * gaudinTraceRHS D y z t A⁻¹ r`. -/
theorem lemGaudinOnA_real_abs_det {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y z t : Fin n → ℝ)
    (hdet : (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m).det ≠ 0)
    (r : Fin n) :
    4 * realGaudinOpNoConst t r
        (fun y' ↦ |(∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • D k m).det| ^ (-(1 / 2 : ℝ))) y =
      |(∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m).det| ^ (-(1 / 2 : ℝ)) *
        gaudinTraceRHS D y z t (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m)⁻¹ r := by
  let M : Fin n → Matrix (Fin n) (Fin n) ℝ := fun k ↦ ∑ m : Fin n, z m • D k m
  let A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y' ↦ ∑ k : Fin n, y' k • M k
  have hA_eq : ∀ y' : Fin n → ℝ,
      (∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • D k m) = A y' := fun y' ↦
    bilinear_eq_linearMatrixFamily D y' z
  have hdet' : (A y).det ≠ 0 := hA_eq y ▸ hdet
  let f : (Fin n → ℝ) → ℝ := fun y' ↦ |(A y').det| ^ (-(1 / 2 : ℝ))
  have hf_diff_and_d1 : ∀ y' : Fin n → ℝ, (A y').det ≠ 0 →
      DifferentiableAt ℝ f y' ∧
        ∀ k : Fin n, realPartial k f y' =
          -(1 / 2 : ℝ) * f y' * (M k * (A y')⁻¹).trace := by
    intro y' hy'
    obtain ⟨hdet_diff, hdet_d1⟩ := fderiv_det_linearMatrix M hy'
    have hf_fd := (hasDerivAt_abs_rpow_neg_half hy').comp_hasFDerivAt y' hdet_diff.hasFDerivAt
    have hfeq : ((fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) ∘ fun w : Fin n → ℝ ↦ (A w).det) = f := rfl
    rw [hfeq] at hf_fd
    refine ⟨hf_fd.differentiableAt, fun k ↦ ?_⟩
    rw [realPartial_apply, hf_fd.fderiv, smul_apply, smul_eq_mul, hdet_d1 k]
    have hcancel : (A y').det⁻¹ * (A y').det = 1 := inv_mul_cancel₀ hy'
    calc
      (-(1 / 2 : ℝ) * f y' * (A y').det⁻¹) * ((A y').det * (M k * (A y')⁻¹).trace)
          = -(1 / 2 : ℝ) * f y' * ((A y').det⁻¹ * (A y').det) * (M k * (A y')⁻¹).trace := by ring
      _ = -(1 / 2 : ℝ) * f y' * (M k * (A y')⁻¹).trace := by rw [hcancel]; ring
  have hopen : ∀ᶠ y' in nhds y, (A y').det ≠ 0 :=
    (fderiv_det_linearMatrix M hdet').1.continuousAt.eventually_ne hdet'
  have hd2 : ∀ s : Fin n,
      realPartial r (realPartial s f) y =
        (1 / 4 : ℝ) * f y *
          ((M r * (A y)⁻¹).trace * (M s * (A y)⁻¹).trace +
            2 * (M r * (A y)⁻¹ * M s * (A y)⁻¹).trace) := by
    intro s
    have hev : realPartial s f =ᶠ[nhds y]
        fun y' ↦ -(1 / 2 : ℝ) * (f y' * (M s * (A y')⁻¹).trace) := by
      filter_upwards [hopen] with y' hy'
      rw [(hf_diff_and_d1 y' hy').2 s]
      ring
    obtain ⟨htr_diff, htr_d1⟩ := fderiv_trace_mul_inv_linearMatrix M hdet' s
    have hprod_diff : DifferentiableAt ℝ (fun y' ↦ f y' * (M s * (A y')⁻¹).trace) y :=
      (hf_diff_and_d1 y hdet').1.fun_mul htr_diff
    rw [realPartial_congr_of_eventuallyEq r hev,
      realPartial_smul r (-(1 / 2 : ℝ)) hprod_diff,
      realPartial_mul r (hf_diff_and_d1 y hdet').1 htr_diff,
      (hf_diff_and_d1 y hdet').2 r, realPartial_apply, htr_d1 r]
    ring
  simp_rw [hA_eq]
  rw [realGaudinOpNoConst_apply, gaudinTraceRHS_eq_sum_M, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change 4 * ((t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
      (y r - y s) * (realPartial r f y - realPartial s f y))) = _
  rw [hd2 s, (hf_diff_and_d1 y hdet').2 r, (hf_diff_and_d1 y hdet').2 s]
  ring

/-- **Lemma 3.3 (`LemGaudinOnA`), Version C (complex kernel via Wirtinger derivatives)**:
for arbitrary complex matrices `D k m` and `A(y') = ∑ k, ∑ m, (y' k * z m) • D k m` with
`det (A y) ≠ 0`, the holomorphic Gaudin operator acting on `K(y') = (‖det A(y')‖ : ℂ)⁻¹` satisfies
`4 * holoGaudinOpNoConst t r K y = K y * gaudinTraceRHS D y z t (A y)⁻¹ r`. -/
theorem lemGaudinOnA_complex_abs_det {n : ℕ}
    (D : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ)
    (y z t : Fin n → ℂ)
    (hdet : (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m).det ≠ 0)
    (r : Fin n) :
    4 * holoGaudinOpNoConst t r
        (fun y' ↦ ((‖(∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • D k m).det‖ : ℝ) : ℂ)⁻¹) y =
      ((‖(∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m).det‖ : ℝ) : ℂ)⁻¹ *
        gaudinTraceRHS D y z t (∑ k : Fin n, ∑ m : Fin n, (y k * z m) • D k m)⁻¹ r := by
  let M : Fin n → Matrix (Fin n) (Fin n) ℂ := fun k ↦ ∑ m : Fin n, z m • D k m
  let A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun y' ↦ ∑ k : Fin n, y' k • M k
  have hA_eq : ∀ y' : Fin n → ℂ,
      (∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • D k m) = A y' := fun y' ↦
    bilinear_eq_linearMatrixFamily D y' z
  have hdet' : (A y).det ≠ 0 := hA_eq y ▸ hdet
  let g : (Fin n → ℂ) → ℂ := fun y' ↦ (A y').det
  let K : (Fin n → ℂ) → ℂ := fun y' ↦ ((‖g y'‖ : ℝ) : ℂ)⁻¹
  have hK_diff_and_d1 : ∀ y' : Fin n → ℂ, g y' ≠ 0 →
      DifferentiableAt ℝ K y' ∧
        ∀ k : Fin n, holoPartial k K y' =
          -(1 / 2 : ℂ) * K y' * (M k * (A y')⁻¹).trace := by
    intro y' hy'
    obtain ⟨hg_diff, hg_d1⟩ := fderiv_det_linearMatrix M hy'
    have hw := fun k ↦ wirtingerDeriv_inv_norm_comp hg_diff hy' (Pi.single k 1)
    refine ⟨(hw r).1, fun k ↦ ?_⟩
    rw [holoPartial_apply, (hw k).2, hg_d1 k]
    change -(1 / 2 : ℂ) * K y' * (g y')⁻¹ * (g y' * (M k * (A y')⁻¹).trace) = _
    have hcancel : (g y')⁻¹ * g y' = 1 := inv_mul_cancel₀ hy'
    calc
      -(1 / 2 : ℂ) * K y' * (g y')⁻¹ * (g y' * (M k * (A y')⁻¹).trace)
          = -(1 / 2 : ℂ) * K y' * ((g y')⁻¹ * g y') * (M k * (A y')⁻¹).trace := by ring
      _ = -(1 / 2 : ℂ) * K y' * (M k * (A y')⁻¹).trace := by rw [hcancel]; ring
  have hopen : ∀ᶠ y' in nhds y, g y' ≠ 0 :=
    (fderiv_det_linearMatrix M hdet').1.continuousAt.eventually_ne hdet'
  have hd2 : ∀ s : Fin n,
      holoPartial r (holoPartial s K) y =
        (1 / 4 : ℂ) * K y *
          ((M r * (A y)⁻¹).trace * (M s * (A y)⁻¹).trace +
            2 * (M r * (A y)⁻¹ * M s * (A y)⁻¹).trace) := by
    intro s
    have hev : holoPartial s K =ᶠ[nhds y]
        fun y' ↦ -(1 / 2 : ℂ) * (K y' * (M s * (A y')⁻¹).trace) := by
      filter_upwards [hopen] with y' hy'
      rw [(hK_diff_and_d1 y' hy').2 s]
      ring
    obtain ⟨htr_diff, htr_d1⟩ := fderiv_trace_mul_inv_linearMatrix M hdet' s
    have htr_diffR : DifferentiableAt ℝ (fun y' ↦ (M s * (A y')⁻¹).trace) y :=
      htr_diff.restrictScalars ℝ
    have hprod_diff : DifferentiableAt ℝ (fun y' ↦ K y' * (M s * (A y')⁻¹).trace) y :=
      (hK_diff_and_d1 y hdet').1.fun_mul htr_diffR
    rw [holoPartial_congr_of_eventuallyEq r hev,
      holoPartial_const_mul r (-(1 / 2 : ℂ)) hprod_diff,
      holoPartial_mul r (hK_diff_and_d1 y hdet').1 htr_diffR,
      (hK_diff_and_d1 y hdet').2 r, holoPartial_eq_fderiv r htr_diff, htr_d1 r]
    ring
  simp_rw [hA_eq]
  rw [holoGaudinOpNoConst_apply, gaudinTraceRHS_eq_sum_M, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change 4 * ((t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s K) y +
      (y r - y s) * (holoPartial r K y - holoPartial s K y))) = _
  rw [hd2 s, (hK_diff_and_d1 y hdet').2 r, (hK_diff_and_d1 y hdet').2 s]
  ring

/-! ## Section 3: Lemma 3.4 (`LemOmega`) — Trace Evaluations and Analytic Consequences -/

/-- For `s ≠ p` and symmetric `B`, `Tr(D_{sp} B) = -2 ((x_s - x_p) / (t_s - t_p)) B_{sp}`. -/
theorem trace_gaiottoD_mul_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (x t : Fin n → 𝕜) {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsSymm)
    {s p : Fin n} (hsp : s ≠ p) :
    (gaiottoD x t s p * B).trace = -2 * ((x s - x p) / (t s - t p)) * B s p := by
  have hsingle (a b : Fin n) : (Matrix.single a b (1 : 𝕜) * B).trace = B b a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [Ne.symm hjb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hia]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [gaiottoD_of_ne x t hsp, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.trace_add, hsingle s p, hsingle p s, hB.apply p s, smul_eq_mul]
  ring

/-- For symmetric `B`, `Tr(D_{ss} B) = 2 ∑_{p ≠ s} ((x_s - x_p) / (t_s - t_p)) B_{sp}`. -/
theorem trace_gaiottoD_diag {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (x t : Fin n → 𝕜) {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsSymm) (s : Fin n) :
    (gaiottoD x t s s * B).trace =
      2 * ∑ p ∈ Finset.univ.erase s, ((x s - x p) / (t s - t p)) * B s p := by
  rw [gaiottoD_diag_eq_neg_sum, Matrix.neg_mul, Matrix.trace_neg, Finset.sum_mul, Matrix.trace_sum,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [trace_gaiottoD_mul_of_ne x t hB (Finset.ne_of_mem_erase hp).symm]
  ring

/-- For `r ≠ m`, `s ≠ p`, and symmetric `B`,
`Tr(D_{rm} B D_{sp} B) = 2 (((x_r - x_m)(x_s - x_p)) / ((t_r - t_m)(t_s - t_p)))
  (B_{ms} B_{pr} + B_{mp} B_{sr})`. -/
theorem trace_gaiottoD_mul_gaiottoD_mul_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (x t : Fin n → 𝕜) {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsSymm)
    {r m s p : Fin n} (hrm : r ≠ m) (hsp : s ≠ p) :
    (gaiottoD x t r m * B * gaiottoD x t s p * B).trace =
      2 * (((x r - x m) * (x s - x p)) / ((t r - t m) * (t s - t p))) *
        (B m s * B p r + B m p * B s r) := by
  have hsingle (a b c d : Fin n) :
      (Matrix.single a b (1 : 𝕜) * B * Matrix.single c d (1 : 𝕜) * B).trace = B b c * B d a := by
    have hprod : Matrix.single a b (1 : 𝕜) * B * Matrix.single c d (1 : 𝕜) =
        B b c • Matrix.single a d (1 : 𝕜) := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hia : i = a
      · subst hia
        by_cases hkd : k = d
        · subst hkd
          simp only [true_and, ite_true, mul_one]
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro l _ hlb; simp [Ne.symm hlb]
            · intro hb; exact False.elim (hb (Finset.mem_univ b))
          · intro j _ hjc; simp [Ne.symm hjc]
          · intro hc; exact False.elim (hc (Finset.mem_univ c))
        · simp only [Ne.symm hkd, and_false, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun j _ ↦ by simp
      · simp only [Ne.symm hia, false_and, ite_false, mul_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hprod, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : (Matrix.single a d (1 : 𝕜) * B).trace = B d a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single d]
        · simp
        · intro j _ hjd; simp [Ne.symm hjd]
        · intro hd; exact False.elim (hd (Finset.mem_univ d))
      · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hia]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    rw [htr]
  rw [gaiottoD_of_ne x t hrm, gaiottoD_of_ne x t hsp]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul,
    Matrix.trace_add, hsingle, smul_eq_mul]
  rw [hB.apply r s, hB.apply p m, hB.apply r p, hB.apply s m]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Rewriting `∑ p, z_p • D_{sp}` as an off-diagonal sum `∑_{p ≠ s} (z_p - z_s) • D_{sp}` using
`D_{ss} = -∑_{p ≠ s} D_{sp}`. -/
theorem sum_z_gaiottoD_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (x z t : Fin n → 𝕜) (s : Fin n) :
    ∑ p : Fin n, z p • gaiottoD x t s p =
      ∑ p ∈ Finset.univ.erase s, (z p - z s) • gaiottoD x t s p := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), gaiottoD_diag_eq_neg_sum, smul_neg,
    Finset.smul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sub_smul]

/-- **Lemma 3.4 (`LemOmega`), algebraic core**: over any field `𝕜`, for every symmetric matrix `B`,
`gaudinTraceRHS (gaiottoD x t) y z t B r = 4 * omegaR x y z t B r`. -/
theorem lemOmega_trace_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (x y z t : Fin n → 𝕜) {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsSymm) (r : Fin n) :
    gaudinTraceRHS (gaiottoD x t) y z t B r = 4 * omegaR x y z t B r := by
  rw [gaudinTraceRHS_eq_sum_M, omegaR_def, Finset.mul_sum]
  dsimp only
  let M : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun k ↦ ∑ m : Fin n, z m • gaiottoD x t k m
  have hM_tr : ∀ k : Fin n,
      (M k * B).trace =
        2 * ∑ m ∈ Finset.univ.erase k, ((z k - z m) * (x k - x m) / (t k - t m)) * B k m := by
    intro k
    have hMk : M k = ∑ m ∈ Finset.univ.erase k, (z m - z k) • gaiottoD x t k m :=
      sum_z_gaiottoD_eq x z t k
    rw [hMk, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_gaiottoD_mul_of_ne x t hB (Finset.ne_of_mem_erase hm).symm]
    ring
  have hMM_tr : ∀ s : Fin n,
      (M r * B * M s * B).trace =
        2 * ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((z m - z r) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m s * B r p + B m p * B s r) := by
    intro s
    have hMr : M r = ∑ m ∈ Finset.univ.erase r, (z m - z r) • gaiottoD x t r m :=
      sum_z_gaiottoD_eq x z t r
    have hMs : M s = ∑ p ∈ Finset.univ.erase s, (z p - z s) • gaiottoD x t s p :=
      sum_z_gaiottoD_eq x z t s
    have hexp : M r * B * M s * B =
        ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((z m - z r) * (z p - z s)) • (gaiottoD x t r m * B * gaiottoD x t s p * B) := by
      rw [hMr, hMs]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm (z p - z s) (z m - z r)]
    rw [hexp, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul,
      trace_gaiottoD_mul_gaiottoD_mul_of_ne x t hB
        (Finset.ne_of_mem_erase hm).symm (Finset.ne_of_mem_erase hp).symm,
      hB.apply p r]
    ring
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [omegaRS_def]
  have hdeg2 :
      -(y r - y s) ^ 2 * ((M r * B).trace * (M s * B).trace + 2 * (M r * B * M s * B).trace) =
      4 * ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) ^ 2 * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t s - t p))) *
          (B m r * B s p + B m s * B r p + B m p * B s r) := by
    rw [hM_tr r, hM_tr s, hMM_tr s]
    have hprod :
        (2 * ∑ m ∈ Finset.univ.erase r, ((z r - z m) * (x r - x m) / (t r - t m)) * B r m) *
        (2 * ∑ p ∈ Finset.univ.erase s, ((z s - z p) * (x s - x p) / (t s - t p)) * B s p) =
        4 * ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((z r - z m) * (z s - z p) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m r * B s p) := by
      have hmul : (∑ m ∈ Finset.univ.erase r, ((z r - z m) * (x r - x m) / (t r - t m)) * B r m) *
          (∑ p ∈ Finset.univ.erase s, ((z s - z p) * (x s - x p) / (t s - t p)) * B s p) =
          ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
            ((z r - z m) * (z s - z p) * (x r - x m) * (x s - x p) /
              ((t r - t m) * (t s - t p))) * (B m r * B s p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hB.apply r m]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [← hmul]; ring
    rw [hprod]
    have h4 : 2 * (2 * ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((z m - z r) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t s - t p))) * (B m s * B r p + B m p * B s r)) =
        4 * ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((z m - z r) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m s * B r p + B m p * B s r) := by ring
    rw [h4, ← mul_add, ← Finset.sum_add_distrib]
    have hmul4 : -(y r - y s) ^ 2 * (4 * ∑ m ∈ Finset.univ.erase r,
        ((∑ p ∈ Finset.univ.erase s,
          ((z r - z m) * (z s - z p) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m r * B s p)) +
        (∑ p ∈ Finset.univ.erase s,
          ((z m - z r) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m s * B r p + B m p * B s r)))) =
        4 * ∑ m ∈ Finset.univ.erase r, (-(y r - y s) ^ 2) *
        ((∑ p ∈ Finset.univ.erase s,
          ((z r - z m) * (z s - z p) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m r * B s p)) +
        (∑ p ∈ Finset.univ.erase s,
          ((z m - z r) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) * (B m s * B r p + B m p * B s r))) := by
      rw [← mul_assoc, mul_comm (-(y r - y s) ^ 2) 4, mul_assoc, Finset.mul_sum]
    rw [hmul4]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hdeg1 :
      -2 * (y r - y s) * ((M r * B).trace - (M s * B).trace) =
      4 * (-(∑ m ∈ Finset.univ.erase r,
          ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m) +
        (∑ p ∈ Finset.univ.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p)) := by
    rw [hM_tr r, hM_tr s]
    have hr1 : (y r - y s) *
        ∑ m ∈ Finset.univ.erase r, ((z r - z m) * (x r - x m) / (t r - t m)) * B r m =
        ∑ m ∈ Finset.univ.erase r,
          ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hs1 : (y r - y s) *
        ∑ p ∈ Finset.univ.erase s, ((z s - z p) * (x s - x p) / (t s - t p)) * B s p =
        ∑ p ∈ Finset.univ.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [← hr1, ← hs1]
    ring
  change (t r - t s)⁻¹ *
      (-(y r - y s) ^ 2 * ((M r * B).trace * (M s * B).trace + 2 * (M r * B * M s * B).trace) -
        2 * (y r - y s) * ((M r * B).trace - (M s * B).trace)) = _
  have hsub :
      -(y r - y s) ^ 2 * ((M r * B).trace * (M s * B).trace + 2 * (M r * B * M s * B).trace) -
        2 * (y r - y s) * ((M r * B).trace - (M s * B).trace) =
      -(y r - y s) ^ 2 * ((M r * B).trace * (M s * B).trace + 2 * (M r * B * M s * B).trace) +
        (-2 * (y r - y s) * ((M r * B).trace - (M s * B).trace)) := by ring
  rw [hsub, hdeg2, hdeg1]
  ring

/-- **Lemma 3.4 (`LemOmega`), real analytic form**: for any `x y z t : Fin n → ℝ` with
`det (gaiottoMatrix x y z t) ≠ 0`,
`|det A|^(1/2) * G_r^y (|det A|^(-1/2)) = Ω_r(x, y, z, t, A⁻¹)`. -/
theorem lemOmega_real {n : ℕ} (x y z t : Fin n → ℝ)
    (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
        realGaudinOpNoConst t r (fun y' ↦ |(gaiottoMatrix x y' z t).det| ^ (-(1 / 2 : ℝ))) y =
      omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by
  have hA : ∀ y' : Fin n → ℝ,
      (∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • gaiottoD x t k m) = gaiottoMatrix x y' z t :=
    fun y' ↦ gaiottoD_sum_eq_gaiottoMatrix x y' z t
  have hgaud := lemGaudinOnA_real_abs_det (gaiottoD x t) y z t (by rwa [hA y]) r
  simp_rw [hA] at hgaud
  have hB_symm : (gaiottoMatrix x y z t)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, gaiottoMatrix_transpose]
  rw [lemOmega_trace_eq x y z t hB_symm r] at hgaud
  have habs_pos : 0 < |(gaiottoMatrix x y z t).det| := abs_pos.mpr hdet
  have hcancel : |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
      |(gaiottoMatrix x y z t).det| ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add habs_pos]
    norm_num
  have hmul := congrArg (fun u ↦ (1 / 4 : ℝ) * |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) * u)
    hgaud
  have hlhs : (1 / 4 : ℝ) * |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
      (4 * realGaudinOpNoConst t r
        (fun y' ↦ |(gaiottoMatrix x y' z t).det| ^ (-(1 / 2 : ℝ))) y) =
      |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
        realGaudinOpNoConst t r
          (fun y' ↦ |(gaiottoMatrix x y' z t).det| ^ (-(1 / 2 : ℝ))) y := by ring
  have hrhs : (1 / 4 : ℝ) * |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
      (|(gaiottoMatrix x y z t).det| ^ (-(1 / 2 : ℝ)) *
        (4 * omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r)) =
      omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by
    calc
      (1 / 4 : ℝ) * |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
          (|(gaiottoMatrix x y z t).det| ^ (-(1 / 2 : ℝ)) *
            (4 * omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r))
          = (|(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
              |(gaiottoMatrix x y z t).det| ^ (-(1 / 2 : ℝ))) *
              omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by ring
      _ = omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by rw [hcancel, one_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Lemma 3.4 (`LemOmega`), complex analytic form**: for any `x y z t : Fin n → ℂ` with
`det (gaiottoMatrix x y z t) ≠ 0`,
`‖det A‖ * holoGaudinOpNoConst t r (y' ↦ ‖det A(y')‖⁻¹) y = Ω_r(x, y, z, t, A⁻¹)`. -/
theorem lemOmega_complex {n : ℕ} (x y z t : Fin n → ℂ)
    (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
        holoGaudinOpNoConst t r
          (fun y' ↦ ((‖(gaiottoMatrix x y' z t).det‖ : ℝ) : ℂ)⁻¹) y =
      omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by
  have hA : ∀ y' : Fin n → ℂ,
      (∑ k : Fin n, ∑ m : Fin n, (y' k * z m) • gaiottoD x t k m) = gaiottoMatrix x y' z t :=
    fun y' ↦ gaiottoD_sum_eq_gaiottoMatrix x y' z t
  have hgaud := lemGaudinOnA_complex_abs_det (gaiottoD x t) y z t (by rwa [hA y]) r
  simp_rw [hA] at hgaud
  have hB_symm : (gaiottoMatrix x y z t)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, gaiottoMatrix_transpose]
  rw [lemOmega_trace_eq x y z t hB_symm r] at hgaud
  have hnorm_ne : ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hdet).ne'
  have hcancel : ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
      ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ hnorm_ne
  have hmul := congrArg (fun u ↦ (1 / 4 : ℂ) * ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) * u)
    hgaud
  have hlhs : (1 / 4 : ℂ) * ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
      (4 * holoGaudinOpNoConst t r
        (fun y' ↦ ((‖(gaiottoMatrix x y' z t).det‖ : ℝ) : ℂ)⁻¹) y) =
      ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
        holoGaudinOpNoConst t r
          (fun y' ↦ ((‖(gaiottoMatrix x y' z t).det‖ : ℝ) : ℂ)⁻¹) y := by ring
  have hrhs : (1 / 4 : ℂ) * ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
      (((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹ *
        (4 * omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r)) =
      omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by
    calc
      (1 / 4 : ℂ) * ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
          (((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹ *
            (4 * omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r))
          = (((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
              ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹) *
              omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by ring
      _ = omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by rw [hcancel, one_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-! ## Section 4: Erratum Counterexample for the Literal Statement of Lemma 3.3 -/

/-- Erratum counterexample for the literal statement of Lemma 3.3 (`LemGaudinOnA`): for the
explicit `n = 3` Gaiotto matrix with `t = x = y = ![0, 1, 2]`, `z = ![1, 2, 3]`, and `r = 0`, we
have `Function.Injective t` and `det A = 8 ≠ 0`, and simultaneously:
1. the restricted-index expression `gaudinTraceRHS_literal` (omitting `m = r` and `p = s`) does
   not equal the full trace expression `gaudinTraceRHS`; and
2. `4 * G_0^y (|det A|^(-1/2))` does not equal `gaudinTraceRHS` without the `|det A|^(-1/2)`
   factor on the right-hand side. -/
theorem lemGaudinOnA_literal_counterexample :
    ∃ (x y z t : Fin 3 → ℝ) (r : Fin 3),
      Function.Injective t ∧
      (gaiottoMatrix x y z t).det ≠ 0 ∧
      gaudinTraceRHS (gaiottoD x t) y z t (gaiottoMatrix x y z t)⁻¹ r ≠
        gaudinTraceRHS_literal (gaiottoD x t) y z t (gaiottoMatrix x y z t)⁻¹ r ∧
      4 * realGaudinOpNoConst t r
          (fun y' ↦ |(gaiottoMatrix x y' z t).det| ^ (-(1 / 2 : ℝ))) y ≠
        gaudinTraceRHS (gaiottoD x t) y z t (gaiottoMatrix x y z t)⁻¹ r := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let y : Fin 3 → ℝ := ![0, 1, 2]
  let z : Fin 3 → ℝ := ![1, 2, 3]
  let t : Fin 3 → ℝ := ![0, 1, 2]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hA_val : gaiottoMatrix x y z t = !![(0 : ℝ), 1, 4; 1, 0, 1; 4, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gaiottoMatrix_apply, x, y, z, t]
  have hdet_val : (gaiottoMatrix x y z t).det = 8 := by
    rw [hA_val, Matrix.det_fin_three]
    norm_num
  have hdet : (gaiottoMatrix x y z t).det ≠ 0 := by rw [hdet_val]; norm_num
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-(1 / 8 : ℝ), 1 / 2, 1 / 8; 1 / 2, -2, 1 / 2; 1 / 8, 1 / 2, -(1 / 8 : ℝ)]
  have hinv : (gaiottoMatrix x y z t)⁻¹ = B := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hB_symm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have herase0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have herase1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have herase2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hfull : gaudinTraceRHS (gaiottoD x t) y z t (gaiottoMatrix x y z t)⁻¹ 0 = 3 / 2 := by
    rw [hinv, lemOmega_trace_eq x y z t hB_symm 0, omegaR_def, herase0]
    simp only [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton, omegaRS_def, herase0, herase1, herase2,
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)))]
    norm_num [x, y, z, t, B]
  have hlit : gaudinTraceRHS_literal (gaiottoD x t) y z t (gaiottoMatrix x y z t)⁻¹ 0 ≠ 3 / 2 := by
    rw [hinv, gaudinTraceRHS_literal_def]
    have hD_tr : ∀ a b : Fin 3, a ≠ b →
        (gaiottoD x t a b * B).trace = -2 * ((x a - x b) / (t a - t b)) * B a b :=
      fun a b hab ↦ trace_gaiottoD_mul_of_ne x t hB_symm hab
    have hD_tr2 : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
        (gaiottoD x t a b * B * gaiottoD x t c d * B).trace =
          2 * (((x a - x b) * (x c - x d)) / ((t a - t b) * (t c - t d))) *
            (B b c * B d a + B b d * B c a) :=
      fun a b c d hab hcd ↦ trace_gaiottoD_mul_gaiottoD_mul_of_ne x t hB_symm hab hcd
    have hsub_tr : ∀ (s m : Fin 3),
        ((gaiottoD x t 0 m - gaiottoD x t s m) * B).trace =
          (gaiottoD x t 0 m * B).trace - (gaiottoD x t s m * B).trace := by
      intro s m; rw [Matrix.sub_mul, Matrix.trace_sub]
    simp_rw [hsub_tr]
    rw [herase0]
    simp only [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton, herase1, herase2,
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)))]
    rw [hD_tr 0 1 (by decide), hD_tr 0 2 (by decide), hD_tr 1 0 (by decide),
      hD_tr 1 2 (by decide), hD_tr 2 0 (by decide), hD_tr 2 1 (by decide),
      trace_gaiottoD_diag x t hB_symm 1, trace_gaiottoD_diag x t hB_symm 2,
      hD_tr2 0 1 1 0 (by decide) (by decide), hD_tr2 0 1 1 2 (by decide) (by decide),
      hD_tr2 0 2 1 0 (by decide) (by decide), hD_tr2 0 2 1 2 (by decide) (by decide),
      hD_tr2 0 1 2 0 (by decide) (by decide), hD_tr2 0 1 2 1 (by decide) (by decide),
      hD_tr2 0 2 2 0 (by decide) (by decide), hD_tr2 0 2 2 1 (by decide) (by decide),
      herase1, herase2]
    simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.sum_singleton]
    norm_num [x, y, z, t, B]
  have hgaud_ne :
      4 * realGaudinOpNoConst t 0
          (fun y' ↦ |(gaiottoMatrix x y' z t).det| ^ (-(1 / 2 : ℝ))) y ≠
        gaudinTraceRHS (gaiottoD x t) y z t (gaiottoMatrix x y z t)⁻¹ 0 := by
    have hA_eq : ∀ y' : Fin 3 → ℝ,
        (∑ k : Fin 3, ∑ m : Fin 3, (y' k * z m) • gaiottoD x t k m) = gaiottoMatrix x y' z t :=
      fun y' ↦ gaiottoD_sum_eq_gaiottoMatrix x y' z t
    have hact := lemGaudinOnA_real_abs_det (gaiottoD x t) y z t (by rwa [hA_eq y]) 0
    simp_rw [hA_eq] at hact
    rw [hact, hfull, hdet_val]
    intro heq
    have hpow_one : |(8 : ℝ)| ^ (-(1 / 2 : ℝ)) = 1 := by linarith
    have hsq : (|(8 : ℝ)| ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by rw [hpow_one]; norm_num
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at hsq
    norm_num at hsq
  refine ⟨x, y, z, t, 0, ht, hdet, ?_, hgaud_ne⟩
  rw [hfull]
  exact hlit.symm

end

end Papers.arxiv_2212_06932
