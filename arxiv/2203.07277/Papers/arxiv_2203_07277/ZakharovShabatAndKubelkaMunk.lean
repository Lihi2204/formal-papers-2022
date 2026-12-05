module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A short note on the
   appearance of the simplest antilinear ODE in several physical contexts", arXiv:2203.07277
   (v1), https://arxiv.org/abs/2203.07277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07277.GeneralSystems

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zakharov-Shabat System and Kubelka-Munk Equations

Formalizes Sections 3.3, 3.4, and the constant-coefficient remark in Section 4 of Dmitry
Ponomarev, "A short note on the appearance of the simplest antilinear ODE in several physical
contexts" (`arXiv:2203.07277v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_07277.zsMatrix`, `zsTransform`, `zsOffDiagCoeff`,
  `zs_reduces_to_antidiag`, `zs_solution_unique`: Section 3.3 Zakharov-Shabat reduction,
  inverse recovery, and uniqueness on `[0, x₀]`.
* `Papers.arxiv_2203_07277.kmMatrixA`, `kmMatrixB`, `kmTransformV`, `kmTransformW`,
  `kmCoeffC2`, `km_reduces_to_antidiag_Ioo`, `km_solution_unique`: Section 3.4 Kubelka-Munk
  conjugation, ODE reduction, inverse recovery, and uniqueness on `[0, x₀]`.
* `Papers.arxiv_2203_07277.kmConstMatrix`, `kmConstSol`, `hasDerivAt_kmConstSol`: Section 4
  explicit closed-form solution for constant coefficients `K, S`.
* `Papers.arxiv_2203_07277.zs_sanity_nonzero`, `km_sanity_nonzero`: nonzero instantiations.

## Source correspondence

* Section 3.3 (`subsec:cont_ZS`, `eq:ZS_eqs`), Section 3.4 (`subsec:cont_KM`, `eq:KM_eqs`--
  `eq:KM_W_eq`), and Section 4 (`sec:concl`, constant-`K, S` Kubelka-Munk remark) in
  `main.tex` (`arXiv:2203.07277v1`).

## Formalization Notes

None in Sections 3.3, 3.4, or 4.
-/

public section

namespace Papers.arxiv_2203_07277

open Complex Matrix MeasureTheory Set intervalIntegral
open scoped Topology

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

private theorem hasDerivWithinAt_fin2_iff {u : ℝ → Fin 2 → ℂ} {d : Fin 2 → ℂ}
    {s : Set ℝ} {x : ℝ} : HasDerivWithinAt u d s x ↔
      HasDerivWithinAt (fun t ↦ u t 0) (d 0) s x ∧
        HasDerivWithinAt (fun t ↦ u t 1) (d 1) s x := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]

private theorem hasDerivAt_fin2_iff {u : ℝ → Fin 2 → ℂ} {d : Fin 2 → ℂ} {x : ℝ} :
    HasDerivAt u d x ↔
      HasDerivAt (fun t ↦ u t 0) (d 0) x ∧ HasDerivAt (fun t ↦ u t 1) (d 1) x := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]

private theorem continuousOn_fin2_iff {u : ℝ → Fin 2 → ℂ} {s : Set ℝ} :
    ContinuousOn u s ↔ ContinuousOn (fun t ↦ u t 0) s ∧ ContinuousOn (fun t ↦ u t 1) s := by
  rw [continuousOn_pi, Fin.forall_fin_two]

private theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : ℝ} (hx₀ : 0 < x₀) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 x₀)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 x₀) := by
  have hg' : ContinuousOn g (uIcc 0 x₀) := by rwa [uIcc_of_le hx₀.le]
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hg'.intervalIntegrable (μ := volume)) left_mem_uIcc
  rwa [uIcc_of_le hx₀.le] at hc

private theorem hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
    Complex.ofRealCLM.hasDerivAt (x := x)

private theorem hasDerivWithinAt_mulVec_const (M : Matrix (Fin 2) (Fin 2) ℂ)
    {F : ℝ → Fin 2 → ℂ} {d : Fin 2 → ℂ} {s : Set ℝ} {x : ℝ}
    (hF : HasDerivWithinAt F d s x) : HasDerivWithinAt (fun t ↦ M *ᵥ F t) (M *ᵥ d) s x := by
  obtain ⟨h0, h1⟩ := hasDerivWithinAt_fin2_iff.mp hF
  refine hasDerivWithinAt_fin2_iff.mpr ⟨?_, ?_⟩ <;>
    · simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (h0.const_mul (M _ 0)).add (h1.const_mul (M _ 1))

private theorem hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c x := by
    simpa only [mul_one] using (hasDerivAt_ofReal_id x).const_mul c
  simpa only [Function.comp_def, mul_comm _ c] using
    (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin

/-! ### Section 3.3: Zakharov-Shabat system (`subsec:cont_ZS`) -/

/-- Coefficient matrix `[[-i ξ, q(x, t)], [conj q(x, t), i ξ]]` (`eq:ZS_eqs`). -/
def zsMatrix (ξ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pqrsMatrix (fun _ ↦ -(Complex.I * (ξ : ℂ))) (fun _ ↦ Complex.I * (ξ : ℂ))
    (fun τ ↦ q τ t) (fun τ ↦ starRingEnd ℂ (q τ t)) x

/-- Definitional equation for `zsMatrix`. -/
theorem zsMatrix_def (ξ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    zsMatrix ξ q x t = pqrsMatrix (fun _ ↦ -(Complex.I * (ξ : ℂ)))
      (fun _ ↦ Complex.I * (ξ : ℂ)) (fun τ ↦ q τ t)
      (fun τ ↦ starRingEnd ℂ (q τ t)) x := by rfl

@[simp] theorem zsMatrix_mulVec_0 (ξ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) (u : Fin 2 → ℂ) :
    (zsMatrix ξ q x t *ᵥ u) 0 = -(Complex.I * (ξ : ℂ)) * u 0 + q x t * u 1 := by simp [zsMatrix]
@[simp] theorem zsMatrix_mulVec_1 (ξ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) (u : Fin 2 → ℂ) :
    (zsMatrix ξ q x t *ᵥ u) 1 =
      starRingEnd ℂ (q x t) * u 0 + Complex.I * (ξ : ℂ) * u 1 := by simp [zsMatrix]

/-- Diagonal gauge transform `W(x, t) = diag(exp(i ξ x), exp(-i ξ x)) v(x, t)`
(`subsec:cont_ZS`). -/
noncomputable def zsTransform (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * v x t 0,
    Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * v x t 1]

/-- Definitional equation for `zsTransform`. -/
theorem zsTransform_def (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    zsTransform ξ v x t = ![Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * v x t 0,
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * v x t 1] := by rfl

@[simp] theorem zsTransform_apply_0 (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    zsTransform ξ v x t 0 = Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * v x t 0 := by rfl
@[simp] theorem zsTransform_apply_1 (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    zsTransform ξ v x t 1 = Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * v x t 1 := by rfl
@[simp] theorem zsTransform_zero (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (t : ℝ) :
    zsTransform ξ v 0 t = v 0 t := by ext i; rcases fin2_eq i with rfl | rfl <;> simp

/-- Equivalence between `zsTransform` and `expDiagTransform`. -/
theorem zsTransform_eq_expDiagTransform (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    zsTransform ξ v x t = expDiagTransform (fun _ ↦ -(Complex.I * (ξ : ℂ)))
      (fun _ ↦ Complex.I * (ξ : ℂ)) (fun τ ↦ v τ t) x := by
  ext i; rcases fin2_eq i with rfl | rfl <;>
    · simp only [zsTransform_apply_0, zsTransform_apply_1, expDiagTransform_apply_0,
        expDiagTransform_apply_1, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      congr 2; ring

/-- Reduced antidiagonal coefficient `q(x, t) * exp(2 i ξ x)` (`subsec:cont_ZS`). -/
noncomputable def zsOffDiagCoeff (ξ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  q x t * Complex.exp (2 * Complex.I * (ξ : ℂ) * (x : ℂ))

/-- Definitional equation for `zsOffDiagCoeff`. -/
theorem zsOffDiagCoeff_def (ξ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    zsOffDiagCoeff ξ q x t = q x t * Complex.exp (2 * Complex.I * (ξ : ℂ) * (x : ℂ)) := by rfl

@[simp] theorem zsOffDiagCoeff_zero (ξ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    zsOffDiagCoeff ξ q 0 t = q 0 t := by simp [zsOffDiagCoeff_def]

/-- Zakharov-Shabat reduction on `Icc 0 x₀` via `hasDerivWithinAt_expDiagTransform_of_weak_cond`. -/
theorem hasDerivWithinAt_zsTransform {x₀ : ℝ} (hx₀ : 0 < x₀) (ξ : ℝ) (q : ℝ → ℝ → ℂ)
    (t : ℝ) {v : ℝ → ℝ → Fin 2 → ℂ}
    (hv : ∀ x ∈ Icc 0 x₀,
      HasDerivWithinAt (fun τ ↦ v τ t) (zsMatrix ξ q x t *ᵥ v x t) (Icc 0 x₀) x)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (fun τ ↦ zsTransform ξ v τ t)
      (antidiagMatrix (fun τ ↦ zsOffDiagCoeff ξ q τ t) x *ᵥ zsTransform ξ v x t)
      (Icc 0 x₀) x := by
  have hweak : ∀ τ ∈ Icc 0 x₀, starRingEnd ℂ (q τ t) = starRingEnd ℂ (q τ t) *
      Complex.exp (-2 * ((∫ s in (0 : ℝ)..τ,
        (-(Complex.I * (ξ : ℂ)) - Complex.I * (ξ : ℂ))).re : ℂ)) := fun τ _ ↦
    (weak_antidiag_cond_of_eq_conj (p := fun _ ↦ -(Complex.I * (ξ : ℂ)))
      (q := fun _ ↦ Complex.I * (ξ : ℂ)) (r := fun s ↦ q s t)
      (s := fun s ↦ starRingEnd ℂ (q s t)) intervalIntegrable_const
      fun _ _ ↦ by simp).mpr rfl
  have hv' : ∀ τ ∈ Icc 0 x₀, HasDerivWithinAt (fun s ↦ v s t) (pqrsMatrix
      (fun _ ↦ -(Complex.I * (ξ : ℂ))) (fun _ ↦ Complex.I * (ξ : ℂ)) (fun s ↦ q s t)
      (fun s ↦ starRingEnd ℂ (q s t)) τ *ᵥ v τ t) (Icc 0 x₀) τ :=
    fun τ hτ ↦ by simpa only [zsMatrix_def] using hv τ hτ
  have hred := hasDerivWithinAt_expDiagTransform_of_weak_cond hx₀ continuousOn_const
    continuousOn_const hweak hv' hx
  refine (hred.congr_of_mem (fun τ _ ↦ zsTransform_eq_expDiagTransform ξ v τ t) hx).congr_deriv ?_
  have hf : q x t * Complex.exp (-∫ τ in (0 : ℝ)..x, (-(Complex.I * (ξ : ℂ)) -
      Complex.I * (ξ : ℂ))) = zsOffDiagCoeff ξ q x t := by
    simp only [zsOffDiagCoeff_def, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    congr 2; ring
  ext i; rcases fin2_eq i with rfl | rfl <;>
    simp only [antidiagMatrix_mulVec_0, antidiagMatrix_mulVec_1, hf,
      zsTransform_eq_expDiagTransform]

/-- Pointwise Zakharov-Shabat reduction at any `x : ℝ` without endpoint hypotheses. -/
theorem hasDerivAt_zsTransform (ξ : ℝ) (q : ℝ → ℝ → ℂ) (t x : ℝ) {v : ℝ → ℝ → Fin 2 → ℂ}
    (hv : HasDerivAt (fun τ ↦ v τ t) (zsMatrix ξ q x t *ᵥ v x t) x) :
    HasDerivAt (fun τ ↦ zsTransform ξ v τ t)
      (antidiagMatrix (fun τ ↦ zsOffDiagCoeff ξ q τ t) x *ᵥ zsTransform ξ v x t) x := by
  obtain ⟨hv0, hv1⟩ := hasDerivAt_fin2_iff.mp hv
  rw [zsMatrix_mulVec_0] at hv0; rw [zsMatrix_mulVec_1] at hv1
  have hePos : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (τ : ℂ)))
      ((Complex.I * (ξ : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) x := by
    simpa only [mul_assoc] using hasDerivAt_cexp_const_mul (Complex.I * (ξ : ℂ)) x
  have heNeg : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)))
      ((-Complex.I * (ξ : ℂ)) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) x := by
    simpa only [mul_assoc] using hasDerivAt_cexp_const_mul (-Complex.I * (ξ : ℂ)) x
  refine hasDerivAt_fin2_iff.mpr ⟨?_, ?_⟩
  · refine (hePos.mul hv0).congr_deriv ?_
    have hexp : Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) = Complex.exp
        (2 * Complex.I * (ξ : ℂ) * (x : ℂ)) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [antidiagMatrix_mulVec_0, zsTransform_apply_1, zsOffDiagCoeff_def]; rw [hexp]; ring
  · refine (heNeg.mul hv1).congr_deriv ?_
    have hconj : starRingEnd ℂ (Complex.exp (2 * Complex.I * (ξ : ℂ) * (x : ℂ))) =
        Complex.exp (-2 * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
    have hexp : Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) = Complex.exp
        (-2 * Complex.I * (ξ : ℂ) * (x : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [antidiagMatrix_mulVec_1, zsTransform_apply_0, zsOffDiagCoeff_def, map_mul]
    rw [hconj, hexp]; ring

/-- Zakharov-Shabat reduction on `Ioo 0 x₀` (`subsec:cont_ZS`). -/
theorem zs_reduces_to_antidiag {x₀ : ℝ} (ξ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ)
    {v : ℝ → ℝ → Fin 2 → ℂ}
    (hv : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun τ ↦ v τ t) (zsMatrix ξ q x t *ᵥ v x t) x) :
    ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun τ ↦ zsTransform ξ v τ t)
      (antidiagMatrix (fun τ ↦ zsOffDiagCoeff ξ q τ t) x *ᵥ zsTransform ξ v x t) x :=
  fun x hx ↦ hasDerivAt_zsTransform ξ q t x (hv x hx)

/-- Inverse recovery of `v(x, t)` from `W(x, t) = zsTransform ξ v x t`. -/
theorem zsTransform_recover (ξ : ℝ) (v : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    v x t = ![Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * zsTransform ξ v x t 0,
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * zsTransform ξ v x t 1] := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [← mul_assoc, ← Complex.exp_add]

/-- Uniqueness on `[0, x₀]` for solutions of the Zakharov-Shabat IVP (`eq:ZS_eqs`). -/
theorem zs_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀) (ξ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ)
    (hq : ContinuousOn (fun τ ↦ q τ t) (Icc 0 x₀)) {v₁ v₂ : ℝ → ℝ → Fin 2 → ℂ}
    (hv₁c : ContinuousOn (fun τ ↦ v₁ τ t) (Icc 0 x₀))
    (hv₂c : ContinuousOn (fun τ ↦ v₂ τ t) (Icc 0 x₀))
    (hv₁d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun τ ↦ v₁ τ t) (zsMatrix ξ q x t *ᵥ v₁ x t) x)
    (hv₂d : ∀ x ∈ Ioo 0 x₀, HasDerivAt (fun τ ↦ v₂ τ t) (zsMatrix ξ q x t *ᵥ v₂ x t) x)
    (h0 : v₁ 0 t = v₂ 0 t) : EqOn (fun τ ↦ v₁ τ t) (fun τ ↦ v₂ τ t) (Icc 0 x₀) := by
  have hc : ContinuousOn (fun τ ↦ zsOffDiagCoeff ξ q τ t) (Icc 0 x₀) :=
    hq.mul (Continuous.continuousOn (by fun_prop))
  have hWc : ∀ {v : ℝ → ℝ → Fin 2 → ℂ}, ContinuousOn (fun τ ↦ v τ t) (Icc 0 x₀) →
      ContinuousOn (fun τ ↦ zsTransform ξ v τ t) (Icc 0 x₀) := fun {v} hv ↦
    continuousOn_fin2_iff.mpr
      ⟨(Continuous.continuousOn (by fun_prop)).mul (continuousOn_fin2_iff.mp hv).1,
        (Continuous.continuousOn (by fun_prop)).mul (continuousOn_fin2_iff.mp hv).2⟩
  have hWeq := antidiag_hom_solution_unique hx₀ hc (hWc hv₁c) (hWc hv₂c)
    (zs_reduces_to_antidiag ξ q t hv₁d) (zs_reduces_to_antidiag ξ q t hv₂d) (by simp [h0])
  intro x hx; have hWx : zsTransform ξ v₁ x t = zsTransform ξ v₂ x t := hWeq hx
  dsimp only; rw [zsTransform_recover ξ v₁ x t, zsTransform_recover ξ v₂ x t, hWx]

/-! ### Section 3.4: Kubelka-Munk equations (`subsec:cont_KM`) -/

/-- Coefficient matrix `A(x) = [[-K(x) - S(x), S(x)], [-S(x), K(x) + S(x)]]` (`eq:KM_eqs`). -/
def kmMatrixA (K S : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -((K x + S x : ℝ) : ℂ) | 0, 1 => (S x : ℂ)
    | 1, 0 => -(S x : ℂ) | 1, 1 => ((K x + S x : ℝ) : ℂ)

/-- Definitional equation for `kmMatrixA`. -/
theorem kmMatrixA_def (K S : ℝ → ℝ) (x : ℝ) :
    kmMatrixA K S x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -((K x + S x : ℝ) : ℂ) | 0, 1 => (S x : ℂ)
      | 1, 0 => -(S x : ℂ) | 1, 1 => ((K x + S x : ℝ) : ℂ) := by rfl

@[simp] theorem kmMatrixA_mulVec_0 (K S : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (kmMatrixA K S x *ᵥ v) 0 = -((K x + S x : ℝ) : ℂ) * v 0 + (S x : ℂ) * v 1 := by
  simp [kmMatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem kmMatrixA_mulVec_1 (K S : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (kmMatrixA K S x *ᵥ v) 1 = -(S x : ℂ) * v 0 + ((K x + S x : ℝ) : ℂ) * v 1 := by
  simp [kmMatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Conjugated matrix `B(x) = P A(x) P⁻¹` (`subsec:cont_KM`). -/
def kmMatrixB (K S : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pqrsMatrix (fun τ ↦ Complex.I * (S τ : ℂ)) (fun τ ↦ -Complex.I * (S τ : ℂ))
    (fun τ ↦ -Complex.I * ((K τ + S τ : ℝ) : ℂ))
    (fun τ ↦ Complex.I * ((K τ + S τ : ℝ) : ℂ)) x

/-- Definitional equation for `kmMatrixB`. -/
theorem kmMatrixB_def (K S : ℝ → ℝ) (x : ℝ) :
    kmMatrixB K S x = pqrsMatrix (fun τ ↦ Complex.I * (S τ : ℂ))
      (fun τ ↦ -Complex.I * (S τ : ℂ)) (fun τ ↦ -Complex.I * ((K τ + S τ : ℝ) : ℂ))
      (fun τ ↦ Complex.I * ((K τ + S τ : ℝ) : ℂ)) x := by rfl

@[simp] theorem kmMatrixB_mulVec_0 (K S : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (kmMatrixB K S x *ᵥ v) 0 = Complex.I * (S x : ℂ) * v 0 +
      (-Complex.I * ((K x + S x : ℝ) : ℂ)) * v 1 := by simp [kmMatrixB]
@[simp] theorem kmMatrixB_mulVec_1 (K S : ℝ → ℝ) (x : ℝ) (v : Fin 2 → ℂ) :
    (kmMatrixB K S x *ᵥ v) 1 = Complex.I * ((K x + S x : ℝ) : ℂ) * v 0 +
      (-Complex.I * (S x : ℂ)) * v 1 := by simp [kmMatrixB]

/-- Skew/Pauli-Z decomposition of `kmMatrixA` (`subsec:cont_KM`). -/
theorem kmMatrixA_decomp (K S : ℝ → ℝ) (x : ℝ) :
    kmMatrixA K S x =
      (S x : ℂ) • (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 1 => (1 : ℂ) | 1, 0 => (-1 : ℂ) | _, _ => 0) -
        ((K x + S x : ℝ) : ℂ) • (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (1 : ℂ) | 1, 1 => (-1 : ℂ) | _, _ => 0) := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [kmMatrixA]

/-- Similarity conjugation `P A(x) P⁻¹ = B(x)` (`subsec:cont_KM`). -/
theorem diagTransformP_conj_kmMatrixA (K S : ℝ → ℝ) (x : ℝ) :
    diagTransformP * kmMatrixA K S x * diagTransformPInv = kmMatrixB K S x := by
  rw [kmMatrixA_decomp]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  erw [diagTransformP_conj_skew, diagTransformP_conj_pauliZ]
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [kmMatrixB] <;> ring

/-- Intermediate transformed flux `V(x) = P F(x)` (`subsec:cont_KM`). -/
noncomputable def kmTransformV (F : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  diagTransformP *ᵥ F x

/-- Definitional equation for `kmTransformV`. -/
theorem kmTransformV_def (F : ℝ → Fin 2 → ℂ) (x : ℝ) :
    kmTransformV F x = diagTransformP *ᵥ F x := by rfl

/-- Exponentially weighted transformed flux `W(x)` (`subsec:cont_KM`). -/
noncomputable def kmTransformW (S : ℝ → ℝ) (F : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  expDiagTransform (fun τ ↦ Complex.I * (S τ : ℂ)) (fun τ ↦ -Complex.I * (S τ : ℂ))
    (kmTransformV F) x

/-- Definitional equation for `kmTransformW`. -/
theorem kmTransformW_def (S : ℝ → ℝ) (F : ℝ → Fin 2 → ℂ) (x : ℝ) :
    kmTransformW S F x = expDiagTransform (fun τ ↦ Complex.I * (S τ : ℂ))
      (fun τ ↦ -Complex.I * (S τ : ℂ)) (kmTransformV F) x := by rfl

@[simp] theorem kmTransformW_apply_0 (S : ℝ → ℝ) (F : ℝ → Fin 2 → ℂ) (x : ℝ) :
    kmTransformW S F x 0 =
      Complex.exp (-∫ τ in (0 : ℝ)..x, Complex.I * (S τ : ℂ)) * kmTransformV F x 0 := by
  simp [kmTransformW]
@[simp] theorem kmTransformW_apply_1 (S : ℝ → ℝ) (F : ℝ → Fin 2 → ℂ) (x : ℝ) :
    kmTransformW S F x 1 =
      Complex.exp (-∫ τ in (0 : ℝ)..x, -Complex.I * (S τ : ℂ)) * kmTransformV F x 1 := by
  simp [kmTransformW]
@[simp] theorem kmTransformW_zero (S : ℝ → ℝ) (F : ℝ → Fin 2 → ℂ) :
    kmTransformW S F 0 = kmTransformV F 0 := by simp [kmTransformW_def]

/-- Antidiagonal coefficient `c₂(x) = -i [K(x) + S(x)] exp(-2 i ∫₀ˣ S(τ) dτ)`
(`subsec:cont_KM`). -/
noncomputable def kmCoeffC2 (K S : ℝ → ℝ) (x : ℝ) : ℂ :=
  -Complex.I * ((K x + S x : ℝ) : ℂ) *
    Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (S τ : ℂ))

/-- Definitional equation for `kmCoeffC2`. -/
theorem kmCoeffC2_def (K S : ℝ → ℝ) (x : ℝ) :
    kmCoeffC2 K S x = -Complex.I * ((K x + S x : ℝ) : ℂ) *
      Complex.exp (-2 * Complex.I * ∫ τ in (0 : ℝ)..x, (S τ : ℂ)) := by rfl

@[simp] theorem kmCoeffC2_zero (K S : ℝ → ℝ) :
    kmCoeffC2 K S 0 = -Complex.I * ((K 0 + S 0 : ℝ) : ℂ) := by simp [kmCoeffC2_def]

/-- Continuity of `kmTransformW S F` on `Icc 0 x₀`. -/
theorem continuousOn_kmTransformW {x₀ : ℝ} (hx₀ : 0 < x₀) {S : ℝ → ℝ}
    (hS : ContinuousOn S (Icc 0 x₀)) {F : ℝ → Fin 2 → ℂ} (hF : ContinuousOn F (Icc 0 x₀)) :
    ContinuousOn (kmTransformW S F) (Icc 0 x₀) := by
  have hSc : ContinuousOn (fun τ ↦ (S τ : ℂ)) (Icc 0 x₀) :=
    Complex.continuous_ofReal.comp_continuousOn hS
  obtain ⟨hF0, hF1⟩ := continuousOn_fin2_iff.mp hF
  have hV : ContinuousOn (kmTransformV F) (Icc 0 x₀) := by
    refine continuousOn_fin2_iff.mpr ⟨?_, ?_⟩
    · simp only [kmTransformV_def, diagTransformP_mulVec_0]
      exact continuousOn_const.mul ((continuousOn_const.mul hF0).add hF1)
    · simp only [kmTransformV_def, diagTransformP_mulVec_1]
      exact continuousOn_const.mul (hF0.add (continuousOn_const.mul hF1))
  have hp : ContinuousOn (fun τ ↦ Complex.I * (S τ : ℂ)) (Icc 0 x₀) := continuousOn_const.mul hSc
  have hq : ContinuousOn (fun τ ↦ -Complex.I * (S τ : ℂ)) (Icc 0 x₀) := continuousOn_const.mul hSc
  refine continuousOn_fin2_iff.mpr ⟨?_, ?_⟩
  · rw [funext (kmTransformW_apply_0 S F)]
    exact (ContinuousOn.cexp (continuousOn_primitive_Icc hx₀ hp).neg).mul
      (continuousOn_fin2_iff.mp hV).1
  · rw [funext (kmTransformW_apply_1 S F)]
    exact (ContinuousOn.cexp (continuousOn_primitive_Icc hx₀ hq).neg).mul
      (continuousOn_fin2_iff.mp hV).2

/-- First Kubelka-Munk reduction step: `V'(x) = B(x) V(x)` (`eq:KM_V_eq`). -/
theorem hasDerivWithinAt_kmTransformV {K S : ℝ → ℝ} {F : ℝ → Fin 2 → ℂ}
    {s : Set ℝ} {x : ℝ} (hF : HasDerivWithinAt F (kmMatrixA K S x *ᵥ F x) s x) :
    HasDerivWithinAt (kmTransformV F) (kmMatrixB K S x *ᵥ kmTransformV F x) s x := by
  refine (hasDerivWithinAt_mulVec_const diagTransformP hF).congr_deriv ?_
  calc
    diagTransformP *ᵥ (kmMatrixA K S x *ᵥ F x)
      = ((diagTransformP * kmMatrixA K S x) * (diagTransformPInv * diagTransformP)) *ᵥ F x := by
        rw [diagTransformPInv_mul, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = ((diagTransformP * kmMatrixA K S x * diagTransformPInv) * diagTransformP) *ᵥ F x := by
        simp only [Matrix.mul_assoc]
    _ = kmMatrixB K S x *ᵥ kmTransformV F x := by
        rw [diagTransformP_conj_kmMatrixA, ← Matrix.mulVec_mulVec, ← kmTransformV_def]

/-- Second Kubelka-Munk reduction step: `W'(x) = antidiagMatrix (kmCoeffC2 K S) x *ᵥ W x`
(`eq:KM_W_eq`). -/
theorem hasDerivWithinAt_kmTransformW {x₀ : ℝ} (hx₀ : 0 < x₀) {K S : ℝ → ℝ}
    (hS : ContinuousOn S (Icc 0 x₀)) {F : ℝ → Fin 2 → ℂ}
    (hF : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt F (kmMatrixA K S x *ᵥ F x) (Icc 0 x₀) x)
    {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    HasDerivWithinAt (kmTransformW S F)
      (antidiagMatrix (kmCoeffC2 K S) x *ᵥ kmTransformW S F x) (Icc 0 x₀) x := by
  have hSc : ContinuousOn (fun τ ↦ (S τ : ℂ)) (Icc 0 x₀) :=
    Complex.continuous_ofReal.comp_continuousOn hS
  have hp : ContinuousOn (fun τ ↦ Complex.I * (S τ : ℂ)) (Icc 0 x₀) := continuousOn_const.mul hSc
  have hq : ContinuousOn (fun τ ↦ -Complex.I * (S τ : ℂ)) (Icc 0 x₀) := continuousOn_const.mul hSc
  have hweak : ∀ τ ∈ Icc 0 x₀, Complex.I * ((K τ + S τ : ℝ) : ℂ) =
      starRingEnd ℂ (-Complex.I * ((K τ + S τ : ℝ) : ℂ)) * Complex.exp (-2 *
        ((∫ s in (0 : ℝ)..τ, (Complex.I * (S s : ℂ) - -Complex.I * (S s : ℂ))).re : ℂ)) :=
    fun τ hτ ↦ (weak_antidiag_cond_of_re_sub_eq_zero (p := fun s ↦ Complex.I * (S s : ℂ))
      (q := fun s ↦ -Complex.I * (S s : ℂ)) (r := fun s ↦ -Complex.I * ((K s + S s : ℝ) : ℂ))
      (s := fun s ↦ Complex.I * ((K s + S s : ℝ) : ℂ))
      ((hp.sub hq).mono (uIcc_subset_Icc ⟨le_rfl, hx₀.le⟩ hτ)).intervalIntegrable
      fun _ _ ↦ by simp [Complex.mul_re]).mpr (by simp [Complex.conj_ofReal])
  have hV : ∀ τ ∈ Icc 0 x₀, HasDerivWithinAt (kmTransformV F) (pqrsMatrix
      (fun s ↦ Complex.I * (S s : ℂ)) (fun s ↦ -Complex.I * (S s : ℂ))
      (fun s ↦ -Complex.I * ((K s + S s : ℝ) : ℂ))
      (fun s ↦ Complex.I * ((K s + S s : ℝ) : ℂ)) τ *ᵥ kmTransformV F τ) (Icc 0 x₀) τ :=
    fun τ hτ ↦ by simpa only [kmMatrixB_def] using hasDerivWithinAt_kmTransformV (hF τ hτ)
  have hred := hasDerivWithinAt_expDiagTransform_of_weak_cond hx₀ hp hq hweak hV hx
  refine hred.congr_deriv ?_
  have hint : ∫ τ in (0 : ℝ)..x, (Complex.I * (S τ : ℂ) - -Complex.I * (S τ : ℂ)) =
      (2 * Complex.I) * ∫ τ in (0 : ℝ)..x, (S τ : ℂ) := by
    have heq : (fun τ ↦ Complex.I * (S τ : ℂ) - -Complex.I * (S τ : ℂ)) =
        fun τ ↦ (2 * Complex.I) * (S τ : ℂ) := funext fun τ ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hf : -Complex.I * ((K x + S x : ℝ) : ℂ) *
      Complex.exp (-∫ τ in (0 : ℝ)..x, (Complex.I * (S τ : ℂ) - -Complex.I * (S τ : ℂ))) =
      kmCoeffC2 K S x := by
    rw [kmCoeffC2_def, hint]; congr 2; ring
  ext i; rcases fin2_eq i with rfl | rfl <;>
    simp only [antidiagMatrix_mulVec_0, antidiagMatrix_mulVec_1, hf, kmTransformW_def]

/-- Kubelka-Munk reduction on `(0, x₀)` (`eq:KM_eqs` -> `eq:KM_W_eq`). -/
theorem km_reduces_to_antidiag_Ioo {x₀ : ℝ} (hx₀ : 0 < x₀) {K S : ℝ → ℝ}
    (hK : ContinuousOn K (Icc 0 x₀)) (hS : ContinuousOn S (Icc 0 x₀))
    {F : ℝ → Fin 2 → ℂ} (hFc : ContinuousOn F (Icc 0 x₀))
    (hFd : ∀ x ∈ Ioo 0 x₀, HasDerivAt F (kmMatrixA K S x *ᵥ F x) x) :
    ∀ x ∈ Ioo 0 x₀, HasDerivAt (kmTransformW S F)
      (antidiagMatrix (kmCoeffC2 K S) x *ᵥ kmTransformW S F x) x := by
  have hKc := Complex.continuous_ofReal.comp_continuousOn (hK.add hS)
  have hSc := Complex.continuous_ofReal.comp_continuousOn hS
  obtain ⟨hF0, hF1⟩ := continuousOn_fin2_iff.mp hFc
  have hd_cont : ContinuousOn (fun t ↦ kmMatrixA K S t *ᵥ F t) (Icc 0 x₀) :=
    continuousOn_fin2_iff.mpr
      ⟨by simp only [kmMatrixA_mulVec_0]; exact (hKc.neg.mul hF0).add (hSc.mul hF1),
       by simp only [kmMatrixA_mulVec_1]; exact (hSc.neg.mul hF0).add (hKc.mul hF1)⟩
  have hFw : ∀ x ∈ Icc 0 x₀, HasDerivWithinAt F (kmMatrixA K S x *ᵥ F x) (Icc 0 x₀) x :=
    fun x hx ↦ hasDerivWithinAt_Icc_of_continuousOn_hasDerivAt_Ioo hx₀ hFc hd_cont hFd hx
  exact fun x hx ↦ (hasDerivWithinAt_kmTransformW hx₀ hS hFw
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Inverse recovery of `F(x)` from `W(x) = kmTransformW S F x`. -/
theorem kmTransformW_recover (S : ℝ → ℝ) (F : ℝ → Fin 2 → ℂ) (x : ℝ) :
    F x = diagTransformPInv *ᵥ
      ![Complex.exp (Complex.I * ∫ τ in (0 : ℝ)..x, (S τ : ℂ)) * kmTransformW S F x 0,
        Complex.exp (-Complex.I * ∫ τ in (0 : ℝ)..x, (S τ : ℂ)) * kmTransformW S F x 1] := by
  have hvec : ![Complex.exp (Complex.I * ∫ τ in (0 : ℝ)..x, (S τ : ℂ)) * kmTransformW S F x 0,
      Complex.exp (-Complex.I * ∫ τ in (0 : ℝ)..x, (S τ : ℂ)) * kmTransformW S F x 1] =
      kmTransformV F x := by
    ext i; rcases fin2_eq i with rfl | rfl
    · simp only [kmTransformW_apply_0, Matrix.cons_val_zero, intervalIntegral.integral_const_mul,
        ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    · simp only [kmTransformW_apply_1, Matrix.cons_val_one, Matrix.cons_val_zero,
        intervalIntegral.integral_const_mul, ← mul_assoc, ← Complex.exp_add]
      have h0 : (-Complex.I * (∫ τ in (0 : ℝ)..x, (S τ : ℂ))) +
          -((-Complex.I) * (∫ τ in (0 : ℝ)..x, (S τ : ℂ))) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
  rw [hvec, kmTransformV_def, Matrix.mulVec_mulVec, diagTransformPInv_mul, one_mulVec]

/-- Uniqueness on `[0, x₀]` for solutions of the Kubelka-Munk IVP (`eq:KM_eqs`). -/
theorem km_solution_unique {x₀ : ℝ} (hx₀ : 0 < x₀) {K S : ℝ → ℝ}
    (hK : ContinuousOn K (Icc 0 x₀)) (hS : ContinuousOn S (Icc 0 x₀))
    {F₁ F₂ : ℝ → Fin 2 → ℂ} (hF₁c : ContinuousOn F₁ (Icc 0 x₀))
    (hF₂c : ContinuousOn F₂ (Icc 0 x₀))
    (hF₁d : ∀ x ∈ Ioo 0 x₀, HasDerivAt F₁ (kmMatrixA K S x *ᵥ F₁ x) x)
    (hF₂d : ∀ x ∈ Ioo 0 x₀, HasDerivAt F₂ (kmMatrixA K S x *ᵥ F₂ x) x)
    (h0 : F₁ 0 = F₂ 0) : EqOn F₁ F₂ (Icc 0 x₀) := by
  have hc2 : ContinuousOn (kmCoeffC2 K S) (Icc 0 x₀) := by
    have hI := continuousOn_primitive_Icc hx₀ (Complex.continuous_ofReal.comp_continuousOn hS)
    have hKS := Complex.continuous_ofReal.comp_continuousOn (hK.add hS)
    rw [funext (kmCoeffC2_def K S)]
    exact ((continuousOn_const (c := -Complex.I)).mul hKS).mul
      (ContinuousOn.cexp ((continuousOn_const (c := -2 * Complex.I)).mul hI))
  have hWeq := antidiag_hom_solution_unique hx₀ hc2 (continuousOn_kmTransformW hx₀ hS hF₁c)
    (continuousOn_kmTransformW hx₀ hS hF₂c) (km_reduces_to_antidiag_Ioo hx₀ hK hS hF₁c hF₁d)
    (km_reduces_to_antidiag_Ioo hx₀ hK hS hF₂c hF₂d) (by simp [kmTransformV_def, h0])
  intro x hx; rw [kmTransformW_recover S F₁ x, kmTransformW_recover S F₂ x, hWeq hx]

/-! ### Section 4: Explicit constant-`K, S` Kubelka-Munk solution (`sec:concl`) -/

/-- Constant-coefficient Kubelka-Munk matrix `A₀` (`sec:concl`). -/
def kmConstMatrix (K S : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := kmMatrixA (fun _ ↦ K) (fun _ ↦ S) 0

/-- Definitional equation for `kmConstMatrix`. -/
theorem kmConstMatrix_def (K S : ℝ) :
    kmConstMatrix K S = kmMatrixA (fun _ ↦ K) (fun _ ↦ S) 0 := by rfl

@[simp] theorem kmConstMatrix_mulVec_0 (K S : ℝ) (v : Fin 2 → ℂ) :
    (kmConstMatrix K S *ᵥ v) 0 = -((K + S : ℝ) : ℂ) * v 0 + (S : ℂ) * v 1 := by
  simp [kmConstMatrix]
@[simp] theorem kmConstMatrix_mulVec_1 (K S : ℝ) (v : Fin 2 → ℂ) :
    (kmConstMatrix K S *ᵥ v) 1 = -(S : ℂ) * v 0 + ((K + S : ℝ) : ℂ) * v 1 := by
  simp [kmConstMatrix]

/-- Constant-function specialization `kmMatrixA (fun _ ↦ K) (fun _ ↦ S) x = kmConstMatrix K S`. -/
theorem kmMatrixA_const (K S : ℝ) (x : ℝ) :
    kmMatrixA (fun _ ↦ K) (fun _ ↦ S) x = kmConstMatrix K S := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [kmMatrixA, kmConstMatrix]

/-- Quadratic identity `A₀^2 = K (K + 2 S) I₂` (`sec:concl`). -/
theorem kmConstMatrix_sq (K S : ℝ) : kmConstMatrix K S * kmConstMatrix K S =
    ((K * (K + 2 * S) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [kmConstMatrix, kmMatrixA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit closed-form solution of `F'(x) = kmConstMatrix K S *ᵥ F x`, `F(0) = F₀`
(`sec:concl`). -/
noncomputable def kmConstSol (K S : ℝ) (F₀ : Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  if 0 ≤ K * (K + 2 * S) then
    if K * (K + 2 * S) = 0 then F₀ + (x : ℂ) • (kmConstMatrix K S *ᵥ F₀)
    else
      let μ : ℂ := (Real.sqrt (K * (K + 2 * S)) : ℂ)
      Complex.cosh (μ * (x : ℂ)) • F₀ +
        (Complex.sinh (μ * (x : ℂ)) / μ) • (kmConstMatrix K S *ᵥ F₀)
  else
    let μ : ℂ := Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ)
    Complex.cosh (μ * (x : ℂ)) • F₀ +
      (Complex.sinh (μ * (x : ℂ)) / μ) • (kmConstMatrix K S *ᵥ F₀)

/-- Definitional equation for `kmConstSol`. -/
theorem kmConstSol_def (K S : ℝ) (F₀ : Fin 2 → ℂ) (x : ℝ) :
    kmConstSol K S F₀ x = if 0 ≤ K * (K + 2 * S) then
        if K * (K + 2 * S) = 0 then F₀ + (x : ℂ) • (kmConstMatrix K S *ᵥ F₀)
        else Complex.cosh ((Real.sqrt (K * (K + 2 * S)) : ℂ) * (x : ℂ)) • F₀ +
          (Complex.sinh ((Real.sqrt (K * (K + 2 * S)) : ℂ) * (x : ℂ)) /
            (Real.sqrt (K * (K + 2 * S)) : ℂ)) • (kmConstMatrix K S *ᵥ F₀)
      else Complex.cosh (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ) * (x : ℂ)) • F₀ +
        (Complex.sinh (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ) * (x : ℂ)) /
          (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ))) •
          (kmConstMatrix K S *ᵥ F₀) := by
  simp only [kmConstSol, mul_assoc]

@[simp] theorem kmConstSol_zero (K S : ℝ) (F₀ : Fin 2 → ℂ) : kmConstSol K S F₀ 0 = F₀ := by
  rw [kmConstSol_def]; split_ifs <;> simp

/-- Degenerate specialization `K * (K + 2 * S) = 0` of `kmConstSol`. -/
theorem kmConstSol_of_zero {K S : ℝ} (h0 : K * (K + 2 * S) = 0) (F₀ : Fin 2 → ℂ) (x : ℝ) :
    kmConstSol K S F₀ x = F₀ + (x : ℂ) • (kmConstMatrix K S *ᵥ F₀) := by simp [kmConstSol_def, h0]

/-- Positive-discriminant specialization `0 < K * (K + 2 * S)` of `kmConstSol` (including physical
Kubelka-Munk coefficients `K > 0, S ≥ 0`). -/
theorem kmConstSol_of_pos {K S : ℝ} (hpos : 0 < K * (K + 2 * S)) (F₀ : Fin 2 → ℂ) (x : ℝ) :
    kmConstSol K S F₀ x = Complex.cosh ((Real.sqrt (K * (K + 2 * S)) : ℂ) * (x : ℂ)) • F₀ +
      (Complex.sinh ((Real.sqrt (K * (K + 2 * S)) : ℂ) * (x : ℂ)) /
        (Real.sqrt (K * (K + 2 * S)) : ℂ)) • (kmConstMatrix K S *ᵥ F₀) := by
  simp [kmConstSol_def, hpos.le, hpos.ne']

/-- Negative-discriminant specialization `K * (K + 2 * S) < 0` of `kmConstSol`. -/
theorem kmConstSol_of_neg {K S : ℝ} (hneg : K * (K + 2 * S) < 0) (F₀ : Fin 2 → ℂ) (x : ℝ) :
    kmConstSol K S F₀ x =
      Complex.cosh (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ) * (x : ℂ)) • F₀ +
        (Complex.sinh (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ) * (x : ℂ)) /
          (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ))) •
          (kmConstMatrix K S *ᵥ F₀) := by
  simp [kmConstSol_def, not_le_of_gt hneg]

/-- General constant-coefficient ODE verification for any `μ ≠ 0` with `μ^2 = K (K + 2 S)`
(`sec:concl`). -/
theorem hasDerivAt_kmConstSol_of_sq {K S : ℝ} {μ : ℂ} (hμ : μ ≠ 0)
    (hsq : μ ^ 2 = ((K * (K + 2 * S) : ℝ) : ℂ)) (F₀ : Fin 2 → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cosh (μ * (t : ℂ)) • F₀ +
        (Complex.sinh (μ * (t : ℂ)) / μ) • (kmConstMatrix K S *ᵥ F₀))
      (kmConstMatrix K S *ᵥ (Complex.cosh (μ * (x : ℂ)) • F₀ +
        (Complex.sinh (μ * (x : ℂ)) / μ) • (kmConstMatrix K S *ᵥ F₀))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ x := by
    simpa only [mul_one] using (hasDerivAt_ofReal_id x).const_mul μ
  have hcosh : HasDerivAt (fun t : ℝ ↦ Complex.cosh (μ * (t : ℂ)))
      (μ * Complex.sinh (μ * (x : ℂ))) x := by
    simpa only [Function.comp_def, mul_comm _ μ] using
      (Complex.hasDerivAt_cosh (μ * (x : ℂ))).comp x hlin
  have hsinh0 : HasDerivAt (fun t : ℝ ↦ Complex.sinh (μ * (t : ℂ)))
      (μ * Complex.cosh (μ * (x : ℂ))) x := by
    simpa only [Function.comp_def, mul_comm _ μ] using
      (Complex.hasDerivAt_sinh (μ * (x : ℂ))).comp x hlin
  have hsinh : HasDerivAt (fun t : ℝ ↦ Complex.sinh (μ * (t : ℂ)) / μ)
      (Complex.cosh (μ * (x : ℂ))) x :=
    (hsinh0.div_const μ).congr_deriv (mul_div_cancel_left₀ _ hμ)
  refine ((hcosh.smul_const F₀).add
    (hsinh.smul_const (kmConstMatrix K S *ᵥ F₀))).congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    kmConstMatrix_sq, ← hsq, smul_mulVec, one_mulVec, smul_smul]
  have hcoeff : (Complex.sinh (μ * (x : ℂ)) / μ) * μ ^ 2 =
      μ * Complex.sinh (μ * (x : ℂ)) := by field_simp [hμ]
  rw [hcoeff, add_comm]

/-- `kmConstSol K S F₀` solves `F'(x) = kmConstMatrix K S *ᵥ F x` everywhere on `ℝ`. -/
theorem hasDerivAt_kmConstSol (K S : ℝ) (F₀ : Fin 2 → ℂ) (x : ℝ) :
    HasDerivAt (kmConstSol K S F₀) (kmConstMatrix K S *ᵥ kmConstSol K S F₀ x) x := by
  rcases lt_trichotomy (K * (K + 2 * S)) 0 with hneg | h0 | hpos
  · rw [funext (kmConstSol_of_neg hneg F₀)]
    have hμ : Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne')
    have hsq : (Complex.I * (Real.sqrt (-(K * (K + 2 * S))) : ℂ)) ^ 2 =
        ((K * (K + 2 * S) : ℝ) : ℂ) := by
      have hs : ((Real.sqrt (-(K * (K + 2 * S))) : ℝ) : ℂ) ^ 2 =
          ((-(K * (K + 2 * S)) : ℝ) : ℂ) := by norm_cast; exact Real.sq_sqrt (by linarith)
      rw [mul_pow, Complex.I_sq, hs]; push_cast; ring
    simpa only [mul_assoc] using hasDerivAt_kmConstSol_of_sq hμ hsq F₀ x
  · rw [funext (kmConstSol_of_zero h0 F₀)]
    refine (((hasDerivAt_ofReal_id x).smul_const
      (kmConstMatrix K S *ᵥ F₀)).const_add F₀).congr_deriv ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, kmConstMatrix_sq, h0]; simp
  · rw [funext (kmConstSol_of_pos hpos F₀)]
    have hμ : (Real.sqrt (K * (K + 2 * S)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hsq : ((Real.sqrt (K * (K + 2 * S)) : ℝ) : ℂ) ^ 2 = ((K * (K + 2 * S) : ℝ) : ℂ) := by
      norm_cast; exact Real.sq_sqrt hpos.le
    exact hasDerivAt_kmConstSol_of_sq hμ hsq F₀ x

/-- Continuity of `kmConstSol K S F₀` on `ℝ`. -/
theorem continuous_kmConstSol (K S : ℝ) (F₀ : Fin 2 → ℂ) : Continuous (kmConstSol K S F₀) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kmConstSol K S F₀ x).continuousAt

/-- Uniqueness of `kmConstSol K S F₀` on `[0, x₀]` (`sec:concl`). -/
theorem eqOn_kmConstSol_of_hasDerivAt {x₀ : ℝ} (hx₀ : 0 < x₀) (K S : ℝ)
    {F : ℝ → Fin 2 → ℂ} (hFc : ContinuousOn F (Icc 0 x₀))
    (hFd : ∀ x ∈ Ioo 0 x₀, HasDerivAt F (kmConstMatrix K S *ᵥ F x) x) :
    EqOn F (kmConstSol K S (F 0)) (Icc 0 x₀) := by
  refine km_solution_unique (K := fun _ ↦ K) (S := fun _ ↦ S) hx₀ continuousOn_const
    continuousOn_const hFc (continuous_kmConstSol K S (F 0)).continuousOn ?_ ?_ (by simp)
  · intro x hx; simpa only [kmMatrixA_const] using hFd x hx
  · intro x _; simpa only [kmMatrixA_const] using hasDerivAt_kmConstSol K S (F 0) x

/-- Constant-coefficient antidiagonal weight `kmCoeffC2` (`sec:concl`). -/
theorem kmCoeffC2_const (K S x : ℝ) : kmCoeffC2 (fun _ ↦ K) (fun _ ↦ S) x =
    -Complex.I * ((K + S : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (S : ℂ) * (x : ℂ)) := by
  simp only [kmCoeffC2_def, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  congr 2; ring

/-! ### Non-vacuity sanity checks on genuine nonzero data -/

/-- Nonzero Zakharov-Shabat sanity check (`ξ = 1`, `q ≡ 1`, `v(x, t) = [1 - i x, x]`). -/
theorem zs_sanity_nonzero :
    let q : ℝ → ℝ → ℂ := fun _ _ ↦ 1
    let v : ℝ → ℝ → Fin 2 → ℂ := fun x _ ↦ ![1 - Complex.I * (x : ℂ), (x : ℂ)]
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun τ ↦ zsTransform 1 v τ 0)
      (antidiagMatrix (fun τ ↦ zsOffDiagCoeff 1 q τ 0) x *ᵥ zsTransform 1 v x 0) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ ↦ zsTransform 1 v τ 0)
      (antidiagMatrix (fun τ ↦ zsOffDiagCoeff 1 q τ 0) x *ᵥ zsTransform 1 v x 0)
      (Icc 0 1) x) ∧
    zsOffDiagCoeff 1 q (1 / 2) 0 ≠ 0 ∧ zsTransform 1 v (1 / 2) 0 1 ≠ 0 := by
  intro q v
  have hv : ∀ x : ℝ, HasDerivAt (fun τ ↦ v τ 0) (zsMatrix 1 q x 0 *ᵥ v x 0) x := fun x ↦
    hasDerivAt_fin2_iff.mpr
      ⟨(((hasDerivAt_ofReal_id x).const_mul Complex.I).const_sub 1).congr_deriv (by
        simp only [zsMatrix_mulVec_0, v, q, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.ofReal_one, mul_one]; ring_nf; rw [Complex.I_sq]; ring),
       (hasDerivAt_ofReal_id x).congr_deriv (by simp [v, q])⟩
  refine ⟨zs_reduces_to_antidiag 1 q 0 fun x _ ↦ hv x,
    fun x hx ↦ hasDerivWithinAt_zsTransform zero_lt_one 1 q 0
      (fun τ _ ↦ (hv τ).hasDerivWithinAt) hx, ?_, ?_⟩
  · simp [zsOffDiagCoeff_def, q, Complex.exp_ne_zero]
  · simp only [zsTransform_apply_1, v, Matrix.cons_val_one, Matrix.cons_val_zero, mul_ne_zero_iff]
    exact ⟨Complex.exp_ne_zero _, by norm_num⟩

/-- Nonzero Kubelka-Munk sanity check (`K ≡ 1`, `S ≡ 1`, `F = kmConstSol 1 1 ![1, 0]`). -/
theorem km_sanity_nonzero :
    let K : ℝ → ℝ := fun _ ↦ 1
    let S : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ → Fin 2 → ℂ := kmConstSol 1 1 ![1, 0]
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (kmTransformW S F)
      (antidiagMatrix (kmCoeffC2 K S) x *ᵥ kmTransformW S F x) x) ∧
    ContinuousOn (kmTransformW S F) (Icc 0 1) ∧
    kmCoeffC2 K S (1 / 2) ≠ 0 ∧ kmTransformW S F 0 0 ≠ 0 := by
  intro K S F
  have hFc : ContinuousOn F (Icc 0 1) := (continuous_kmConstSol 1 1 ![1, 0]).continuousOn
  have hFd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (kmMatrixA K S x *ᵥ F x) x := fun x _ ↦ by
    dsimp only [F, K, S]; simpa only [kmMatrixA_const] using hasDerivAt_kmConstSol 1 1 ![1, 0] x
  refine ⟨km_reduces_to_antidiag_Ioo zero_lt_one continuousOn_const continuousOn_const hFc hFd,
    continuousOn_kmTransformW zero_lt_one continuousOn_const hFc, ?_, ?_⟩
  · simp only [kmCoeffC2_def, K, S, mul_ne_zero_iff]
    exact ⟨⟨by simp [Complex.I_ne_zero], by norm_num⟩, Complex.exp_ne_zero _⟩
  · simp only [kmTransformW_zero, kmTransformV_def, F, kmConstSol_zero,
      diagTransformP_mulVec_0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, add_zero,
      mul_ne_zero_iff]
    exact ⟨by norm_cast; exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)),
      Complex.I_ne_zero⟩

end Papers.arxiv_2203_07277
