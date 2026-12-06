module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Section 2 Preliminaries: Oda Schwarzian Coefficients and PDE System

This module formalizes the core definitions and integrability framework from Section 2 of
Martin Chuaqui and Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk*
(`arXiv:2208.06934`), proved in Lean under standard Lean axioms.

## Main declarations

* `polydisk`, `polydiskR`, `euclidNorm`: the unit polydisk `ℙ^n`, scaled polydisk `ℙ^n_r`, and
  Euclidean norm on `Fin n → ℂ`.
* `cPartial`, `cPartial2`, `jacMatrix`, `complexJacobian`, `cGrad`, `IsLocallyBiholomorphicOn`:
  complex partial derivatives, Jacobian matrix and determinant, gradient, and local
  biholomorphicity.
* `schwarzianCoeff`, `schwarzianZeroCoeff`, `schwarzianCoeff_symm`, `schwarzianZeroCoeff_symm`,
  `sum_schwarzianCoeff_eq_zero`, `schwarzianZeroCoeff_eq_of_pow_mul`: Oda's multivariate
  Schwarzian coefficients `S^k_{ij} f` and `S^0_{ij} f`, trace-zero identity, and `(n+1)`-st root
  relation.
* `SchwarzianPDE`, `SchwarzianPDE.HolomorphicOn`, `SchwarzianPDE.IsCanonical`,
  `SchwarzianPDE.IsSolution`, `SchwarzianPDE.IsCompletelyIntegrable`,
  `SchwarzianPDE.IsCompletelyIntegrableCanonical`, `schwarzianSystem`,
  `exists_differentiableOn_exp_eq_of_convex`, `exists_differentiableOn_pow_mul_eq_jacobian_zero`,
  `isCompletelyIntegrableCanonical_schwarzianSystem`: overdetermined linear PDE system (2.2),
  global logarithm and `(n+1)`-st root existence on convex open sets, and complete integrability
  in canonical form of the Schwarzian system associated to a locally biholomorphic map.

## Source correspondence

* Section 2 (lines 88–137): Oda Schwarzian coefficients `S^k_{ij} f`, `S^0_{ij} f`, and the
  forward direction of the overdetermined PDE system `(2.2)`.

## Formalization Notes

None in the subset formalized in this module.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Interval Matrix

namespace Papers.arxiv_2208_06934

/-! ### Domains and Euclidean norm -/

/-- The open unit polydisk `ℙ^n = {z : Fin n → ℂ | ‖z‖ < 1}` in `ℂ^n`. -/
@[expose, nolint defsWithUnderscore]
def polydisk (n : ℕ) : Set (Fin n → ℂ) := Metric.ball (0 : Fin n → ℂ) 1

/-- The open `r`-polydisk `{z : Fin n → ℂ | ‖z‖ < r}` in `ℂ^n`. -/
@[expose, nolint defsWithUnderscore]
def polydiskR (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) := Metric.ball (0 : Fin n → ℂ) r

lemma polydisk_def (n : ℕ) : polydisk n = Metric.ball (0 : Fin n → ℂ) 1 := by rfl

lemma polydiskR_def (n : ℕ) (r : ℝ) : polydiskR n r = Metric.ball (0 : Fin n → ℂ) r := by rfl

@[simp] lemma mem_polydisk_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ polydisk n ↔ ∀ i, ‖z i‖ < 1 := by
  simp [polydisk, pi_norm_lt_iff zero_lt_one]

@[simp] lemma mem_polydiskR_iff {n : ℕ} {r : ℝ} (hr : 0 < r) {z : Fin n → ℂ} :
    z ∈ polydiskR n r ↔ ∀ i, ‖z i‖ < r := by
  simp [polydiskR, pi_norm_lt_iff hr]

lemma isOpen_polydisk (n : ℕ) : IsOpen (polydisk n) := isOpen_ball

lemma isOpen_polydiskR (n : ℕ) (r : ℝ) : IsOpen (polydiskR n r) := isOpen_ball

lemma convex_polydisk (n : ℕ) : Convex ℝ (polydisk n) := convex_ball 0 1

lemma convex_polydiskR (n : ℕ) (r : ℝ) : Convex ℝ (polydiskR n r) := convex_ball 0 r

lemma zero_mem_polydisk (n : ℕ) : (0 : Fin n → ℂ) ∈ polydisk n :=
  mem_ball_self zero_lt_one

lemma zero_mem_polydiskR {n : ℕ} {r : ℝ} (hr : 0 < r) : (0 : Fin n → ℂ) ∈ polydiskR n r :=
  mem_ball_self hr

@[simp] lemma polydiskR_one (n : ℕ) : polydiskR n 1 = polydisk n := by
  simp [polydisk, polydiskR]

lemma polydiskR_subset_polydisk {n : ℕ} {r : ℝ} (hr : r ≤ 1) : polydiskR n r ⊆ polydisk n :=
  ball_subset_ball hr

/-- The Euclidean norm `|v| = √(∑ i, ‖v i‖^2)` on `Fin n → ℂ`. -/
@[expose, nolint defsWithUnderscore]
def euclidNorm {n : ℕ} (v : Fin n → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

lemma euclidNorm_def {n : ℕ} (v : Fin n → ℂ) :
    euclidNorm v = Real.sqrt (∑ i, ‖v i‖ ^ 2) := by rfl

@[simp] lemma euclidNorm_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

@[simp] lemma euclidNorm_sq {n : ℕ} (v : Fin n → ℂ) :
    euclidNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma euclidNorm_eq_norm_toLp {n : ℕ} (v : Fin n → ℂ) :
    euclidNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]

@[simp] lemma euclidNorm_zero (n : ℕ) : euclidNorm (0 : Fin n → ℂ) = 0 := by
  simp [euclidNorm]

@[simp] lemma euclidNorm_eq_zero {n : ℕ} {v : Fin n → ℂ} : euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm_eq_norm_toLp, norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i) h,
    fun h ↦ by subst h; rfl⟩

@[simp] lemma euclidNorm_smul {n : ℕ} (c : ℂ) (v : Fin n → ℂ) :
    euclidNorm (c • v) = ‖c‖ * euclidNorm v := by
  rw [euclidNorm_eq_norm_toLp, show WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v by rfl,
    norm_smul, ← euclidNorm_eq_norm_toLp]

@[simp] lemma euclidNorm_neg {n : ℕ} (v : Fin n → ℂ) : euclidNorm (-v) = euclidNorm v := by
  simp [euclidNorm]

lemma euclidNorm_add_le {n : ℕ} (u v : Fin n → ℂ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  rw [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma norm_apply_le_euclidNorm {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    ‖v i‖ ≤ euclidNorm v := by
  rw [euclidNorm_def]
  exact Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i))

lemma norm_le_euclidNorm {n : ℕ} (v : Fin n → ℂ) : ‖v‖ ≤ euclidNorm v :=
  (pi_norm_le_iff_of_nonneg (euclidNorm_nonneg v)).2 (norm_apply_le_euclidNorm v)

lemma euclidNorm_le_sqrt_mul_norm {n : ℕ} (v : Fin n → ℂ) :
    euclidNorm v ≤ Real.sqrt n * ‖v‖ := by
  rw [euclidNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖v i‖ ^ 2
      ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        gcongr; exact norm_le_pi_norm v i
    _ = (n : ℝ) * ‖v‖ ^ 2 := by simp

@[simp] lemma euclidNorm_pi_single {n : ℕ} (i : Fin n) (c : ℂ) :
    euclidNorm (Pi.single i c : Fin n → ℂ) = ‖c‖ := by
  rw [euclidNorm_def]
  have hsum : (∑ x : Fin n, ‖(Pi.single i c : Fin n → ℂ) x‖ ^ 2) = ‖c‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_sq (norm_nonneg c)]

lemma norm_dotProduct_le_euclidNorm {n : ℕ} (u v : Fin n → ℂ) :
    ‖∑ i, u i * v i‖ ≤ euclidNorm u * euclidNorm v := by
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun i ↦ u i * v i)
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

lemma euclidNorm_mulVec_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    euclidNorm (A *ᵥ v) ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * euclidNorm v := by
  rw [euclidNorm_def, euclidNorm_def, ← Real.sqrt_mul
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2
      ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h : ‖(A *ᵥ v) i‖ ≤ euclidNorm (fun j ↦ A i j) * euclidNorm v := by
          simpa [Matrix.mulVec, dotProduct] using norm_dotProduct_le_euclidNorm (fun j ↦ A i j) v
        have hsq : ‖(A *ᵥ v) i‖ ^ 2 ≤ (euclidNorm (fun j ↦ A i j) * euclidNorm v) ^ 2 := by
          gcongr
        rw [mul_pow, euclidNorm_sq, euclidNorm_sq] at hsq
        exact hsq
    _ = (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := (Finset.sum_mul _ _ _).symm

/-! ### Partial derivatives, Jacobian, and local biholomorphicity -/

/-- First complex partial derivative `∂_i f(z) = Df(z)(e_i)`. -/
@[expose, nolint defsWithUnderscore]
def cPartial {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin n) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) : E :=
  fderiv ℂ f z (Pi.single i 1)

/-- Second complex partial derivative `∂_i ∂_j f(z) = ∂_i (∂_j f)(z)`. -/
@[expose, nolint defsWithUnderscore]
def cPartial2 {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i j : Fin n) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) : E :=
  cPartial i (cPartial j f) z

/-- The `n × n` complex Jacobian matrix `(Df(z))_{l j} = ∂_j f_l(z)`. -/
@[expose, nolint defsWithUnderscore]
def jacMatrix {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l j ↦ cPartial j (fun w ↦ f w l) z

/-- The complex Jacobian determinant `J_f(z) = det(Df(z))`. -/
@[expose, nolint defsWithUnderscore]
def complexJacobian {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℂ :=
  (jacMatrix f z).det

/-- The complex gradient `∇u(z) = (∂_1 u(z), ..., ∂_n u(z))`. -/
@[expose, nolint defsWithUnderscore]
def cGrad {n : ℕ} (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ cPartial i u z

/-- A map `f : (Fin n → ℂ) → (Fin n → ℂ)` is locally biholomorphic on `Ω` if it is complex
differentiable on `Ω` and has invertible complex Jacobian at every point of `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyBiholomorphicOn {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (Ω : Set (Fin n → ℂ)) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, IsUnit (jacMatrix f z).det

lemma cPartial_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin n) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    cPartial i f z = fderiv ℂ f z (Pi.single i 1) := by rfl

lemma cPartial2_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i j : Fin n) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    cPartial2 i j f z = cPartial i (cPartial j f) z := by rfl

@[simp] lemma jacMatrix_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ)
    (l j : Fin n) : jacMatrix f z l j = cPartial j (fun w ↦ f w l) z := by rfl

lemma complexJacobian_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    complexJacobian f z = (jacMatrix f z).det := by rfl

@[simp] lemma cGrad_apply {n : ℕ} (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (i : Fin n) :
    cGrad u z i = cPartial i u z := by rfl

lemma isLocallyBiholomorphicOn_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (Ω : Set (Fin n → ℂ)) :
    IsLocallyBiholomorphicOn f Ω =
      (DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, IsUnit (jacMatrix f z).det) := by rfl

@[simp] lemma isLocallyBiholomorphicOn_iff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (Ω : Set (Fin n → ℂ)) :
    IsLocallyBiholomorphicOn f Ω ↔
      DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, complexJacobian f z ≠ 0 := by
  simp [IsLocallyBiholomorphicOn, complexJacobian, isUnit_iff_ne_zero]

section CalculusHelpers

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma cPartial_eq_deriv_update {f : (Fin n → ℂ) → E} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (i : Fin n) :
    cPartial i f z = deriv (fun s ↦ f (update z i s)) (z i) := by
  have hf' : HasFDerivAt f (fderiv ℂ f z) (update z i (z i)) := by
    rw [update_eq_self]; exact hf.hasFDerivAt
  have hline := (hf'.comp (z i) (hasFDerivAt_update z (i := i) (z i))).hasDerivAt
  refine (hline.deriv.trans ?_).symm
  simp only [cPartial, ContinuousLinearMap.comp_apply]
  congr 1; ext j; by_cases hj : j = i <;> simp [hj]

lemma fderiv_apply_eq_sum_cPartial (f : (Fin n → ℂ) → E) (z v : Fin n → ℂ) :
    fderiv ℂ f z v = ∑ i, v i • cPartial i f z := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, cPartial]

lemma cPartial_apply_coord {f : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (l j : Fin n) :
    cPartial j (fun w ↦ f w l) z = fderiv ℂ f z (Pi.single j 1) l := by
  have h : HasFDerivAt (fun w ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l)
      (f w)) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l).comp
      (fderiv ℂ f z)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l).hasFDerivAt.comp z
      hf.hasFDerivAt
  change fderiv ℂ (fun w ↦ f w l) z (Pi.single j 1) = _
  rw [show (fun w ↦ f w l) = fun w ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l) (f w) from rfl,
    h.fderiv]
  rfl

lemma jacMatrix_mulVec {f : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (v : Fin n → ℂ) :
    jacMatrix f z *ᵥ v = fderiv ℂ f z v := by
  ext l
  rw [Matrix.mulVec, dotProduct, fderiv_apply_eq_sum_cPartial f z v, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacMatrix_apply, cPartial_apply_coord hf l j, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma jacMatrix_id (z : Fin n → ℂ) : jacMatrix id z = 1 := by
  ext l j
  have h : (fun w : Fin n → ℂ ↦ id w l) =
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l) := rfl
  rw [jacMatrix_apply, cPartial, h, ContinuousLinearMap.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

lemma fderiv_eq_id_iff_jacMatrix_eq_one {f : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) :
    fderiv ℂ f z = ContinuousLinearMap.id ℂ (Fin n → ℂ) ↔ jacMatrix f z = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext l j
    simp [jacMatrix, cPartial_apply_coord hf, h, Matrix.one_apply, Pi.single_apply]
  · ext v l; have hv := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M *ᵥ v) l) h
    simpa [jacMatrix_mulVec hf] using hv

lemma jacMatrix_comp {f g : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) :
    jacMatrix (g ∘ f) z = jacMatrix g (f z) * jacMatrix f z := by
  ext l j
  have hcomp : fderiv ℂ (g ∘ f) z = (fderiv ℂ g (f z)).comp (fderiv ℂ f z) :=
    fderiv_comp z hg hf
  have hmul : (jacMatrix g (f z) * jacMatrix f z) l j =
      ((jacMatrix g (f z) * jacMatrix f z) *ᵥ Pi.single j 1) l := by
    simp [Matrix.mulVec_single, Matrix.mul_apply]
  rw [hmul, ← Matrix.mulVec_mulVec, jacMatrix_mulVec hf, jacMatrix_mulVec hg,
    jacMatrix_apply, cPartial_apply_coord (hg.comp z hf), hcomp, ContinuousLinearMap.comp_apply]

lemma complexJacobian_comp {f g : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) :
    complexJacobian (g ∘ f) z = complexJacobian g (f z) * complexJacobian f z := by
  rw [complexJacobian, jacMatrix_comp hg hf, Matrix.det_mul]; rfl

lemma differentiableOn_cPartial [CompleteSpace E] {f : (Fin n → ℂ) → E} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (i : Fin n) :
    DifferentiableOn ℂ (cPartial i f) Ω := by
  have han : AnalyticOnNhd ℂ f Ω := hf.analyticOnNhd_of_finiteDimensional hΩ
  exact (han.fderiv_of_isOpen hΩ).differentiableOn.clm_apply
    (differentiableOn_const (Pi.single i 1))

lemma contDiffAt_of_differentiableOn [CompleteSpace E] {f : (Fin n → ℂ) → E}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ}
    (hz : z ∈ Ω) (m : WithTop ℕ∞) : ContDiffAt ℂ m f z :=
  ((hf.analyticOnNhd_of_finiteDimensional hΩ).contDiffOn_of_completeSpace.contDiffAt
    (hΩ.mem_nhds hz)).of_le le_top

lemma cPartial2_eq_sndFDeriv [CompleteSpace E] {f : (Fin n → ℂ) → E} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (i j : Fin n) :
    cPartial2 i j f z = fderiv ℂ (fderiv ℂ f) z (Pi.single i 1) (Pi.single j 1) := by
  have hcd := contDiffAt_of_differentiableOn hΩ hf hz 2
  have hD : DifferentiableAt ℂ (fderiv ℂ f) z := (hcd.hasFDerivAt_fderiv le_rfl).differentiableAt
  rw [cPartial2, cPartial_def, ← TauCeti.fderiv_clm_apply_const_apply hD]
  rfl

lemma cPartial2_comm [CompleteSpace E] {f : (Fin n → ℂ) → E} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (i j : Fin n) :
    cPartial2 i j f z = cPartial2 j i f z := by
  rw [cPartial2_eq_sndFDeriv hΩ hf hz, cPartial2_eq_sndFDeriv hΩ hf hz]
  exact ((contDiffAt_of_differentiableOn hΩ hf hz 2).isSymmSndFDerivAt (by simp)).eq _ _

lemma cPartial_congr {f g : (Fin n → ℂ) → E} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hfg : EqOn f g Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (i : Fin n) :
    cPartial i f z = cPartial i g z := by
  have hev : f =ᶠ[𝓝 z] g := hfg.eventuallyEq_of_mem (hΩ.mem_nhds hz)
  simp [cPartial, hev.fderiv_eq]

lemma cPartial2_congr {f g : (Fin n → ℂ) → E} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hfg : EqOn f g Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (i j : Fin n) :
    cPartial2 i j f z = cPartial2 i j g z := by
  have hev : f =ᶠ[𝓝 z] g := hfg.eventuallyEq_of_mem (hΩ.mem_nhds hz)
  have hev1 : cPartial j f =ᶠ[𝓝 z] cPartial j g :=
    (Filter.EventuallyEq.fderiv (𝕜 := ℂ) hev).mono fun w hw ↦ by
      simp [cPartial, hw]
  simp [cPartial2, cPartial, hev1.fderiv_eq]

lemma cPartial_add {f g : (Fin n → ℂ) → E} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : Fin n) :
    cPartial i (fun w ↦ f w + g w) z = cPartial i f z + cPartial i g z := by
  simp [cPartial, fderiv_fun_add hf hg]

lemma cPartial_sub {f g : (Fin n → ℂ) → E} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : Fin n) :
    cPartial i (fun w ↦ f w - g w) z = cPartial i f z - cPartial i g z := by
  simp [cPartial, fderiv_fun_sub hf hg]

lemma cPartial_const_mul {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (c : ℂ) (i : Fin n) :
    cPartial i (fun w ↦ c * f w) z = c * cPartial i f z := by
  change fderiv ℂ (c • f) z (Pi.single i 1) = _
  rw [fderiv_const_smul_field]
  simp [cPartial]

lemma cPartial_mul {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : Fin n) :
    cPartial i (fun w ↦ f w * g w) z = cPartial i f z * g z + f z * cPartial i g z := by
  simp [cPartial, fderiv_fun_mul hf hg]; ring

lemma cPartial_comp {f : (Fin n → ℂ) → (Fin n → ℂ)} {g : (Fin n → ℂ) → E} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) (i : Fin n) :
    cPartial i (g ∘ f) z = ∑ l, cPartial i (fun w ↦ f w l) z • cPartial l g (f z) := by
  rw [cPartial, fderiv_comp z hg hf, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_sum_cPartial g (f z)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [cPartial_apply_coord hf l i, cPartial]

lemma differentiableOn_jacMatrix {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (l j : Fin n) :
    DifferentiableOn ℂ (fun z ↦ jacMatrix f z l j) Ω :=
  differentiableOn_cPartial hΩ (fun z hz ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
      l).differentiableAt.comp_differentiableWithinAt z (hf z hz)) j

lemma differentiableOn_complexJacobian {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (complexJacobian f) Ω := by
  intro z hz
  change DifferentiableWithinAt ℂ (fun w ↦ (Matrix.of (fun l j ↦ jacMatrix f w l j)).det) Ω z
  simp_rw [Matrix.det_apply]
  refine DifferentiableWithinAt.fun_sum fun σ _ ↦ DifferentiableWithinAt.const_smul ?_ _
  have hprod : ∀ s : Finset (Fin n),
      DifferentiableWithinAt ℂ (fun w ↦ ∏ i ∈ s, jacMatrix f w (σ i) i) Ω z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiableWithinAt_const]
    | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (differentiableOn_jacMatrix hΩ hf (σ a) a z hz).fun_mul ih
  exact hprod Finset.univ

section MatrixDetDeriv

open scoped Matrix.Norms.Operator

lemma cPartial_complexJacobian_div {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω)
    (hJ : IsUnit (jacMatrix f z).det) (i : Fin n) :
    cPartial i (complexJacobian f) z / complexJacobian f z =
      ∑ k, ∑ l, cPartial2 i k (fun w ↦ f w l) z * (jacMatrix f z)⁻¹ k l := by
  let rowsToMat : (Fin n → Fin n → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℂ).toLinearMap
      cont := (continuous_id : Continuous (fun M : Fin n → Fin n → ℂ ↦ M)).matrixOf }
  have hpi : DifferentiableAt ℂ (fun w l j ↦ jacMatrix f w l j) z :=
    differentiableAt_pi.mpr fun l ↦ differentiableAt_pi.mpr fun j ↦
      (differentiableOn_jacMatrix hΩ hf l j).differentiableAt (hΩ.mem_nhds hz)
  have hmat_at : DifferentiableAt ℂ (jacMatrix f) z := rowsToMat.differentiableAt.comp z hpi
  have hdet := (Matrix.hasFDerivAt_det hJ).comp z hmat_at.hasFDerivAt
  have hval : cPartial i (complexJacobian f) z =
      (jacMatrix f z).det *
        ((jacMatrix f z)⁻¹ * fderiv ℂ (jacMatrix f) z (Pi.single i 1)).trace := by
    have hdet' : HasFDerivAt (fun w ↦ (jacMatrix f w).det)
        ((fderiv ℂ Matrix.det (jacMatrix f z)).comp (fderiv ℂ (jacMatrix f) z)) z :=
      (Matrix.hasFDerivAt_det hJ).fderiv ▸ hdet
    change fderiv ℂ (fun w ↦ (jacMatrix f w).det) z (Pi.single i 1) = _
    rw [hdet'.fderiv, ContinuousLinearMap.comp_apply, Matrix.fderiv_det_apply hJ]
  have hJne : complexJacobian f z ≠ 0 := hJ.ne_zero
  rw [hval, complexJacobian_def]
  have hcancel : (jacMatrix f z).det *
      ((jacMatrix f z)⁻¹ * fderiv ℂ (jacMatrix f) z (Pi.single i 1)).trace /
      (jacMatrix f z).det =
      ((jacMatrix f z)⁻¹ * fderiv ℂ (jacMatrix f) z (Pi.single i 1)).trace :=
    mul_div_cancel_left₀ _ hJne
  rw [hcancel, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hentry : fderiv ℂ (jacMatrix f) z (Pi.single i 1) l k =
      cPartial2 i k (fun w ↦ f w l) z := by
    let matToRows : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → Fin n → ℂ) :=
      { toLinearMap := (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
        cont := continuous_id }
    let proj_kl : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ Fin n → ℂ) l).comp matToRows)
    have hp : HasFDerivAt (fun w ↦ proj_kl (jacMatrix f w))
        (proj_kl.comp (fderiv ℂ (jacMatrix f) z)) z :=
      proj_kl.hasFDerivAt.comp z hmat_at.hasFDerivAt
    change _ = fderiv ℂ (fun w ↦ jacMatrix f w l k) z (Pi.single i 1)
    have hpeq : (fun w ↦ proj_kl (jacMatrix f w)) = fun w ↦ jacMatrix f w l k := rfl
    rw [← hpeq, hp.fderiv]; rfl
  rw [hentry, mul_comm]

end MatrixDetDeriv

lemma isLocallyBiholomorphicOn_iff_isInvertible {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) :
    IsLocallyBiholomorphicOn f Ω ↔
      DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, (fderiv ℂ f z).IsInvertible := by
  refine ⟨fun ⟨hf, hdet⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩, fun ⟨hf, hinv⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · have hfz := hf.differentiableAt (hΩ.mem_nhds hz)
    let M := (jacMatrix f z)⁻¹
    have hMl : M * jacMatrix f z = 1 := Matrix.nonsing_inv_mul _ (hdet z hz)
    have hMr : jacMatrix f z * M = 1 := Matrix.mul_nonsing_inv _ (hdet z hz)
    let e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fderiv ℂ f z
          invFun := fun w ↦ M *ᵥ w
          left_inv := fun v ↦ by
            change M *ᵥ fderiv ℂ f z v = v
            rw [← jacMatrix_mulVec hfz, Matrix.mulVec_mulVec, hMl, Matrix.one_mulVec]
          right_inv := fun w ↦ by
            change fderiv ℂ f z (M *ᵥ w) = w
            rw [← jacMatrix_mulVec hfz, Matrix.mulVec_mulVec, hMr, Matrix.one_mulVec]
          map_add' := fun x y ↦ map_add _ x y
          map_smul' := fun c x ↦ map_smul _ c x }
    exact ⟨e, rfl⟩
  · obtain ⟨e, he⟩ := hinv z hz
    have hfz := hf.differentiableAt (hΩ.mem_nhds hz)
    let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun l j ↦ e.symm (Pi.single j 1) l
    have hNM : N * jacMatrix f z = 1 := by
      ext i j
      have hv : e.symm (fderiv ℂ f z (Pi.single j 1)) i =
          (Pi.single j (1 : ℂ) : Fin n → ℂ) i := by
        rw [← he]; exact congrArg (fun v : Fin n → ℂ ↦ v i) (e.symm_apply_apply _)
      have hlin : ∀ w : Fin n → ℂ, e.symm w i = ∑ l, N i l * w l := fun w ↦ by
        have hw : w = ∑ l, w l • Pi.single l (1 : ℂ) := by ext m; simp [Pi.single_apply]
        conv_lhs => rw [hw, map_sum]
        simp [N, Finset.sum_apply, mul_comm]
      have hjac_col : ∀ l, jacMatrix f z l j = fderiv ℂ f z (Pi.single j 1) l := fun l ↦ by
        rw [jacMatrix_apply, cPartial_apply_coord hfz l j]
      rw [Matrix.mul_apply, Matrix.one_apply]
      calc ∑ x, N i x * jacMatrix f z x j
          = ∑ x, N i x * fderiv ℂ f z (Pi.single j 1) x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hjac_col x]
        _ = e.symm (fderiv ℂ f z (Pi.single j 1)) i := (hlin _).symm
        _ = (Pi.single j (1 : ℂ) : Fin n → ℂ) i := hv
        _ = if i = j then 1 else 0 := by simp [Pi.single_apply]
    exact Matrix.isUnit_det_of_left_inverse hNM

lemma isLocallyBiholomorphicOn_comp {f g : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω₁ Ω₂ : Set (Fin n → ℂ)} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hg : IsLocallyBiholomorphicOn g Ω₂) (hf : IsLocallyBiholomorphicOn f Ω₁)
    (hmap : MapsTo f Ω₁ Ω₂) :
    IsLocallyBiholomorphicOn (g ∘ f) Ω₁ := by
  rw [isLocallyBiholomorphicOn_iff] at hf hg ⊢
  refine ⟨hg.1.comp hf.1 hmap, fun z hz ↦ ?_⟩
  rw [complexJacobian_comp (hg.1.differentiableAt (hΩ₂.mem_nhds (hmap hz)))
    (hf.1.differentiableAt (hΩ₁.mem_nhds hz))]
  exact mul_ne_zero (hg.2 _ (hmap hz)) (hf.2 z hz)

end CalculusHelpers

/-! ### Oda's Multivariate Schwarzian Derivatives -/

/-- Oda's multivariate Schwarzian coefficients `S^k_{ij} f(z)`. -/
@[nolint defsWithUnderscore]
def schwarzianCoeff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (k i j : Fin n) (z : Fin n → ℂ) : ℂ :=
  ∑ l, cPartial2 i j (fun w ↦ f w l) z * (jacMatrix f z)⁻¹ k l -
    (1 / ((n : ℂ) + 1)) *
      ((if k = i then (1 : ℂ) else 0) * (cPartial j (complexJacobian f) z / complexJacobian f z) +
       (if k = j then (1 : ℂ) else 0) * (cPartial i (complexJacobian f) z / complexJacobian f z))

/-- The auxiliary Schwarzian coefficient `S^0_{ij} f(z)`, written branch-independently in terms
of `J_f` and `S^k_{ij} f`. -/
@[nolint defsWithUnderscore]
def schwarzianZeroCoeff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (i j : Fin n) (z : Fin n → ℂ) : ℂ :=
  -(1 / ((n : ℂ) + 1)) * (cPartial2 i j (complexJacobian f) z / complexJacobian f z) +
    ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 *
      (cPartial i (complexJacobian f) z * cPartial j (complexJacobian f) z /
        (complexJacobian f z) ^ 2) +
    (1 / ((n : ℂ) + 1)) *
      ∑ k, (cPartial k (complexJacobian f) z / complexJacobian f z) * schwarzianCoeff f k i j z

lemma schwarzianCoeff_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (k i j : Fin n) (z : Fin n → ℂ) :
    schwarzianCoeff f k i j z =
      ∑ l, cPartial2 i j (fun w ↦ f w l) z * (jacMatrix f z)⁻¹ k l -
        (1 / ((n : ℂ) + 1)) *
          ((if k = i then (1 : ℂ) else 0) *
            (cPartial j (complexJacobian f) z / complexJacobian f z) +
           (if k = j then (1 : ℂ) else 0) *
            (cPartial i (complexJacobian f) z / complexJacobian f z)) := by rfl

lemma schwarzianZeroCoeff_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (i j : Fin n) (z : Fin n → ℂ) :
    schwarzianZeroCoeff f i j z =
      -(1 / ((n : ℂ) + 1)) * (cPartial2 i j (complexJacobian f) z / complexJacobian f z) +
        ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 *
          (cPartial i (complexJacobian f) z * cPartial j (complexJacobian f) z /
            (complexJacobian f z) ^ 2) +
        (1 / ((n : ℂ) + 1)) *
          ∑ k, (cPartial k (complexJacobian f) z / complexJacobian f z) *
            schwarzianCoeff f k i j z := by rfl

lemma schwarzianCoeff_symm {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω)
    (k i j : Fin n) : schwarzianCoeff f k i j z = schwarzianCoeff f k j i z := by
  rw [schwarzianCoeff_def, schwarzianCoeff_def]
  have h2 : ∀ l, cPartial2 i j (fun w ↦ f w l) z = cPartial2 j i (fun w ↦ f w l) z := fun l ↦
    cPartial2_comm hΩ (fun w hw ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
        l).differentiableAt.comp_differentiableWithinAt w (hf w hw)) hz i j
  simp_rw [h2]
  ring

lemma schwarzianZeroCoeff_symm {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω)
    (i j : Fin n) : schwarzianZeroCoeff f i j z = schwarzianZeroCoeff f j i z := by
  rw [schwarzianZeroCoeff_def, schwarzianZeroCoeff_def]
  have h2 : cPartial2 i j (complexJacobian f) z = cPartial2 j i (complexJacobian f) z :=
    cPartial2_comm hΩ (differentiableOn_complexJacobian hΩ hf) hz i j
  have hs : ∀ k, schwarzianCoeff f k i j z = schwarzianCoeff f k j i z :=
    fun k ↦ schwarzianCoeff_symm hΩ hf hz k i j
  simp_rw [h2, hs]
  ring

lemma sum_schwarzianCoeff_eq_zero {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω)
    (hJ : IsUnit (jacMatrix f z).det) (i : Fin n) :
    ∑ j, schwarzianCoeff f j i j z = 0 := by
  simp only [schwarzianCoeff_def, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← cPartial_complexJacobian_div hΩ hf hz hJ i]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn1]
  ring

lemma schwarzianCoeff_congr {n : ℕ} {f g : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hfg : EqOn f g Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (k i j : Fin n) :
    schwarzianCoeff f k i j z = schwarzianCoeff g k i j z := by
  have hJ_ev : complexJacobian f =ᶠ[𝓝 z] complexJacobian g := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    rw [complexJacobian_def, complexJacobian_def]
    congr 1
    ext l m
    exact cPartial_congr hΩ (fun x hx ↦ congrArg (fun u : Fin n → ℂ ↦ u l) (hfg hx)) hw m
  have hjac : jacMatrix f z = jacMatrix g z := by
    ext l m
    exact cPartial_congr hΩ (fun w hw ↦ congrArg (fun u : Fin n → ℂ ↦ u l) (hfg hw)) hz m
  have h2 : ∀ l, cPartial2 i j (fun w ↦ f w l) z = cPartial2 i j (fun w ↦ g w l) z := fun l ↦
    cPartial2_congr hΩ (fun w hw ↦ congrArg (fun u : Fin n → ℂ ↦ u l) (hfg hw)) hz i j
  have hJ1 : ∀ m, cPartial m (complexJacobian f) z = cPartial m (complexJacobian g) z := fun m ↦
    by simp [cPartial, hJ_ev.fderiv_eq]
  have hJ0 : complexJacobian f z = complexJacobian g z := hJ_ev.eq_of_nhds
  simp_rw [schwarzianCoeff_def, h2, hjac, hJ1, hJ0]

lemma differentiableOn_schwarzianCoeff {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω) (k i j : Fin n) :
    DifferentiableOn ℂ (schwarzianCoeff f k i j) Ω := by
  have hfd := hf.1
  have hJdiff := differentiableOn_complexJacobian hΩ hfd
  have hJne : ∀ z ∈ Ω, complexJacobian f z ≠ 0 := fun z hz ↦ (hf.2 z hz).ne_zero
  intro z hz
  have h2 : ∀ l, DifferentiableWithinAt ℂ (fun w ↦ cPartial2 i j (fun x ↦ f x l) w) Ω z :=
    fun l ↦ differentiableOn_cPartial hΩ (differentiableOn_cPartial hΩ (fun w hw ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
        l).differentiableAt.comp_differentiableWithinAt w (hfd w hw)) j) i z hz
  have hinv_kl : ∀ l, DifferentiableWithinAt ℂ (fun w ↦ (jacMatrix f w)⁻¹ k l) Ω z := by
    intro l
    have hadj : (fun w ↦ (jacMatrix f w)⁻¹ k l) =
        fun w ↦ (complexJacobian f w)⁻¹ * (jacMatrix f w).adjugate k l := by
      ext w; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
        complexJacobian_def]
    have hadj_diff : DifferentiableWithinAt ℂ (fun w ↦ (jacMatrix f w).adjugate k l) Ω z := by
      have hmat : ∀ w, (jacMatrix f w).adjugate k l =
          ((jacMatrix f w).updateRow l (Pi.single k 1)).det := fun w ↦
        Matrix.adjugate_apply (jacMatrix f w) k l
      simp_rw [hmat, Matrix.det_apply]
      refine DifferentiableWithinAt.fun_sum fun σ _ ↦ DifferentiableWithinAt.const_smul ?_ _
      have hprod : ∀ s : Finset (Fin n),
          DifferentiableWithinAt ℂ
            (fun w ↦ ∏ m ∈ s, (jacMatrix f w).updateRow l (Pi.single k 1) (σ m) m) Ω z := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [differentiableWithinAt_const]
        | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            have ha_diff : DifferentiableWithinAt ℂ
                (fun w ↦ (jacMatrix f w).updateRow l (Pi.single k 1) (σ a) a) Ω z := by
              by_cases hm : σ a = l
              · simp [Matrix.updateRow_apply, hm, differentiableWithinAt_const]
              · simpa [Matrix.updateRow_apply, hm] using
                  differentiableOn_jacMatrix hΩ hfd (σ a) a z hz
            exact ha_diff.fun_mul ih
      exact hprod Finset.univ
    rw [hadj]
    exact ((hJdiff z hz).inv (hJne z hz)).fun_mul hadj_diff
  have hsum := DifferentiableWithinAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
    (h2 l).fun_mul (hinv_kl l)
  have hlog : ∀ m, DifferentiableWithinAt ℂ
      (fun w ↦ cPartial m (complexJacobian f) w / complexJacobian f w) Ω z := fun m ↦ by
    have hm : DifferentiableWithinAt ℂ
        (fun w ↦ cPartial m (complexJacobian f) w * (complexJacobian f w)⁻¹) Ω z :=
      (differentiableOn_cPartial hΩ hJdiff m z hz).fun_mul ((hJdiff z hz).inv (hJne z hz))
    simpa only [div_eq_mul_inv] using hm
  exact hsum.fun_sub (DifferentiableWithinAt.const_mul
    (((differentiableWithinAt_const _).fun_mul (hlog j)).fun_add
      ((differentiableWithinAt_const _).fun_mul (hlog i))) _)

lemma differentiableOn_schwarzianZeroCoeff {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω) (i j : Fin n) :
    DifferentiableOn ℂ (schwarzianZeroCoeff f i j) Ω := by
  have hfd := hf.1
  have hJdiff := differentiableOn_complexJacobian hΩ hfd
  have hJne : ∀ z ∈ Ω, complexJacobian f z ≠ 0 := fun z hz ↦ (hf.2 z hz).ne_zero
  intro z hz
  have hJ1 : ∀ m, DifferentiableWithinAt ℂ (cPartial m (complexJacobian f)) Ω z :=
    fun m ↦ differentiableOn_cPartial hΩ hJdiff m z hz
  have hJ2 : DifferentiableWithinAt ℂ (cPartial2 i j (complexJacobian f)) Ω z :=
    differentiableOn_cPartial hΩ (differentiableOn_cPartial hΩ hJdiff j) i z hz
  have hinv1 : DifferentiableWithinAt ℂ (fun w ↦ (complexJacobian f w)⁻¹) Ω z :=
    (hJdiff z hz).inv (hJne z hz)
  have hinv2 : DifferentiableWithinAt ℂ (fun w ↦ (complexJacobian f w ^ 2)⁻¹) Ω z :=
    ((hJdiff z hz).pow 2).inv (pow_ne_zero 2 (hJne z hz))
  have ht1 : DifferentiableWithinAt ℂ
      (fun w ↦ -(1 / ((n : ℂ) + 1)) * (cPartial2 i j (complexJacobian f) w /
        complexJacobian f w)) Ω z := by
    have hmul : DifferentiableWithinAt ℂ (fun w ↦ -(1 / ((n : ℂ) + 1)) *
        (cPartial2 i j (complexJacobian f) w * (complexJacobian f w)⁻¹)) Ω z :=
      (hJ2.fun_mul hinv1).const_mul (-(1 / ((n : ℂ) + 1)))
    simpa only [div_eq_mul_inv] using hmul
  have ht2 : DifferentiableWithinAt ℂ
      (fun w ↦ ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 *
        (cPartial i (complexJacobian f) w * cPartial j (complexJacobian f) w /
          (complexJacobian f w) ^ 2)) Ω z := by
    have hmul : DifferentiableWithinAt ℂ (fun w ↦ ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 *
        ((cPartial i (complexJacobian f) w * cPartial j (complexJacobian f) w) *
          (complexJacobian f w ^ 2)⁻¹)) Ω z :=
      (((hJ1 i).fun_mul (hJ1 j)).fun_mul hinv2).const_mul (((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2)
    simpa only [div_eq_mul_inv] using hmul
  have ht3 : DifferentiableWithinAt ℂ
      (fun w ↦ (1 / ((n : ℂ) + 1)) *
        ∑ k, (cPartial k (complexJacobian f) w / complexJacobian f w) *
          schwarzianCoeff f k i j w) Ω z := by
    refine DifferentiableWithinAt.const_mul (DifferentiableWithinAt.fun_sum fun k _ ↦ ?_) _
    have hq : DifferentiableWithinAt ℂ
        (fun w ↦ cPartial k (complexJacobian f) w / complexJacobian f w) Ω z := by
      simpa only [div_eq_mul_inv] using (hJ1 k).fun_mul hinv1
    exact hq.fun_mul (differentiableOn_schwarzianCoeff hΩ hf k i j z hz)
  exact (ht1.fun_add ht2).fun_add ht3

/-- Relation between `S^0_{ij} f` and any local `(n+1)`-st root `u_0` satisfying
`u_0(w)^(n+1) * J_f(w) = c` (`c ≠ 0`):
`S^0_{ij} f(z) = u_0(z)⁻¹ * (∂_i ∂_j u_0(z) - ∑ k, ∂_k u_0(z) * S^k_{ij} f(z))`. -/
lemma schwarzianZeroCoeff_eq_of_pow_mul {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ Ω) {c : ℂ} (hc : c ≠ 0)
    (hpow : ∀ w ∈ Ω, u₀ w ^ (n + 1) * complexJacobian f w = c)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (i j : Fin n) :
    schwarzianZeroCoeff f i j z =
      (u₀ z)⁻¹ * (cPartial2 i j u₀ z - ∑ k, cPartial k u₀ z * schwarzianCoeff f k i j z) := by
  have hu₀z : u₀ z ≠ 0 := by
    intro h0; have := hpow z hz; simp [h0] at this; exact hc this.symm
  have hJz : complexJacobian f z ≠ 0 := by
    intro h0; have := hpow z hz; simp [h0] at this; exact hc this.symm
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hJdiff := differentiableOn_complexJacobian hΩ hf
  have hdu : ∀ w ∈ Ω, ∀ m, u₀ w ≠ 0 →
      cPartial m u₀ w * ((n : ℂ) + 1) * complexJacobian f w =
        -(u₀ w * cPartial m (complexJacobian f) w) := by
    intro w hw m huw
    have hu_at := hu₀.differentiableAt (hΩ.mem_nhds hw)
    have hJ_at := hJdiff.differentiableAt (hΩ.mem_nhds hw)
    have hup : HasFDerivAt (fun x ↦ u₀ x ^ (n + 1))
        ((((n + 1 : ℕ) : ℂ) * u₀ w ^ n) • fderiv ℂ u₀ w) w := by
      simpa [nsmul_eq_mul] using hu_at.hasFDerivAt.pow (n + 1)
    have heq : (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) =ᶠ[𝓝 w] fun _ ↦ c :=
      eventually_nhds_iff.mpr ⟨Ω, hpow, hΩ, hw⟩
    have hprod := (hup.mul hJ_at.hasFDerivAt).fderiv
    have hzero : fderiv ℂ (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) w = 0 := by
      rw [heq.fderiv_eq, fderiv_const_apply]
    have hlin := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single m 1))
      (hzero.symm.trans hprod)
    simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      at hlin
    rw [← cPartial_def m u₀ w, ← cPartial_def m (complexJacobian f) w, pow_succ] at hlin
    have hpow0 : u₀ w ^ n ≠ 0 := pow_ne_zero n huw
    apply mul_right_cancel₀ hpow0
    linear_combination -hlin
  -- Express `cPartial j u₀` near `z` as `-(1/(n+1)) * u₀ * (cPartial j J_f / J_f)`.
  have hrel : (fun w ↦ cPartial j u₀ w) =ᶠ[𝓝 z]
      fun w ↦ -(1 / ((n : ℂ) + 1)) * (u₀ w * (cPartial j (complexJacobian f) w /
        complexJacobian f w)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    have huw : u₀ w ≠ 0 := by
      intro h0; have := hpow w hw; simp [h0] at this; exact hc this.symm
    have hJw : complexJacobian f w ≠ 0 := by
      intro h0; have := hpow w hw; simp [h0] at this; exact hc this.symm
    have h1 := hdu w hw j huw
    field_simp [hn1, hJw]
    linear_combination h1
  have h2u : cPartial2 i j u₀ z =
      -(1 / ((n : ℂ) + 1)) * (cPartial i u₀ z * (cPartial j (complexJacobian f) z /
          complexJacobian f z) +
        u₀ z * ((cPartial2 i j (complexJacobian f) z * complexJacobian f z -
          cPartial j (complexJacobian f) z * cPartial i (complexJacobian f) z) /
          complexJacobian f z ^ 2)) := by
    have hev_deriv : fderiv ℂ (cPartial j u₀) z =
        fderiv ℂ (fun w ↦ -(1 / ((n : ℂ) + 1)) *
          (u₀ w * (cPartial j (complexJacobian f) w / complexJacobian f w))) z :=
      hrel.fderiv_eq
    have hu_at := hu₀.differentiableAt (hΩ.mem_nhds hz)
    have hJ_at := hJdiff.differentiableAt (hΩ.mem_nhds hz)
    have hJ1_at := (differentiableOn_cPartial hΩ hJdiff j).differentiableAt (hΩ.mem_nhds hz)
    have hq_fderiv : HasFDerivAt (fun w ↦ cPartial j (complexJacobian f) w / complexJacobian f w)
        ((complexJacobian f z ^ 2)⁻¹ •
          (complexJacobian f z • fderiv ℂ (cPartial j (complexJacobian f)) z -
            cPartial j (complexJacobian f) z • fderiv ℂ (complexJacobian f) z)) z := by
      have hinv : HasFDerivAt (fun w ↦ (complexJacobian f w)⁻¹)
          ((-(complexJacobian f z ^ 2)⁻¹) • fderiv ℂ (complexJacobian f) z) z := by
        have hcomp := (hasFDerivAt_inv hJz).comp z hJ_at.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext v; simp [smul_eq_mul, mul_comm]
      have hmul := hJ1_at.hasFDerivAt.fun_mul hinv
      refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [div_eq_mul_inv])
      ext v
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
      field_simp [hJz]; ring
    have hq_at : DifferentiableAt ℂ (fun w ↦ cPartial j (complexJacobian f) w /
        complexJacobian f w) z := hq_fderiv.differentiableAt
    have hq_deriv : cPartial i (fun w ↦ cPartial j (complexJacobian f) w /
        complexJacobian f w) z =
        (cPartial2 i j (complexJacobian f) z * complexJacobian f z -
          cPartial j (complexJacobian f) z * cPartial i (complexJacobian f) z) /
          complexJacobian f z ^ 2 := by
      rw [cPartial_def, hq_fderiv.fderiv]
      simp only [smul_apply, sub_apply, smul_eq_mul]
      rw [← cPartial_def i (cPartial j (complexJacobian f)) z, ← cPartial2_def,
        ← cPartial_def i (complexJacobian f) z]
      field_simp [hJz]
    rw [cPartial2, cPartial, hev_deriv]
    have hmul := (hu_at.hasFDerivAt.fun_mul hq_at.hasFDerivAt).const_mul (-(1 / ((n : ℂ) + 1)))
    have hfd := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) hmul.fderiv
    change fderiv ℂ (fun w ↦ -(1 / ((n : ℂ) + 1)) * (u₀ w * (cPartial j (complexJacobian f) w /
        complexJacobian f w))) z (Pi.single i 1) = _
    rw [hfd]
    simp only [smul_apply, add_apply, smul_eq_mul]
    rw [← cPartial_def i u₀ z, ← cPartial_def i (fun w ↦ cPartial j (complexJacobian f) w /
        complexJacobian f w) z, hq_deriv]
    ring
  rw [schwarzianZeroCoeff_def, h2u]
  have hdu_k : ∀ k, cPartial k u₀ z =
      u₀ z * (-(1 / ((n : ℂ) + 1)) * (cPartial k (complexJacobian f) z /
        complexJacobian f z)) := fun k ↦ by
    have hk := hdu z hz k hu₀z
    field_simp [hn1, hJz]
    linear_combination hk
  have hsum_k : ∑ k, cPartial k u₀ z * schwarzianCoeff f k i j z =
      u₀ z * (-(1 / ((n : ℂ) + 1))) *
        ∑ k, (cPartial k (complexJacobian f) z / complexJacobian f z) *
          schwarzianCoeff f k i j z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdu_k k]; ring
  rw [hsum_k, hdu_k i]
  have hfac : -(1 / ((n : ℂ) + 1)) * (u₀ z * (-(1 / ((n : ℂ) + 1)) *
      (cPartial i (complexJacobian f) z / complexJacobian f z)) *
      (cPartial j (complexJacobian f) z / complexJacobian f z) +
      u₀ z * ((cPartial2 i j (complexJacobian f) z * complexJacobian f z -
      cPartial j (complexJacobian f) z * cPartial i (complexJacobian f) z) /
      complexJacobian f z ^ 2)) -
      u₀ z * (-(1 / ((n : ℂ) + 1))) *
      ∑ k, cPartial k (complexJacobian f) z / complexJacobian f z * schwarzianCoeff f k i j z =
      u₀ z * (-(1 / ((n : ℂ) + 1)) * (cPartial2 i j (complexJacobian f) z / complexJacobian f z) +
      ((n : ℂ) + 2) / ((n : ℂ) + 1) ^ 2 * (cPartial i (complexJacobian f) z *
      cPartial j (complexJacobian f) z / complexJacobian f z ^ 2) +
      1 / ((n : ℂ) + 1) * ∑ k, cPartial k (complexJacobian f) z / complexJacobian f z *
      schwarzianCoeff f k i j z) := by
    field_simp [hJz, hn1]; ring
  rw [hfac, ← mul_assoc, inv_mul_cancel₀ hu₀z, one_mul]

/-! ### Overdetermined PDE system (2.2) -/

/-- Overdetermined linear second-order PDE system
`∂_i ∂_j u = ∑_k P^k_{ij} ∂_k u + P^0_{ij} u`. -/
@[ext]
structure SchwarzianPDE (n : ℕ) where
  /-- First-order partial-derivative coefficients `P^k_{ij}(z)`. -/
  P : Fin n → Fin n → Fin n → (Fin n → ℂ) → ℂ
  /-- Zeroth-order coefficients `P^0_{ij}(z)`. -/
  P0 : Fin n → Fin n → (Fin n → ℂ) → ℂ

namespace SchwarzianPDE

attribute [nolint defsWithUnderscore] SchwarzianPDE.P SchwarzianPDE.P0

/-- All coefficient functions of `S` are complex differentiable on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def HolomorphicOn {n : ℕ} (S : SchwarzianPDE n) (Ω : Set (Fin n → ℂ)) : Prop :=
  (∀ k i j, DifferentiableOn ℂ (S.P k i j) Ω) ∧
    (∀ i j, DifferentiableOn ℂ (S.P0 i j) Ω)

/-- A system is in canonical form if `∑_j P^j_{ij} = 0` on `Ω` and `P^k_{ij} = P^k_{ji}`,
`P^0_{ij} = P^0_{ji}`. -/
@[expose, nolint defsWithUnderscore]
def IsCanonical {n : ℕ} (S : SchwarzianPDE n) (Ω : Set (Fin n → ℂ)) : Prop :=
  (∀ z ∈ Ω, ∀ i, (∑ j, S.P j i j z) = 0) ∧
    (∀ z ∈ Ω, ∀ k i j, S.P k i j z = S.P k j i z) ∧
    (∀ z ∈ Ω, ∀ i j, S.P0 i j z = S.P0 j i z)

/-- A function `u : (Fin n → ℂ) → ℂ` solves `S` on `Ω` if it is holomorphic on `Ω` and satisfies
`∂_i ∂_j u = ∑_k P^k_{ij} ∂_k u + P^0_{ij} u` on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsSolution {n : ℕ} (S : SchwarzianPDE n) (Ω : Set (Fin n → ℂ))
    (u : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ u Ω ∧
    ∀ z ∈ Ω, ∀ i j, cPartial2 i j u z = ∑ k, S.P k i j z * cPartial k u z + S.P0 i j z * u z

/-- A PDE system `S` is completely integrable on `Ω` if its coefficients are holomorphic on `Ω`
and it admits `n + 1` `ℂ`-linearly independent solutions on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsCompletelyIntegrable {n : ℕ} (S : SchwarzianPDE n) (Ω : Set (Fin n → ℂ)) : Prop :=
  S.HolomorphicOn Ω ∧
    ∃ u : Fin (n + 1) → (Fin n → ℂ) → ℂ,
      (∀ α, S.IsSolution Ω (u α)) ∧
        LinearIndependent ℂ (fun α ↦ Set.domRestrict Ω (u α))

/-- A PDE system is completely integrable in canonical form on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsCompletelyIntegrableCanonical {n : ℕ} (S : SchwarzianPDE n)
    (Ω : Set (Fin n → ℂ)) : Prop :=
  S.IsCanonical Ω ∧ S.IsCompletelyIntegrable Ω

lemma isSolution_add {n : ℕ} {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {u v : (Fin n → ℂ) → ℂ} (hu : S.IsSolution Ω u) (hv : S.IsSolution Ω v) :
    S.IsSolution Ω (fun z ↦ u z + v z) := by
  refine ⟨hu.1.add hv.1, fun z hz i j ↦ ?_⟩
  have h1 : ∀ w ∈ Ω, cPartial j (fun x ↦ u x + v x) w = cPartial j u w + cPartial j v w :=
    fun w hw ↦ cPartial_add (hu.1.differentiableAt (hΩ.mem_nhds hw))
      (hv.1.differentiableAt (hΩ.mem_nhds hw)) j
  have hc2 : cPartial2 i j (fun x ↦ u x + v x) z = cPartial2 i j u z + cPartial2 i j v z := by
    rw [cPartial2, cPartial_congr hΩ h1 hz i, cPartial_add
      ((differentiableOn_cPartial hΩ hu.1 j).differentiableAt (hΩ.mem_nhds hz))
      ((differentiableOn_cPartial hΩ hv.1 j).differentiableAt (hΩ.mem_nhds hz)) i]; rfl
  have hc1 : ∀ k, cPartial k (fun x ↦ u x + v x) z = cPartial k u z + cPartial k v z :=
    fun k ↦ cPartial_add (hu.1.differentiableAt (hΩ.mem_nhds hz))
      (hv.1.differentiableAt (hΩ.mem_nhds hz)) k
  rw [hc2, hu.2 z hz i j, hv.2 z hz i j]
  simp_rw [hc1, mul_add, Finset.sum_add_distrib]
  ring

lemma isSolution_smul {n : ℕ} {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (c : ℂ) {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution Ω u) :
    S.IsSolution Ω (fun z ↦ c * u z) := by
  refine ⟨hu.1.const_mul c, fun z hz i j ↦ ?_⟩
  have h1 : ∀ w ∈ Ω, cPartial j (fun x ↦ c * u x) w = c * cPartial j u w :=
    fun w hw ↦ cPartial_const_mul c j
  have hc2 : cPartial2 i j (fun x ↦ c * u x) z = c * cPartial2 i j u z := by
    rw [cPartial2, cPartial_congr hΩ h1 hz i, cPartial_const_mul]; rfl
  have hc1 : ∀ k, cPartial k (fun x ↦ c * u x) z = c * cPartial k u z :=
    fun k ↦ cPartial_const_mul c k
  rw [hc2, hu.2 z hz i j]
  simp_rw [hc1, mul_left_comm _ c, ← Finset.mul_sum]
  ring

lemma isSolution_sum {n m : ℕ} {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (c : Fin m → ℂ) {u : Fin m → (Fin n → ℂ) → ℂ} (hu : ∀ α, S.IsSolution Ω (u α)) :
    S.IsSolution Ω (fun z ↦ ∑ α, c α * u α z) := by
  induction m with
  | zero =>
      refine ⟨differentiableOn_const 0, fun _ _ i j ↦ ?_⟩
      have hz0 : cPartial j (fun _ : Fin n → ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 := by
        ext w; simp [cPartial]
      simp [cPartial2, hz0, cPartial]
  | succ m ih =>
      have hhead := ih (fun α ↦ c α.castSucc) (fun α ↦ hu α.castSucc)
      have htail := isSolution_smul hΩ (c (Fin.last m)) (hu (Fin.last m))
      simpa [Fin.sum_univ_castSucc] using isSolution_add hΩ hhead htail

end SchwarzianPDE

/-- The canonical PDE system (2.2) associated to a locally biholomorphic map `f`. -/
@[expose, nolint defsWithUnderscore]
def schwarzianSystem {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) : SchwarzianPDE n where
  P := schwarzianCoeff f
  P0 := schwarzianZeroCoeff f

@[simp] lemma schwarzianSystem_P {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    (schwarzianSystem f).P = schwarzianCoeff f := by rfl

@[simp] lemma schwarzianSystem_P0 {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    (schwarzianSystem f).P0 = schwarzianZeroCoeff f := by rfl

lemma holomorphicOn_schwarzianSystem {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω) :
    (schwarzianSystem f).HolomorphicOn Ω :=
  ⟨fun k i j ↦ differentiableOn_schwarzianCoeff hΩ hf k i j,
   fun i j ↦ differentiableOn_schwarzianZeroCoeff hΩ hf i j⟩

lemma isCanonical_schwarzianSystem {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω) :
    (schwarzianSystem f).IsCanonical Ω :=
  ⟨fun z hz i ↦ sum_schwarzianCoeff_eq_zero hΩ hf.1 hz (hf.2 z hz) i,
   fun _ hz k i j ↦ schwarzianCoeff_symm hΩ hf.1 hz k i j,
   fun _ hz i j ↦ schwarzianZeroCoeff_symm hΩ hf.1 hz i j⟩

lemma isSolution_schwarzianSystem_of_pow_mul {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ Ω) {c : ℂ} (hc : c ≠ 0)
    (hpow : ∀ w ∈ Ω, u₀ w ^ (n + 1) * complexJacobian f w = c) :
    (schwarzianSystem f).IsSolution Ω u₀ := by
  refine ⟨hu₀, fun z hz i j ↦ ?_⟩
  have hu₀z : u₀ z ≠ 0 := by
    intro h0; have := hpow z hz; simp [h0] at this; exact hc this.symm
  have h := schwarzianZeroCoeff_eq_of_pow_mul hΩ hf hu₀ hc hpow hz i j
  rw [schwarzianSystem_P, schwarzianSystem_P0, h, mul_comm ((u₀ z)⁻¹ * _) (u₀ z),
    ← mul_assoc (u₀ z), mul_inv_cancel₀ hu₀z, one_mul]
  have hsum : ∑ k, cPartial k u₀ z * schwarzianCoeff f k i j z =
      ∑ k, schwarzianCoeff f k i j z * cPartial k u₀ z :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]; ring

lemma isSolution_mul_schwarzianSystem {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ Ω) {c : ℂ} (hc : c ≠ 0)
    (hpow : ∀ w ∈ Ω, u₀ w ^ (n + 1) * complexJacobian f w = c) (m : Fin n) :
    (schwarzianSystem f).IsSolution Ω (fun z ↦ f z m * u₀ z) := by
  have hfd := hf.1
  have hf_m : DifferentiableOn ℂ (fun w ↦ f w m) Ω := fun w hw ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
      m).differentiableAt.comp_differentiableWithinAt w (hfd w hw)
  have hu₀_sol := isSolution_schwarzianSystem_of_pow_mul hΩ hfd hu₀ hc hpow
  refine ⟨hf_m.fun_mul hu₀, fun z hz i j ↦ ?_⟩
  have hu₀z : u₀ z ≠ 0 := by
    intro h0; have := hpow z hz; simp [h0] at this; exact hc this.symm
  have hJz : complexJacobian f z ≠ 0 := (hf.2 z hz).ne_zero
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  -- Logarithmic derivative of `u₀`: `∂_k u₀ = -(1/(n+1)) * (∂_k J_f / J_f) * u₀`.
  have hdu : ∀ w ∈ Ω, ∀ k, u₀ w ≠ 0 →
      cPartial k u₀ w =
        -(1 / ((n : ℂ) + 1)) * (cPartial k (complexJacobian f) w / complexJacobian f w) *
          u₀ w := by
    intro w hw k huw
    have hJw : complexJacobian f w ≠ 0 := (hf.2 w hw).ne_zero
    have heq : (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) =ᶠ[𝓝 w] fun _ ↦ c :=
      eventually_nhds_iff.mpr ⟨Ω, hpow, hΩ, hw⟩
    have hup : HasFDerivAt (fun x ↦ u₀ x ^ (n + 1))
        ((((n + 1 : ℕ) : ℂ) * u₀ w ^ n) • fderiv ℂ u₀ w) w := by
      simpa [nsmul_eq_mul] using (hu₀.differentiableAt (hΩ.mem_nhds hw)).hasFDerivAt.pow (n + 1)
    have hJp := (differentiableOn_complexJacobian hΩ hfd).differentiableAt (hΩ.mem_nhds hw)
    have hzero : fderiv ℂ (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) w = 0 := by
      rw [heq.fderiv_eq, fderiv_const_apply]
    have hlin := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single k 1))
      (hzero.symm.trans (hup.mul hJp.hasFDerivAt).fderiv)
    simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      at hlin
    rw [← cPartial_def k u₀ w, ← cPartial_def k (complexJacobian f) w, pow_succ] at hlin
    have hpow0 : u₀ w ^ n ≠ 0 := pow_ne_zero n huw
    have hlin' : ((n : ℂ) + 1) * cPartial k u₀ w * complexJacobian f w =
        -(u₀ w * cPartial k (complexJacobian f) w) := by
      apply mul_right_cancel₀ hpow0
      linear_combination -hlin
    field_simp [hn1, hJw]
    linear_combination hlin'
  -- Express `cPartial2 i j (f_m * u₀)` by the product rule.
  have h1_ev : cPartial j (fun w ↦ f w m * u₀ w) =ᶠ[𝓝 z]
      fun w ↦ cPartial j (fun x ↦ f x m) w * u₀ w + f w m * cPartial j u₀ w := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact cPartial_mul (hf_m.differentiableAt (hΩ.mem_nhds hw))
      (hu₀.differentiableAt (hΩ.mem_nhds hw)) j
  have hf_at := hf_m.differentiableAt (hΩ.mem_nhds hz)
  have hfj_at := (differentiableOn_cPartial hΩ hf_m j).differentiableAt (hΩ.mem_nhds hz)
  have hu_at := hu₀.differentiableAt (hΩ.mem_nhds hz)
  have huj_at := (differentiableOn_cPartial hΩ hu₀ j).differentiableAt (hΩ.mem_nhds hz)
  have hc2_prod : cPartial2 i j (fun w ↦ f w m * u₀ w) z =
      cPartial2 i j (fun x ↦ f x m) z * u₀ z +
        cPartial j (fun x ↦ f x m) z * cPartial i u₀ z +
        cPartial i (fun x ↦ f x m) z * cPartial j u₀ z +
        f z m * cPartial2 i j u₀ z := by
    rw [cPartial2, cPartial, h1_ev.fderiv_eq, ← cPartial_def i,
      cPartial_add (hfj_at.fun_mul hu_at) (hf_at.fun_mul huj_at) i,
      cPartial_mul hfj_at hu_at i, cPartial_mul hf_at huj_at i]
    simp only [cPartial2_def]; ring
  -- Evaluate `∑ k, S^k_{ij} * ∂_k (f_m * u₀)`.
  have hc1_prod : ∀ k, cPartial k (fun w ↦ f w m * u₀ w) z =
      cPartial k (fun x ↦ f x m) z * u₀ z + f z m * cPartial k u₀ z :=
    fun k ↦ cPartial_mul hf_at hu_at k
  have hinv_id : ∀ l, ∑ k, jacMatrix f z m k * (jacMatrix f z)⁻¹ k l =
      if m = l then 1 else 0 := fun l ↦ by
    have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M m l)
      (Matrix.mul_nonsing_inv (jacMatrix f z) (hf.2 z hz))
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hS_f : ∑ k, schwarzianCoeff f k i j z * cPartial k (fun x ↦ f x m) z =
      cPartial2 i j (fun x ↦ f x m) z -
        (1 / ((n : ℂ) + 1)) * (cPartial j (complexJacobian f) z / complexJacobian f z) *
          cPartial i (fun x ↦ f x m) z -
        (1 / ((n : ℂ) + 1)) * (cPartial i (complexJacobian f) z / complexJacobian f z) *
          cPartial j (fun x ↦ f x m) z := by
    simp only [schwarzianCoeff_def, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hfirst : ∑ k, ∑ l, cPartial2 i j (fun x ↦ f x l) z * (jacMatrix f z)⁻¹ k l *
        cPartial k (fun x ↦ f x m) z = cPartial2 i j (fun x ↦ f x m) z := by
      rw [Finset.sum_comm]
      calc ∑ l, ∑ k, cPartial2 i j (fun x ↦ f x l) z * (jacMatrix f z)⁻¹ k l *
              cPartial k (fun x ↦ f x m) z
          = ∑ l, cPartial2 i j (fun x ↦ f x l) z *
              (∑ k, jacMatrix f z m k * (jacMatrix f z)⁻¹ k l) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [jacMatrix_apply]; ring
        _ = ∑ l, cPartial2 i j (fun x ↦ f x l) z * (if m = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun l _ ↦ by rw [hinv_id l]
        _ = cPartial2 i j (fun x ↦ f x m) z := by simp
    rw [hfirst]
    have hsecond : ∑ k, ((1 / ((n : ℂ) + 1)) *
          ((if k = i then (1 : ℂ) else 0) *
            (cPartial j (complexJacobian f) z / complexJacobian f z) +
           (if k = j then (1 : ℂ) else 0) *
            (cPartial i (complexJacobian f) z / complexJacobian f z))) *
          cPartial k (fun x ↦ f x m) z =
        (1 / ((n : ℂ) + 1)) * (cPartial j (complexJacobian f) z / complexJacobian f z) *
          cPartial i (fun x ↦ f x m) z +
        (1 / ((n : ℂ) + 1)) * (cPartial i (complexJacobian f) z / complexJacobian f z) *
          cPartial j (fun x ↦ f x m) z := by
      calc ∑ k, ((1 / ((n : ℂ) + 1)) *
              ((if k = i then (1 : ℂ) else 0) *
                (cPartial j (complexJacobian f) z / complexJacobian f z) +
               (if k = j then (1 : ℂ) else 0) *
                (cPartial i (complexJacobian f) z / complexJacobian f z))) *
              cPartial k (fun x ↦ f x m) z
          = (1 / ((n : ℂ) + 1)) * (cPartial j (complexJacobian f) z / complexJacobian f z) *
              (∑ k, (if k = i then (1 : ℂ) else 0) * cPartial k (fun x ↦ f x m) z) +
            (1 / ((n : ℂ) + 1)) * (cPartial i (complexJacobian f) z / complexJacobian f z) *
              (∑ k, (if k = j then (1 : ℂ) else 0) * cPartial k (fun x ↦ f x m) z) := by
            simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun k _ ↦ by ring)
              (Finset.sum_congr rfl fun k _ ↦ by ring)
        _ = (1 / ((n : ℂ) + 1)) * (cPartial j (complexJacobian f) z / complexJacobian f z) *
              cPartial i (fun x ↦ f x m) z +
            (1 / ((n : ℂ) + 1)) * (cPartial i (complexJacobian f) z / complexJacobian f z) *
              cPartial j (fun x ↦ f x m) z := by
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsecond]
    ring
  rw [hc2_prod, schwarzianSystem_P, schwarzianSystem_P0]
  simp_rw [hc1_prod, mul_add, Finset.sum_add_distrib]
  have hu₀_eq := hu₀_sol.2 z hz i j
  simp only [schwarzianSystem_P, schwarzianSystem_P0] at hu₀_eq
  have hsum_u₀ : ∑ k, schwarzianCoeff f k i j z * (f z m * cPartial k u₀ z) =
      f z m * ∑ k, schwarzianCoeff f k i j z * cPartial k u₀ z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_f : ∑ k, schwarzianCoeff f k i j z * (cPartial k (fun x ↦ f x m) z * u₀ z) =
      u₀ z * ∑ k, schwarzianCoeff f k i j z * cPartial k (fun x ↦ f x m) z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_u₀, hsum_f, hS_f]
  have hci := hdu z hz i hu₀z
  have hcj := hdu z hz j hu₀z
  rw [hci, hcj]
  linear_combination f z m * hu₀_eq

/-! ### Global holomorphic logarithm and `(n+1)`-st root on convex open sets -/

/-- On a convex open set `Ω ⊆ Fin n → ℂ` containing `0`, every nonvanishing holomorphic function
`g` admits a global holomorphic logarithm `L` with `Complex.exp (L z) = g z`. -/
theorem exists_differentiableOn_exp_eq_of_convex {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω)
    {g : (Fin n → ℂ) → ℂ} (hg : DifferentiableOn ℂ g Ω) (hg0 : ∀ z ∈ Ω, g z ≠ 0) :
    ∃ L : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ L Ω ∧
      (∀ z ∈ Ω, Complex.exp (L z) = g z) ∧
      (∀ z ∈ Ω, fderiv ℂ L z = (g z)⁻¹ • fderiv ℂ g z) := by
  let Φ : (Fin n → ℂ) → ℝ → ℂ := fun z t ↦ fderiv ℂ g ((t : ℂ) • z) z / g ((t : ℂ) • z)
  let L : (Fin n → ℂ) → ℂ := fun z ↦ Complex.log (g 0) + ∫ t in (0 : ℝ)..1, Φ z t
  have hmem_seg : ∀ z ∈ Ω, ∀ t ∈ [[(0 : ℝ), 1]], (t : ℂ) • z ∈ Ω := by
    intro z hz t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hsm : (t : ℂ) • z = (1 - t) • (0 : Fin n → ℂ) + t • z := by
      rw [smul_zero, zero_add]; exact (Complex.coe_smul t z).symm
    rw [hsm]
    exact hΩc h0 hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcd : ContDiffOn ℂ ⊤ g Ω := hg.contDiffOn_of_finiteDimensional hΩo
  have hL_fderiv : ∀ z ∈ Ω, HasFDerivAt L ((g z)⁻¹ • fderiv ℂ g z) z := by
    intro z₀ hz₀
    have hz₀_nhds : Ω ∈ 𝓝 z₀ := hΩo.mem_nhds hz₀
    have hscale : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦ (p.2 : ℂ) • p.1)
        (Ω ×ˢ [[(0 : ℝ), 1]]) :=
      ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst).continuousOn
    have hmap : MapsTo (fun p : (Fin n → ℂ) × ℝ ↦ (p.2 : ℂ) • p.1)
        (Ω ×ˢ [[(0 : ℝ), 1]]) Ω := fun p hp ↦ hmem_seg p.1 hp.1 p.2 hp.2
    have hF1 : ContinuousOn Φ.uncurry (Ω ×ˢ [[(0 : ℝ), 1]]) := by
      have hg_cont : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦ g ((p.2 : ℂ) • p.1))
          (Ω ×ˢ [[(0 : ℝ), 1]]) := hg.continuousOn.comp hscale hmap
      have hdg_cont : ContinuousOn
          (fun p : (Fin n → ℂ) × ℝ ↦ fderiv ℂ g ((p.2 : ℂ) • p.1) p.1)
          (Ω ×ˢ [[(0 : ℝ), 1]]) :=
        ((hcd.continuousOn_fderiv_of_isOpen hΩo (by simp)).comp hscale hmap).clm_apply
          continuousOn_fst
      exact hdg_cont.div hg_cont fun p hp ↦ hg0 _ (hmap hp)
    have hF2 : ∀ t ∈ [[(0 : ℝ), 1]], DifferentiableOn ℂ (fun x ↦ Φ x t) Ω := by
      intro t ht x hx
      have ht_mem : (t : ℂ) • x ∈ Ω := hmem_seg x hx t ht
      have hsc : DifferentiableAt ℂ (fun y : Fin n → ℂ ↦ (t : ℂ) • y) x :=
        differentiableAt_id.const_smul (t : ℂ)
      have han : AnalyticOnNhd ℂ g Ω := hg.analyticOnNhd_of_finiteDimensional hΩo
      have hdg_at : DifferentiableAt ℂ (fun y ↦ fderiv ℂ g ((t : ℂ) • y) y) x :=
        ((han.fderiv_of_isOpen hΩo).differentiableOn.differentiableAt
          (hΩo.mem_nhds ht_mem) |>.comp x hsc).clm_apply differentiableAt_id
      have hg_at : DifferentiableAt ℂ (fun y ↦ g ((t : ℂ) • y)) x :=
        (hg.differentiableAt (hΩo.mem_nhds ht_mem)).comp x hsc
      have hinv_at : DifferentiableAt ℂ (fun y ↦ (g ((t : ℂ) • y))⁻¹) x :=
        hg_at.inv (hg0 _ ht_mem)
      simpa only [Φ, div_eq_mul_inv] using (hdg_at.fun_mul hinv_at).differentiableWithinAt
    have hF_deriv_formula : ∀ t ∈ [[(0 : ℝ), 1]], ∀ x ∈ Ω, ∀ v : Fin n → ℂ,
        fderiv ℂ (fun y ↦ Φ y t) x v =
          ((t : ℂ) * fderiv ℂ (fderiv ℂ g) ((t : ℂ) • x) x v + fderiv ℂ g ((t : ℂ) • x) v) /
            g ((t : ℂ) • x) -
          fderiv ℂ g ((t : ℂ) • x) x * ((t : ℂ) * fderiv ℂ g ((t : ℂ) • x) v) /
            g ((t : ℂ) • x) ^ 2 := by
      intro t ht x hx v
      have ht_mem : (t : ℂ) • x ∈ Ω := hmem_seg x hx t ht
      have hsc : HasFDerivAt (fun y : Fin n → ℂ ↦ (t : ℂ) • y)
          ((t : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ)) x :=
        (hasFDerivAt_id x).const_smul (t : ℂ)
      have hD2 : HasFDerivAt (fderiv ℂ g) (fderiv ℂ (fderiv ℂ g) ((t : ℂ) • x)) ((t : ℂ) • x) :=
        (contDiffAt_of_differentiableOn hΩo hg ht_mem 2).hasFDerivAt_fderiv le_rfl
      let dnum : (Fin n → ℂ) →L[ℂ] ℂ :=
        (fderiv ℂ g ((t : ℂ) • x)).comp (ContinuousLinearMap.id ℂ (Fin n → ℂ)) +
          ((fderiv ℂ (fderiv ℂ g) ((t : ℂ) • x)).comp
            ((t : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ))).flip x
      have hnum' : HasFDerivAt (fun y ↦ fderiv ℂ g ((t : ℂ) • y) y) dnum x :=
        (hD2.comp x hsc).clm_apply (hasFDerivAt_id x)
      have hden : HasFDerivAt (fun y ↦ g ((t : ℂ) • y))
          ((fderiv ℂ g ((t : ℂ) • x)).comp ((t : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ))) x :=
        (hg.differentiableAt (hΩo.mem_nhds ht_mem)).hasFDerivAt.comp x hsc
      have hinv : HasFDerivAt (fun y ↦ (g ((t : ℂ) • y))⁻¹)
          (-(g ((t : ℂ) • x) ^ 2)⁻¹ •
            ((fderiv ℂ g ((t : ℂ) • x)).comp
              ((t : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ)))) x := by
        have hcomp := (hasFDerivAt_inv (hg0 _ ht_mem)).comp x hden
        refine hcomp.congr_fderiv ?_
        ext w; simp [smul_eq_mul]; ring
      have hdiv : HasFDerivAt (fun y ↦ Φ y t)
          (fderiv ℂ g ((t : ℂ) • x) x •
            (-(g ((t : ℂ) • x) ^ 2)⁻¹ •
              ((fderiv ℂ g ((t : ℂ) • x)).comp
                ((t : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ)))) +
            (g ((t : ℂ) • x))⁻¹ • dnum) x := by
        have hm := hnum'.fun_mul hinv
        simpa only [Φ, div_eq_mul_inv] using hm
      have hsymm := ((contDiffAt_of_differentiableOn hΩo hg ht_mem 2).isSymmSndFDerivAt
        (by simp)).eq v x
      rw [hdiv.fderiv]
      simp only [dnum, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
        smul_eq_mul, map_smul, hsymm]
      field_simp [hg0 _ ht_mem]
      ring
    have hF3 : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦
        fderiv ℂ (fun y ↦ Φ y p.2) p.1) (Ω ×ˢ [[(0 : ℝ), 1]]) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_clm_apply.mpr fun v ↦ ?_
      have hcont_v : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦
          ((p.2 : ℂ) * fderiv ℂ (fderiv ℂ g) ((p.2 : ℂ) • p.1) p.1 v +
            fderiv ℂ g ((p.2 : ℂ) • p.1) v) / g ((p.2 : ℂ) • p.1) -
          fderiv ℂ g ((p.2 : ℂ) • p.1) p.1 * ((p.2 : ℂ) * fderiv ℂ g ((p.2 : ℂ) • p.1) v) /
            g ((p.2 : ℂ) • p.1) ^ 2) (Ω ×ˢ [[(0 : ℝ), 1]]) := by
        have hg_c : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦ g ((p.2 : ℂ) • p.1))
            (Ω ×ˢ [[(0 : ℝ), 1]]) := hg.continuousOn.comp hscale hmap
        have hD1_c : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦ fderiv ℂ g ((p.2 : ℂ) • p.1))
            (Ω ×ˢ [[(0 : ℝ), 1]]) :=
          (hcd.continuousOn_fderiv_of_isOpen hΩo (by simp)).comp hscale hmap
        have hD2_c : ContinuousOn
            (fun p : (Fin n → ℂ) × ℝ ↦ fderiv ℂ (fderiv ℂ g) ((p.2 : ℂ) • p.1))
            (Ω ×ˢ [[(0 : ℝ), 1]]) := by
          have hcd1 : ContDiffOn ℂ 1 (fderiv ℂ g) Ω := hcd.fderiv_of_isOpen hΩo (by simp)
          exact (hcd1.continuousOn_fderiv_of_isOpen hΩo le_rfl).comp hscale hmap
        have h_t : ContinuousOn (fun p : (Fin n → ℂ) × ℝ ↦ (p.2 : ℂ)) (Ω ×ˢ [[(0 : ℝ), 1]]) :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        exact (((h_t.mul ((hD2_c.clm_apply continuousOn_fst).clm_apply continuousOn_const)).add
          (hD1_c.clm_apply continuousOn_const)).div hg_c fun p hp ↦ hg0 _ (hmap hp)).sub
          (((hD1_c.clm_apply continuousOn_fst).mul
            (h_t.mul (hD1_c.clm_apply continuousOn_const))).div (hg_c.pow 2)
            fun p hp ↦ pow_ne_zero 2 (hg0 _ (hmap hp)))
      rw [continuousOn_iff_continuous_domRestrict] at hcont_v
      refine hcont_v.congr fun ⟨⟨x, t⟩, hx, ht⟩ ↦ ?_
      exact (hF_deriv_formula t ht x hx v).symm
    have hint := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := MeasureTheory.volume) (𝕜 := ℂ) hz₀_nhds hF1 hF2 hF3
    have hint_eq : (∫ t in (0 : ℝ)..1, fderiv ℂ (fun x ↦ Φ x t) z₀) =
        (g z₀)⁻¹ • fderiv ℂ g z₀ := by
      ext v
      have hF3z : ContinuousOn (fun t : ℝ ↦ fderiv ℂ (fun x ↦ Φ x t) z₀) [[(0 : ℝ), 1]] :=
        hF3.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hz₀, ht⟩
      have h_int : IntervalIntegrable (fun t ↦ fderiv ℂ (fun x ↦ Φ x t) z₀)
          MeasureTheory.volume 0 1 := hF3z.intervalIntegrable
      rw [ContinuousLinearMap.intervalIntegral_apply h_int v]
      let Ψ : ℝ → ℂ := fun t ↦ (t : ℂ) * (fderiv ℂ g ((t : ℂ) • z₀) v / g ((t : ℂ) • z₀))
      have hΨ : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt Ψ (fderiv ℂ (fun x ↦ Φ x t) z₀ v) t := by
        intro t ht
        have ht_mem : (t : ℂ) • z₀ ∈ Ω := hmem_seg z₀ hz₀ t ht
        have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • z₀) z₀ t := by
          have := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const z₀
          simpa using this
        have hD1_r : HasDerivAt (fun s : ℝ ↦ fderiv ℂ g ((s : ℂ) • z₀) v)
            (fderiv ℂ (fderiv ℂ g) ((t : ℂ) • z₀) z₀ v) t := by
          have hD2 : HasFDerivAt (fun y ↦ fderiv ℂ g y v)
              ((fderiv ℂ (fderiv ℂ g) ((t : ℂ) • z₀)).flip v) ((t : ℂ) • z₀) :=
            (contDiffAt_of_differentiableOn hΩo hg ht_mem 2).hasFDerivAt_fderiv_apply le_rfl v
          have hD2r := (hD2.restrictScalars ℝ).comp_hasDerivAt t hline
          simpa [Function.comp_def] using hD2r
        have hg_r : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) • z₀))
            (fderiv ℂ g ((t : ℂ) • z₀) z₀) t := by
          have hgr := ((hg.differentiableAt (hΩo.mem_nhds ht_mem)).hasFDerivAt.restrictScalars ℝ
            |>.comp_hasDerivAt t hline)
          simpa [Function.comp_def] using hgr
        have hq := hD1_r.div hg_r (hg0 _ ht_mem)
        have ht_c : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have hprod := ht_c.mul hq
        rw [hF_deriv_formula t ht z₀ hz₀ v]
        refine hprod.congr_deriv ?_
        dsimp only [Pi.div_apply]
        field_simp [hg0 _ ht_mem]
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ
        (((ContinuousLinearMap.apply ℂ ℂ v).continuous.comp_continuousOn hF3z).intervalIntegrable)
      rw [hftc]
      simp [Ψ, inv_mul_eq_div]
    rw [hint_eq] at hint
    simpa [L] using hint.const_add (Complex.log (g 0))
  refine ⟨L, fun z hz ↦ (hL_fderiv z hz).differentiableAt.differentiableWithinAt, ?_,
    fun z hz ↦ (hL_fderiv z hz).fderiv⟩
  have hconst : ∀ z ∈ Ω, Complex.exp (-L z) * g z = 1 := by
    intro z hz
    have hcz := hΩc.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun w ↦ Complex.exp (-L w) * g w)
      (fun w hw ↦ ((hL_fderiv w hw).neg.cexp.fun_mul
        (hg.differentiableAt (hΩo.mem_nhds hw)).hasFDerivAt).differentiableAt
          |>.differentiableWithinAt)
      (fun w hw ↦ by
        have hdz : HasFDerivAt (fun x ↦ Complex.exp (-L x) * g x)
            (0 : (Fin n → ℂ) →L[ℂ] ℂ) w := by
          have h1 := ((hL_fderiv w hw).neg.cexp).fun_mul
            (hg.differentiableAt (hΩo.mem_nhds hw)).hasFDerivAt
          refine h1.congr_fderiv ?_
          ext v
          simp only [add_apply, smul_apply, neg_apply, zero_apply, smul_eq_mul]
          field_simp [hg0 w hw]
          ring
        rw [fderivWithin_of_isOpen hΩo hw, hdz.fderiv])
      h0 hz
    have hL0 : L 0 = Complex.log (g 0) := by
      have hΦ0 : ∀ t, Φ 0 t = 0 := fun t ↦ by simp [Φ]
      simp [L, hΦ0]
    rw [← hcz, hL0, Complex.exp_neg, Complex.exp_log (hg0 0 h0), inv_mul_cancel₀ (hg0 0 h0)]
  intro z hz
  have hz1 := hconst z hz
  rw [Complex.exp_neg] at hz1
  calc Complex.exp (L z) = Complex.exp (L z) * ((Complex.exp (L z))⁻¹ * g z) := by rw [hz1, mul_one]
    _ = g z := by rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- On a convex open set `Ω ⊆ Fin n → ℂ` containing `0`, every locally biholomorphic map `f`
admits a global holomorphic `(n+1)`-st root `u₀` satisfying `u₀(z)^(n+1) * J_f(z) = J_f(0)`
and `u₀(0) = 1`. -/
theorem exists_differentiableOn_pow_mul_eq_jacobian_zero {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : IsLocallyBiholomorphicOn f Ω) :
    ∃ u₀ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ u₀ Ω ∧ u₀ 0 = 1 ∧
      (∀ z ∈ Ω, u₀ z ^ (n + 1) * complexJacobian f z = complexJacobian f 0) ∧
      cGrad u₀ 0 =
        -(1 / ((n : ℂ) + 1)) • (complexJacobian f 0)⁻¹ • cGrad (complexJacobian f) 0 := by
  have hJdiff := differentiableOn_complexJacobian hΩo hf.1
  have hJ0 : ∀ z ∈ Ω, complexJacobian f z ≠ 0 := fun z hz ↦ (hf.2 z hz).ne_zero
  obtain ⟨L, hLdiff, hLexp, hLfderiv⟩ :=
    exists_differentiableOn_exp_eq_of_convex hΩo hΩc h0 hJdiff hJ0
  let u₀ : (Fin n → ℂ) → ℂ := fun z ↦ Complex.exp ((L 0 - L z) / ((n : ℂ) + 1))
  refine ⟨u₀, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hsub : DifferentiableWithinAt ℂ (fun w ↦ L 0 - L w) Ω z :=
      (differentiableWithinAt_const (L 0)).fun_sub (hLdiff z hz)
    have hdiv : DifferentiableWithinAt ℂ (fun w ↦ (L 0 - L w) * (((n : ℂ) + 1)⁻¹)) Ω z :=
      hsub.mul_const (((n : ℂ) + 1)⁻¹)
    simpa only [u₀, div_eq_mul_inv] using hdiv.cexp
  · simp [u₀]
  · intro z hz
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hpow : u₀ z ^ (n + 1) = Complex.exp (L 0 - L z) := by
      simp only [u₀, ← Complex.exp_nat_mul, Nat.cast_add, Nat.cast_one]
      congr 1; field_simp [hn1]
    rw [hpow, Complex.exp_sub, hLexp 0 h0, hLexp z hz]
    field_simp [hJ0 z hz]
  · ext i
    have hL0 := hLfderiv 0 h0
    have hu_fd : HasFDerivAt u₀
        (u₀ 0 • (-(((n : ℂ) + 1)⁻¹ • fderiv ℂ L 0))) 0 := by
      have harg : HasFDerivAt (fun z ↦ (L 0 - L z) / ((n : ℂ) + 1))
          (-(((n : ℂ) + 1)⁻¹ • fderiv ℂ L 0)) 0 := by
        simpa [div_eq_inv_mul, smul_eq_mul] using
          ((hasFDerivAt_const (L 0) 0).sub
            (hLdiff.differentiableAt (hΩo.mem_nhds h0)).hasFDerivAt).const_mul (((n : ℂ) + 1)⁻¹)
      exact harg.cexp
    have hu0_val : u₀ 0 = 1 := by simp [u₀]
    rw [cGrad_apply, cPartial_def, hu_fd.fderiv, hu0_val, one_smul, hL0]
    simp [cGrad_apply, cPartial_def, div_eq_inv_mul, mul_comm]

theorem isCompletelyIntegrableCanonical_schwarzianSystem {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω)
    (hf : IsLocallyBiholomorphicOn f Ω) :
    (schwarzianSystem f).IsCompletelyIntegrableCanonical Ω := by
  refine ⟨isCanonical_schwarzianSystem hΩo hf, holomorphicOn_schwarzianSystem hΩo hf, ?_⟩
  obtain ⟨u₀, hu₀, _, hpow, _⟩ := exists_differentiableOn_pow_mul_eq_jacobian_zero hΩo hΩc h0 hf
  have hJ0 : complexJacobian f 0 ≠ 0 := (hf.2 0 h0).ne_zero
  let u : Fin (n + 1) → (Fin n → ℂ) → ℂ :=
    Fin.cases u₀ (fun m z ↦ f z m * u₀ z)
  refine ⟨u, ?_, ?_⟩
  · intro α
    refine Fin.cases ?_ ?_ α
    · exact isSolution_schwarzianSystem_of_pow_mul hΩo hf.1 hu₀ hJ0 hpow
    · intro m; exact isSolution_mul_schwarzianSystem hΩo hf hu₀ hJ0 hpow m
  · rw [Fintype.linearIndependent_iff]
    intro c hc α
    have heq : ∀ z ∈ Ω, c 0 * u₀ z + ∑ m : Fin n, c m.succ * (f z m * u₀ z) = 0 := by
      intro z hz
      have h0z := congrArg (fun g : Ω → ℂ ↦ g ⟨z, hz⟩) hc
      simpa [u, Set.domRestrict_apply, Fin.sum_univ_succ] using h0z
    have hu0z : ∀ z ∈ Ω, u₀ z ≠ 0 := fun z hz ↦ by
      intro h; have := hpow z hz; simp [h] at this; exact hJ0 this.symm
    have hlin : ∀ z ∈ Ω, c 0 + ∑ m : Fin n, c m.succ * f z m = 0 := by
      intro z hz
      have := heq z hz
      have hfact : (c 0 + ∑ m : Fin n, c m.succ * f z m) * u₀ z = 0 := by
        rw [add_mul, Finset.sum_mul]
        calc c 0 * u₀ z + ∑ m : Fin n, c m.succ * f z m * u₀ z
            = c 0 * u₀ z + ∑ m : Fin n, c m.succ * (f z m * u₀ z) := by
              congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ = 0 := this
      exact (mul_eq_zero.mp hfact).resolve_right (hu0z z hz)
    -- Differentiate at `0 ∈ Ω`: `jacMatrix f 0` is invertible, so `c m.succ = 0`, then `c 0 = 0`.
    have hev : (fun z ↦ c 0 + ∑ m : Fin n, c m.succ * f z m) =ᶠ[𝓝 (0 : Fin n → ℂ)] 0 :=
      eventually_nhds_iff.mpr ⟨Ω, hlin, hΩo, h0⟩
    have hf0 := hf.1.differentiableAt (hΩo.mem_nhds h0)
    have hgrad : ∀ j : Fin n, ∑ m : Fin n, c m.succ * jacMatrix f 0 m j = 0 := fun j ↦ by
      have hd : HasFDerivAt (fun z ↦ c 0 + ∑ m : Fin n, c m.succ * f z m)
          (∑ m : Fin n, c m.succ • ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin n ↦ ℂ) m).comp (fderiv ℂ f 0))) 0 := by
        have hc0 := hasFDerivAt_const (𝕜 := ℂ) (c 0) (0 : Fin n → ℂ)
        have hs : HasFDerivAt (fun z ↦ ∑ m : Fin n, c m.succ * f z m)
            (∑ m : Fin n, c m.succ • ((ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : Fin n ↦ ℂ) m).comp (fderiv ℂ f 0))) 0 :=
          HasFDerivAt.fun_sum fun m _ ↦
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
              m).hasFDerivAt.comp 0 hf0.hasFDerivAt).const_smul (c m.succ)
        simpa using hc0.fun_add hs
      have hz0 : fderiv ℂ (fun z ↦ c 0 + ∑ m : Fin n, c m.succ * f z m) 0 = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      have h_app := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1))
        (hz0.symm.trans hd.fderiv)
      simpa [sum_apply, smul_apply, smul_eq_mul, jacMatrix_apply,
        cPartial_apply_coord hf0] using h_app.symm
    have hc_succ : ∀ m : Fin n, c m.succ = 0 := by
      have hvec : (jacMatrix f 0)ᵀ *ᵥ (fun m ↦ c m.succ) = 0 := by
        ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using hgrad j
      have hinvT : IsUnit (jacMatrix f 0)ᵀ.det := by rw [Matrix.det_transpose]; exact hf.2 0 h0
      have := congrArg ((jacMatrix f 0)ᵀ⁻¹ *ᵥ ·) hvec
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinvT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact fun m ↦ congrFun this m
    refine Fin.cases ?_ hc_succ α
    have h0_eq := hlin 0 h0
    simpa [hc_succ] using h0_eq

end Papers.arxiv_2208_06934
