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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Papers.arxiv_2208_06934.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.SchwarzianIntegrability
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Section 2 Schwarzian Operator Norm, Bergman Metric, and Polydisk Automorphisms

This module formalizes the Schwarzian matrix and quadratic operator, the polydisk Bergman metric,
the Schwarzian operator norm `‖S_f‖`, the PDE operator norm `‖P‖`, the family `𝓕_α`, and the
automorphism norm-growth estimate from Section 2 of Martin Chuaqui and Rodrigo Hernández,
*Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934`), proved in Lean with
standard Lean axioms.

## Main declarations

* `schwarzianMatrix`, `schwarzianZeroMatrix`, `schwarzianQuad`, `schwarzianZeroQuad`,
  `hessian_schwarzianSystem_eq`: matrix and quadratic-form packaging of Oda's Schwarzian
  coefficients and the Hessian formulation of the Schwarzian PDE system.
* `bergmanNormSq`, `bergmanNorm`, `schwarzianOpNormAt`, `schwarzianOpNorm`,
  `HasBoundedSchwarzian`, `hasSchwarzianBound_iff`: polydisk Bergman norm and Schwarzian operator
  norm with explicit boundedness guards.
* `pdeQuad`, `pdeOpNormAt`, `pdeOpNorm`, `polydiskPDEBounded`, `polydiskFamily`: PDE operator
  norm for canonical completely integrable systems and the normalized family `𝓕_α`.
* `jacMatrix_polydiscMoebius`, `isLocallyBiholomorphicOn_polydiscMoebius`,
  `bergmanNorm_polydiscMoebius_jacMatrix`, `schwarzianCoeff_polydiscMoebius`,
  `schwarzianQuad_polydiscMoebius`, `schwarzianOpNorm_polydiscMoebius_le`,
  `schwarzianOpNorm_comp_polydiscMoebius_le`: Jacobian, Bergman-metric invariance, explicit
  Schwarzian formulas, norm bound `2√2 ‖a‖`, and automorphism composition inequality.

## Source correspondence

* Section 2 (lines 139–249): Definitions 2.1–2.2, Hessian equation `(2.3)`, Bergman and
  Schwarzian norms, PDE norm `‖P‖`, family `𝓕_α`, polydisk automorphisms `(2.4)`–`(2.5)`,
  automorphism norm bound, and composition inequality `(2.6)`.

## Formalization Notes

* In line 198, `S^k_{ij} ψ(z) = 0` is stated for `i ≠ j, k ≠ j`; here the omitted hypothesis
  `i ≠ k` is made explicit, since `S^k_{kj} ψ(z)` can be nonzero when `j ≠ k` (line 197).
* Note that in dimension `n = 1`, `S^0_{00} ψ = 0`, and in dimension `n = 0`, the unit-sphere
  supremum is empty (`0`), so boundedness of `‖S_f‖ ≤ α` requires `0 ≤ α`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2208_06934

/-! ### Schwarzian Matrices, Quadratic Operators, and Hessian System -/

/-- The `n × n` Schwarzian coefficient matrix `S^k_f(z) = (S^k_{ij} f(z))_{i,j}`. -/
@[nolint defsWithUnderscore]
def schwarzianMatrix {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (k : Fin n) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ schwarzianCoeff f k i j z

/-- The `n × n` zeroth-order Schwarzian matrix `S^0_f(z) = (S^0_{ij} f(z))_{i,j}`. -/
@[nolint defsWithUnderscore]
def schwarzianZeroMatrix {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ schwarzianZeroCoeff f i j z

/-- Definitional unfolding of `schwarzianMatrix`. -/
lemma schwarzianMatrix_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (k : Fin n) (z : Fin n → ℂ) :
    schwarzianMatrix f k z = Matrix.of fun i j ↦ schwarzianCoeff f k i j z := by rfl

/-- Definitional unfolding of `schwarzianZeroMatrix`. -/
lemma schwarzianZeroMatrix_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) :
    schwarzianZeroMatrix f z = Matrix.of fun i j ↦ schwarzianZeroCoeff f i j z := by rfl

/-- Entrywise evaluation of `schwarzianMatrix`. -/
@[simp] lemma schwarzianMatrix_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (k : Fin n) (z : Fin n → ℂ) (i j : Fin n) :
    schwarzianMatrix f k z i j = schwarzianCoeff f k i j z := by rfl

/-- Entrywise evaluation of `schwarzianZeroMatrix`. -/
@[simp] lemma schwarzianZeroMatrix_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (i j : Fin n) :
    schwarzianZeroMatrix f z i j = schwarzianZeroCoeff f i j z := by rfl

/-- The Schwarzian derivative operator `S_f(z)(v)` acting quadratically on `v : Fin n → ℂ`,
with `k`-th coordinate `v ⬝ᵥ (S^k_f(z) *ᵥ v)`. -/
@[nolint defsWithUnderscore]
def schwarzianQuad {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ v ⬝ᵥ (schwarzianMatrix f k z *ᵥ v)

/-- The zeroth-order Schwarzian quadratic form `S^0_f(z)(v) = v ⬝ᵥ (S^0_f(z) *ᵥ v)`. -/
@[nolint defsWithUnderscore]
def schwarzianZeroQuad {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) : ℂ :=
  v ⬝ᵥ (schwarzianZeroMatrix f z *ᵥ v)

/-- Definitional unfolding of `schwarzianQuad`. -/
lemma schwarzianQuad_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) :
    schwarzianQuad f z v = fun k ↦ v ⬝ᵥ (schwarzianMatrix f k z *ᵥ v) := by rfl

/-- Definitional unfolding of `schwarzianZeroQuad`. -/
lemma schwarzianZeroQuad_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) :
    schwarzianZeroQuad f z v = v ⬝ᵥ (schwarzianZeroMatrix f z *ᵥ v) := by rfl

/-- Coordinate evaluation of `schwarzianQuad`. -/
@[simp] lemma schwarzianQuad_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) (k : Fin n) :
    schwarzianQuad f z v k = v ⬝ᵥ (schwarzianMatrix f k z *ᵥ v) := by rfl

/-- Double-sum expansion of `schwarzianQuad`. -/
lemma schwarzianQuad_apply_eq_sum {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) (k : Fin n) :
    schwarzianQuad f z v k = ∑ i, ∑ j, v i * v j * schwarzianCoeff f k i j z := by
  rw [schwarzianQuad_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [schwarzianMatrix_apply]; ring

/-- Double-sum expansion of `schwarzianZeroQuad`. -/
lemma schwarzianZeroQuad_eq_sum {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) :
    schwarzianZeroQuad f z v = ∑ i, ∑ j, v i * v j * schwarzianZeroCoeff f i j z := by
  rw [schwarzianZeroQuad_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [schwarzianZeroMatrix_apply]; ring

/-- Vanishing of `schwarzianQuad` at `v = 0`. -/
@[simp] lemma schwarzianQuad_zero_right {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) : schwarzianQuad f z 0 = 0 := by
  ext k; simp [schwarzianQuad]

/-- Vanishing of `schwarzianZeroQuad` at `v = 0`. -/
@[simp] lemma schwarzianZeroQuad_zero_right {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) : schwarzianZeroQuad f z 0 = 0 := by
  simp [schwarzianZeroQuad]

/-- Quadratic homogeneity of `schwarzianQuad` under complex scalar multiplication. -/
lemma schwarzianQuad_smul {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) :
    schwarzianQuad f z (c • v) = c ^ 2 • schwarzianQuad f z v := by
  ext k
  simp only [schwarzianQuad_apply_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic homogeneity of `schwarzianZeroQuad` under complex scalar multiplication. -/
lemma schwarzianZeroQuad_smul {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) :
    schwarzianZeroQuad f z (c • v) = c ^ 2 * schwarzianZeroQuad f z v := by
  simp only [schwarzianZeroQuad_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic Hessian form of the Schwarzian PDE system at a solution `u` on `Ω`:
`∑ i, ∑ j, v_i v_j ∂_i ∂_j u(z) = ∑ k, S_f(z)(v)_k ∂_k u(z) + S^0_f(z)(v) u(z)`. -/
theorem hessian_schwarzianSystem_eq {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℂ) → ℂ}
    (hsol : (schwarzianSystem f).IsSolution Ω u) {z : Fin n → ℂ} (hz : z ∈ Ω)
    (v : Fin n → ℂ) :
    ∑ i, ∑ j, v i * v j * cPartial2 i j u z =
      ∑ k, schwarzianQuad f z v k * cPartial k u z + schwarzianZeroQuad f z v * u z := by
  have h1 : ∀ i j, v i * v j * cPartial2 i j u z =
      ∑ k, (v i * v j * schwarzianCoeff f k i j z) * cPartial k u z +
        (v i * v j * schwarzianZeroCoeff f i j z) * u z := fun i j ↦ by
    have hij := hsol.2 z hz i j
    rw [schwarzianSystem_P, schwarzianSystem_P0] at hij
    rw [hij, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  calc ∑ i, ∑ j, v i * v j * cPartial2 i j u z
      = ∑ i, ∑ j, (∑ k, (v i * v j * schwarzianCoeff f k i j z) * cPartial k u z +
          (v i * v j * schwarzianZeroCoeff f i j z) * u z) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
    _ = (∑ i, ∑ j, ∑ k, (v i * v j * schwarzianCoeff f k i j z) * cPartial k u z) +
          (∑ i, ∑ j, (v i * v j * schwarzianZeroCoeff f i j z) * u z) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ k, schwarzianQuad f z v k * cPartial k u z + schwarzianZeroQuad f z v * u z := by
        congr 1
        · calc ∑ i, ∑ j, ∑ k, (v i * v j * schwarzianCoeff f k i j z) * cPartial k u z
              = ∑ i, ∑ k, ∑ j, (v i * v j * schwarzianCoeff f k i j z) * cPartial k u z :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, (v i * v j * schwarzianCoeff f k i j z) * cPartial k u z :=
                Finset.sum_comm
            _ = ∑ k, schwarzianQuad f z v k * cPartial k u z := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [schwarzianQuad_apply_eq_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        · rw [schwarzianZeroQuad_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-! ### Polydisk Bergman Norm and Schwarzian Operator Norm -/

/-- Squared Bergman norm `‖v‖_z^2 = 2 ∑ i, |v_i|^2 / (1 - |z_i|^2)^2` on the polydisk. -/
@[nolint defsWithUnderscore]
def bergmanNormSq {n : ℕ} (z v : Fin n → ℂ) : ℝ :=
  2 * ∑ i, ‖v i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2

/-- Bergman norm `‖v‖_z = √(2 ∑ i, |v_i|^2 / (1 - |z_i|^2)^2)` on the polydisk. -/
@[nolint defsWithUnderscore]
def bergmanNorm {n : ℕ} (z v : Fin n → ℂ) : ℝ :=
  Real.sqrt (bergmanNormSq z v)

/-- Definitional unfolding of `bergmanNormSq`. -/
lemma bergmanNormSq_def {n : ℕ} (z v : Fin n → ℂ) :
    bergmanNormSq z v = 2 * ∑ i, ‖v i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 := by rfl

/-- Definitional unfolding of `bergmanNorm`. -/
lemma bergmanNorm_def {n : ℕ} (z v : Fin n → ℂ) :
    bergmanNorm z v = Real.sqrt (bergmanNormSq z v) := by rfl

/-- Nonnegativity of `bergmanNormSq`. -/
lemma bergmanNormSq_nonneg {n : ℕ} (z v : Fin n → ℂ) : 0 ≤ bergmanNormSq z v :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `bergmanNorm`. -/
@[simp] lemma bergmanNorm_nonneg {n : ℕ} (z v : Fin n → ℂ) : 0 ≤ bergmanNorm z v :=
  Real.sqrt_nonneg _

/-- Square of `bergmanNorm` equals `bergmanNormSq`. -/
@[simp] lemma bergmanNorm_sq {n : ℕ} (z v : Fin n → ℂ) :
    bergmanNorm z v ^ 2 = bergmanNormSq z v :=
  Real.sq_sqrt (bergmanNormSq_nonneg z v)

/-- Vanishing of `bergmanNormSq` at `v = 0`. -/
@[simp] lemma bergmanNormSq_zero_right {n : ℕ} (z : Fin n → ℂ) : bergmanNormSq z 0 = 0 := by
  simp [bergmanNormSq_def]

/-- Vanishing of `bergmanNorm` at `v = 0`. -/
@[simp] lemma bergmanNorm_zero_right {n : ℕ} (z : Fin n → ℂ) : bergmanNorm z 0 = 0 := by
  simp [bergmanNorm_def]

/-- Negation invariance of `bergmanNormSq`. -/
@[simp] lemma bergmanNormSq_neg {n : ℕ} (z v : Fin n → ℂ) :
    bergmanNormSq z (-v) = bergmanNormSq z v := by
  simp [bergmanNormSq_def]

/-- Negation invariance of `bergmanNorm`. -/
@[simp] lemma bergmanNorm_neg {n : ℕ} (z v : Fin n → ℂ) :
    bergmanNorm z (-v) = bergmanNorm z v := by
  simp [bergmanNorm_def]

/-- Complex scalar scaling of `bergmanNormSq`. -/
lemma bergmanNormSq_smul {n : ℕ} (z : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) :
    bergmanNormSq z (c • v) = ‖c‖ ^ 2 * bergmanNormSq z v := by
  simp only [bergmanNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, div_eq_mul_inv,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Complex scalar homogeneity of `bergmanNorm`. -/
@[simp] lemma bergmanNorm_smul {n : ℕ} (z : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) :
    bergmanNorm z (c • v) = ‖c‖ * bergmanNorm z v := by
  rw [bergmanNorm_def, bergmanNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← bergmanNorm_def]

/-- Real scalar homogeneity of `bergmanNorm`. -/
@[simp] lemma bergmanNorm_real_smul {n : ℕ} (z : Fin n → ℂ) (c : ℝ) (v : Fin n → ℂ) :
    bergmanNorm z (c • v) = |c| * bergmanNorm z v := by
  have hc : c • v = (c : ℂ) • v := by ext i; simp
  rw [hc, bergmanNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Triangle inequality for the polydisk Bergman norm. -/
lemma bergmanNorm_add_le {n : ℕ} (z u v : Fin n → ℂ) :
    bergmanNorm z (u + v) ≤ bergmanNorm z u + bergmanNorm z v := by
  let w : Fin n → ℂ := fun i ↦ ((Real.sqrt 2 / (1 - ‖z i‖ ^ 2) : ℝ) : ℂ)
  have hnorm : ∀ x : Fin n → ℂ, bergmanNorm z x = ‖WithLp.toLp 2 (fun i ↦ w i * x i)‖ := by
    intro x
    rw [EuclideanSpace.norm_eq, bergmanNorm_def, bergmanNormSq_def, Finset.mul_sum]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg
      (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt zero_le_two, sq_abs]
    ring
  rw [hnorm (u + v), hnorm u, hnorm v]
  have hadd : WithLp.toLp 2 (fun i ↦ w i * (u + v) i) =
      WithLp.toLp 2 (fun i ↦ w i * u i) + WithLp.toLp 2 (fun i ↦ w i * v i) := by
    ext i; simp [mul_add]
  rw [hadd]
  exact norm_add_le _ _

/-- Bergman norm at the origin equals `√2` times the Euclidean norm. -/
@[simp] lemma bergmanNorm_zero {n : ℕ} (v : Fin n → ℂ) :
    bergmanNorm 0 v = Real.sqrt 2 * euclidNorm v := by
  rw [bergmanNorm_def, bergmanNormSq_def, euclidNorm_def, ← Real.sqrt_mul zero_le_two]
  congr 1; simp

/-- Nondegeneracy of the Bergman norm at any point `z ∈ polydisk n`. -/
lemma bergmanNorm_eq_zero_iff {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) (v : Fin n → ℂ) :
    bergmanNorm z v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsq : bergmanNormSq z v = 0 := by rw [← bergmanNorm_sq, h, sq, mul_zero]
  rw [bergmanNormSq_def, mul_eq_zero, or_iff_right two_ne_zero] at hsq
  have hterm : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq
  ext i
  have hi := hterm i (Finset.mem_univ i)
  have hden : 0 < (1 - ‖z i‖ ^ 2) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_polydisk_iff.mp hz i) two_ne_zero))
  rw [div_eq_zero_iff, or_iff_left hden.ne'] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- For `z ∈ polydisk n`, the Euclidean norm is bounded by the Bergman norm at `z`. -/
lemma euclidNorm_le_bergmanNorm {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    (v : Fin n → ℂ) : euclidNorm v ≤ bergmanNorm z v := by
  rw [euclidNorm_def, bergmanNorm_def, bergmanNormSq_def]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖v i‖ ^ 2
      ≤ ∑ i, ‖v i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos : 0 < 1 - ‖z i‖ ^ 2 :=
          sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_polydisk_iff.mp hz i) two_ne_zero)
        have hle1 : (1 - ‖z i‖ ^ 2) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ‖z i‖]
        exact le_div_iff₀ (sq_pos_of_pos hpos) |>.mpr (mul_le_of_le_one_right (sq_nonneg _) hle1)
    _ ≤ 2 * ∑ i, ‖v i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
          one_le_two

/-- Pointwise upper bound on `bergmanNorm z w` in terms of `euclidNorm w` at `z ∈ polydisk n`. -/
lemma bergmanNorm_le_of_euclidNorm {n : ℕ} {z : Fin n → ℂ} (w : Fin n → ℂ) :
    bergmanNorm z w ≤ Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) * euclidNorm w := by
  rw [bergmanNorm_def, bergmanNormSq_def, euclidNorm_def,
    ← Real.sqrt_mul (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (sq_nonneg _)))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [div_eq_mul_inv, one_div, mul_comm ((1 - ‖z i‖ ^ 2) ^ 2)⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg (1 - ‖z i‖ ^ 2)))
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ i)

/-- Pointwise Schwarzian operator norm `‖S_f(z)‖ = sup_{‖v‖_z = 1} ‖S_f(z)(v)‖_z`. -/
@[nolint defsWithUnderscore]
def schwarzianOpNormAt {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℝ :=
  sSup {bergmanNorm z (schwarzianQuad f z v) | (v : Fin n → ℂ) (_ : bergmanNorm z v = 1)}

/-- Global Schwarzian operator norm `‖S_f‖ = sup_{z ∈ ℙ^n} ‖S_f(z)‖`. -/
@[nolint defsWithUnderscore]
def schwarzianOpNorm {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) : ℝ :=
  sSup {schwarzianOpNormAt f z | z ∈ polydisk n}

/-- Definitional unfolding of `schwarzianOpNormAt`. -/
lemma schwarzianOpNormAt_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    schwarzianOpNormAt f z =
      sSup {bergmanNorm z (schwarzianQuad f z v) | (v : Fin n → ℂ) (_ : bergmanNorm z v = 1)} := by
  rfl

/-- Definitional unfolding of `schwarzianOpNorm`. -/
lemma schwarzianOpNorm_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    schwarzianOpNorm f = sSup {schwarzianOpNormAt f z | z ∈ polydisk n} := by rfl

/-- The set of values defining `schwarzianOpNormAt f z` is bounded above whenever
`z ∈ polydisk n`. -/
lemma bddAbove_schwarzianOpNormAt {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    BddAbove
      {bergmanNorm z (schwarzianQuad f z v) | (v : Fin n → ℂ) (_ : bergmanNorm z v = 1)} := by
  let C : ℝ := Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) *
    Real.sqrt (∑ k, ∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2)
  refine ⟨C, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have heuc : euclidNorm v ≤ 1 := by simpa [hv] using euclidNorm_le_bergmanNorm hz v
  have hquad : euclidNorm (schwarzianQuad f z v) ≤
      Real.sqrt (∑ k, ∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 2 := by
    rw [euclidNorm_def, ← Real.sqrt_sq (sq_nonneg (euclidNorm v)),
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k, ‖schwarzianQuad f z v k‖ ^ 2
        ≤ ∑ k, (∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 4 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hrow : ‖schwarzianQuad f z v k‖ ≤
              Real.sqrt (∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 2 := by
            have h1 : ‖schwarzianQuad f z v k‖ ≤
                euclidNorm v * euclidNorm (schwarzianMatrix f k z *ᵥ v) := by
              rw [schwarzianQuad_apply, dotProduct]
              exact norm_dotProduct_le_euclidNorm v (schwarzianMatrix f k z *ᵥ v)
            have h2 := euclidNorm_mulVec_le_frobenius (schwarzianMatrix f k z) v
            calc ‖schwarzianQuad f z v k‖
                ≤ euclidNorm v * (Real.sqrt (∑ i, ∑ j, ‖schwarzianMatrix f k z i j‖ ^ 2) *
                    euclidNorm v) := h1.trans (mul_le_mul_of_nonneg_left h2 (euclidNorm_nonneg v))
              _ = Real.sqrt (∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 2 := by
                  simp only [schwarzianMatrix_apply]; ring
          calc ‖schwarzianQuad f z v k‖ ^ 2
              ≤ (Real.sqrt (∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hrow 2
            _ = (∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 4 := by
                rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
      _ = (∑ k, ∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * (euclidNorm v ^ 2) ^ 2 := by
          rw [← Finset.sum_mul]; ring
  calc bergmanNorm z (schwarzianQuad f z v)
      ≤ Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) * euclidNorm (schwarzianQuad f z v) :=
        bergmanNorm_le_of_euclidNorm _
    _ ≤ Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) *
          (Real.sqrt (∑ k, ∑ i, ∑ j, ‖schwarzianCoeff f k i j z‖ ^ 2) * euclidNorm v ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (Real.sqrt_nonneg _)
    _ ≤ C := by
        rw [← mul_assoc]
        refine mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
        nlinarith [euclidNorm_nonneg v]

/-- Nonnegativity of `schwarzianOpNormAt`. -/
lemma schwarzianOpNormAt_nonneg {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    0 ≤ schwarzianOpNormAt f z := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨v, _, rfl⟩
  exact bergmanNorm_nonneg _ _

/-- Nonnegativity of `schwarzianOpNorm`. -/
lemma schwarzianOpNorm_nonneg {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    0 ≤ schwarzianOpNorm f := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact schwarzianOpNormAt_nonneg f z

/-- Characterization of `schwarzianOpNormAt f z ≤ α` (`0 ≤ α`) at `z ∈ polydisk n` via the
quadratic Bergman-norm inequality for all vectors `v`. -/
lemma schwarzianOpNormAt_le_iff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {α : ℝ} (hα : 0 ≤ α) :
    schwarzianOpNormAt f z ≤ α ↔
      ∀ v : Fin n → ℂ, bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2 := by
  refine ⟨fun hle v ↦ ?_, fun hbound ↦ ?_⟩
  · by_cases hv0 : bergmanNorm z v = 0
    · have hvz : v = 0 := (bergmanNorm_eq_zero_iff hz v).mp hv0
      subst hvz
      simp
    · have hvpos : 0 < bergmanNorm z v :=
        lt_of_le_of_ne (bergmanNorm_nonneg z v) (Ne.symm hv0)
      let r : ℝ := bergmanNorm z v
      let w : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
      have hw_norm : bergmanNorm z w = 1 := by
        rw [bergmanNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
      have hw_le : bergmanNorm z (schwarzianQuad f z w) ≤ schwarzianOpNormAt f z :=
        le_csSup (bddAbove_schwarzianOpNormAt f hz) ⟨w, hw_norm, rfl⟩
      have hquad : bergmanNorm z (schwarzianQuad f z w) =
          (r ^ 2)⁻¹ * bergmanNorm z (schwarzianQuad f z v) := by
        dsimp only [w]
        rw [schwarzianQuad_smul, bergmanNorm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvpos), inv_pow]
      have hmul : (r ^ 2)⁻¹ * bergmanNorm z (schwarzianQuad f z v) ≤ α := by
        rw [← hquad]; exact hw_le.trans hle
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hvpos
      calc bergmanNorm z (schwarzianQuad f z v)
          = r ^ 2 * ((r ^ 2)⁻¹ * bergmanNorm z (schwarzianQuad f z v)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr2.ne', one_mul]
        _ ≤ r ^ 2 * α := mul_le_mul_of_nonneg_left hmul hr2.le
        _ = α * bergmanNorm z v ^ 2 := by rw [mul_comm]
  · refine Real.sSup_le ?_ hα
    rintro _ ⟨v, hv, rfl⟩
    simpa [hv] using hbound v

/-- Predicate expressing that `f` has bounded Schwarzian operator norm at most `α` on `ℙ^n`,
guarding against an unbounded supremum (`¬ BddAbove`). -/
@[nolint defsWithUnderscore]
def HasBoundedSchwarzian {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (α : ℝ) : Prop :=
  BddAbove {schwarzianOpNormAt f z | z ∈ polydisk n} ∧ schwarzianOpNorm f ≤ α

/-- Definitional unfolding of `HasBoundedSchwarzian`. -/
lemma hasBoundedSchwarzian_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (α : ℝ) :
    HasBoundedSchwarzian f α =
      (BddAbove {schwarzianOpNormAt f z | z ∈ polydisk n} ∧ schwarzianOpNorm f ≤ α) := by rfl

/-- Equivalence characterizing a global Schwarzian bound `‖S_f‖ ≤ α` via uniform quadratic
Bergman bounds on `polydisk n` (including `0 ≤ α` for `n = 0`). -/
theorem hasSchwarzianBound_iff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (α : ℝ) :
    (BddAbove {schwarzianOpNormAt f z | z ∈ polydisk n} ∧ schwarzianOpNorm f ≤ α) ↔
      (0 ≤ α ∧
        ∀ z ∈ polydisk n, ∀ v : Fin n → ℂ,
          bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2) := by
  refine ⟨fun ⟨hbdd, hle⟩ ↦ ?_, fun ⟨hα, hbound⟩ ↦ ?_⟩
  · have hα : 0 ≤ α := (schwarzianOpNorm_nonneg f).trans hle
    refine ⟨hα, fun z hz v ↦ ?_⟩
    have hzle : schwarzianOpNormAt f z ≤ α :=
      (le_csSup hbdd ⟨z, hz, rfl⟩).trans hle
    exact (schwarzianOpNormAt_le_iff f hz hα).mp hzle v
  · have hpt : ∀ z ∈ polydisk n, schwarzianOpNormAt f z ≤ α := fun z hz ↦
      (schwarzianOpNormAt_le_iff f hz hα).mpr (hbound z hz)
    refine ⟨⟨α, by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩, Real.sSup_le ?_ hα⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hpt z hz

/-- Equivalence characterization of `HasBoundedSchwarzian`. -/
theorem hasBoundedSchwarzian_iff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (α : ℝ) :
    HasBoundedSchwarzian f α ↔
      (0 ≤ α ∧
        ∀ z ∈ polydisk n, ∀ v : Fin n → ℂ,
          bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2) :=
  hasSchwarzianBound_iff f α

/-! ### PDE Operator Norm `‖P‖` and Family `𝓕_α` -/

/-- Quadratic operator associated to the first-order coefficients `P^k_{ij}` of a
`SchwarzianPDE`. -/
@[nolint defsWithUnderscore]
def pdeQuad {n : ℕ} (S : SchwarzianPDE n) (z v : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ v ⬝ᵥ (Matrix.of (fun i j ↦ S.P k i j z) *ᵥ v)

/-- Definitional unfolding of `pdeQuad`. -/
lemma pdeQuad_def {n : ℕ} (S : SchwarzianPDE n) (z v : Fin n → ℂ) :
    pdeQuad S z v = fun k ↦ v ⬝ᵥ (Matrix.of (fun i j ↦ S.P k i j z) *ᵥ v) := by rfl

/-- Coordinate evaluation of `pdeQuad`. -/
@[simp] lemma pdeQuad_apply {n : ℕ} (S : SchwarzianPDE n) (z v : Fin n → ℂ) (k : Fin n) :
    pdeQuad S z v k = v ⬝ᵥ (Matrix.of (fun i j ↦ S.P k i j z) *ᵥ v) := by rfl

/-- Double-sum expansion of `pdeQuad`. -/
lemma pdeQuad_apply_eq_sum {n : ℕ} (S : SchwarzianPDE n) (z v : Fin n → ℂ) (k : Fin n) :
    pdeQuad S z v k = ∑ i, ∑ j, v i * v j * S.P k i j z := by
  rw [pdeQuad_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply]; ring

/-- Quadratic homogeneity of `pdeQuad` under complex scalar multiplication. -/
lemma pdeQuad_smul {n : ℕ} (S : SchwarzianPDE n) (z : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) :
    pdeQuad S z (c • v) = c ^ 2 • pdeQuad S z v := by
  ext k
  simp only [pdeQuad_apply_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `pdeQuad (schwarzianSystem f)` coincides with `schwarzianQuad f`. -/
@[simp] lemma pdeQuad_schwarzianSystem {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z v : Fin n → ℂ) : pdeQuad (schwarzianSystem f) z v = schwarzianQuad f z v := by
  ext k; rw [pdeQuad_apply_eq_sum, schwarzianQuad_apply_eq_sum]; rfl

/-- Pointwise PDE operator norm `‖P(z)‖ = sup_{‖v‖_z = 1} ‖P(z)(v)‖_z`. -/
@[nolint defsWithUnderscore]
def pdeOpNormAt {n : ℕ} (S : SchwarzianPDE n) (z : Fin n → ℂ) : ℝ :=
  sSup {bergmanNorm z (pdeQuad S z v) | (v : Fin n → ℂ) (_ : bergmanNorm z v = 1)}

/-- Global PDE operator norm `‖P‖ = sup_{z ∈ ℙ^n} ‖P(z)‖`. -/
@[nolint defsWithUnderscore]
def pdeOpNorm {n : ℕ} (S : SchwarzianPDE n) : ℝ :=
  sSup {pdeOpNormAt S z | z ∈ polydisk n}

/-- Definitional unfolding of `pdeOpNormAt`. -/
lemma pdeOpNormAt_def {n : ℕ} (S : SchwarzianPDE n) (z : Fin n → ℂ) :
    pdeOpNormAt S z =
      sSup {bergmanNorm z (pdeQuad S z v) | (v : Fin n → ℂ) (_ : bergmanNorm z v = 1)} := by rfl

/-- Definitional unfolding of `pdeOpNorm`. -/
lemma pdeOpNorm_def {n : ℕ} (S : SchwarzianPDE n) :
    pdeOpNorm S = sSup {pdeOpNormAt S z | z ∈ polydisk n} := by rfl

/-- The set of values defining `pdeOpNormAt S z` is bounded above whenever `z ∈ polydisk n`. -/
lemma bddAbove_pdeOpNormAt {n : ℕ} (S : SchwarzianPDE n)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    BddAbove {bergmanNorm z (pdeQuad S z v) | (v : Fin n → ℂ) (_ : bergmanNorm z v = 1)} := by
  let C : ℝ := Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) *
    Real.sqrt (∑ k, ∑ i, ∑ j, ‖S.P k i j z‖ ^ 2)
  refine ⟨C, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have heuc : euclidNorm v ≤ 1 := by simpa [hv] using euclidNorm_le_bergmanNorm hz v
  have hquad : euclidNorm (pdeQuad S z v) ≤
      Real.sqrt (∑ k, ∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 2 := by
    rw [euclidNorm_def, ← Real.sqrt_sq (sq_nonneg (euclidNorm v)),
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k, ‖pdeQuad S z v k‖ ^ 2
        ≤ ∑ k, (∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 4 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hrow : ‖pdeQuad S z v k‖ ≤
              Real.sqrt (∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 2 := by
            have h1 : ‖pdeQuad S z v k‖ ≤
                euclidNorm v * euclidNorm (Matrix.of (fun i j ↦ S.P k i j z) *ᵥ v) := by
              rw [pdeQuad_apply, dotProduct]
              exact norm_dotProduct_le_euclidNorm v _
            have h2 := euclidNorm_mulVec_le_frobenius (Matrix.of fun i j ↦ S.P k i j z) v
            calc ‖pdeQuad S z v k‖
                ≤ euclidNorm v * (Real.sqrt (∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (euclidNorm_nonneg v))
              _ = Real.sqrt (∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 2 := by ring
          calc ‖pdeQuad S z v k‖ ^ 2
              ≤ (Real.sqrt (∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hrow 2
            _ = (∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 4 := by
                rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
      _ = (∑ k, ∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * (euclidNorm v ^ 2) ^ 2 := by
          rw [← Finset.sum_mul]; ring
  calc bergmanNorm z (pdeQuad S z v)
      ≤ Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) * euclidNorm (pdeQuad S z v) :=
        bergmanNorm_le_of_euclidNorm _
    _ ≤ Real.sqrt (2 * ∑ i, 1 / (1 - ‖z i‖ ^ 2) ^ 2) *
          (Real.sqrt (∑ k, ∑ i, ∑ j, ‖S.P k i j z‖ ^ 2) * euclidNorm v ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (Real.sqrt_nonneg _)
    _ ≤ C := by
        rw [← mul_assoc]
        refine mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
        nlinarith [euclidNorm_nonneg v]

/-- Nonnegativity of `pdeOpNormAt`. -/
lemma pdeOpNormAt_nonneg {n : ℕ} (S : SchwarzianPDE n) (z : Fin n → ℂ) :
    0 ≤ pdeOpNormAt S z := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨v, _, rfl⟩
  exact bergmanNorm_nonneg _ _

/-- Nonnegativity of `pdeOpNorm`. -/
lemma pdeOpNorm_nonneg {n : ℕ} (S : SchwarzianPDE n) : 0 ≤ pdeOpNorm S := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact pdeOpNormAt_nonneg S z

/-- Pointwise PDE operator norm of `schwarzianSystem f` equals `schwarzianOpNormAt f`. -/
@[simp] lemma pdeOpNormAt_schwarzianSystem {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) : pdeOpNormAt (schwarzianSystem f) z = schwarzianOpNormAt f z := by
  simp [pdeOpNormAt_def, schwarzianOpNormAt_def]

/-- Global PDE operator norm of `schwarzianSystem f` equals `schwarzianOpNorm f`. -/
@[simp] lemma pdeOpNorm_schwarzianSystem {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    pdeOpNorm (schwarzianSystem f) = schwarzianOpNorm f := by
  simp [pdeOpNorm_def, schwarzianOpNorm_def]

/-- Whenever the Schwarzian coefficients of `f` at `z` agree with `S.P` at `z`,
`pdeOpNormAt S z = schwarzianOpNormAt f z`. -/
lemma pdeOpNormAt_eq_schwarzianOpNormAt {n : ℕ} {S : SchwarzianPDE n}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ}
    (hP : ∀ k i j, schwarzianCoeff f k i j z = S.P k i j z) :
    pdeOpNormAt S z = schwarzianOpNormAt f z := by
  have hq : ∀ v, pdeQuad S z v = schwarzianQuad f z v := fun v ↦ by
    ext k; rw [pdeQuad_apply_eq_sum, schwarzianQuad_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP]
  simp [pdeOpNormAt_def, schwarzianOpNormAt_def, hq]

/-- Whenever the Schwarzian coefficients of `f` agree with `S.P` on `polydisk n`,
`pdeOpNorm S = schwarzianOpNorm f`. -/
theorem pdeOpNorm_eq_schwarzianOpNorm {n : ℕ} {S : SchwarzianPDE n}
    {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hP : ∀ z ∈ polydisk n, ∀ k i j, schwarzianCoeff f k i j z = S.P k i j z) :
    pdeOpNorm S = schwarzianOpNorm f := by
  rw [pdeOpNorm_def, schwarzianOpNorm_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hzr⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, hzr⟩ ↦ ⟨z, hz, ?_⟩⟩
  · rw [← pdeOpNormAt_eq_schwarzianOpNormAt (hP z hz)]; exact hzr
  · rw [pdeOpNormAt_eq_schwarzianOpNormAt (hP z hz)]; exact hzr

/-- Around every point `z₀ ∈ polydisk n`, a completely integrable canonical Schwarzian PDE system
`S` on `polydisk n` locally agrees with `schwarzianSystem f` for some locally biholomorphic map
`f`, and hence `pdeOpNormAt S z = schwarzianOpNormAt f z` on an open neighborhood of `z₀`. -/
theorem exists_nhds_isLocallyBiholomorphicOn_pdeOpNormAt_eq {n : ℕ} {S : SchwarzianPDE n}
    (hS : S.IsCompletelyIntegrableCanonical (polydisk n))
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ polydisk n) :
    ∃ U ⊆ polydisk n, IsOpen U ∧ z₀ ∈ U ∧ ∃ f : (Fin n → ℂ) → (Fin n → ℂ),
      IsLocallyBiholomorphicOn f U ∧
      ∀ z ∈ U, pdeOpNormAt S z = schwarzianOpNormAt f z := by
  obtain ⟨U, hUsub, hUopen, hz₀U, f, hf, hcoeff⟩ :=
    exists_nhds_isLocallyBiholomorphicOn_schwarzianSystem_eq
      (isOpen_polydisk n) (convex_polydisk n).isPreconnected hS hz₀
  exact ⟨U, hUsub, hUopen, hz₀U, f, hf, fun z hz ↦
    pdeOpNormAt_eq_schwarzianOpNormAt fun k i j ↦ (hcoeff z hz k i j).1⟩

/-- Predicate expressing that `S` is a completely integrable canonical Schwarzian PDE system on
`polydisk n` with PDE operator norm bounded above by `α`. -/
@[nolint defsWithUnderscore]
def polydiskPDEBounded {n : ℕ} (S : SchwarzianPDE n) (α : ℝ) : Prop :=
  S.IsCompletelyIntegrableCanonical (polydisk n) ∧
    BddAbove {pdeOpNormAt S z | z ∈ polydisk n} ∧ pdeOpNorm S ≤ α

/-- Definitional unfolding of `polydiskPDEBounded`. -/
lemma polydiskPDEBounded_def {n : ℕ} (S : SchwarzianPDE n) (α : ℝ) :
    polydiskPDEBounded S α =
      (S.IsCompletelyIntegrableCanonical (polydisk n) ∧
        BddAbove {pdeOpNormAt S z | z ∈ polydisk n} ∧ pdeOpNorm S ≤ α) := by rfl

/-- The family `𝓕_α` of locally biholomorphic maps `f : ℙ^n → ℂ^n` normalized by `f(0) = 0`,
`Df(0) = I`, and `‖S_f‖ ≤ α`. -/
@[nolint defsWithUnderscore]
def polydiskFamily (n : ℕ) (α : ℝ) : Set ((Fin n → ℂ) → (Fin n → ℂ)) :=
  {f | IsLocallyBiholomorphicOn f (polydisk n) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧
    BddAbove {schwarzianOpNormAt f z | z ∈ polydisk n} ∧ schwarzianOpNorm f ≤ α}

/-- Definitional unfolding of `polydiskFamily`. -/
lemma polydiskFamily_def (n : ℕ) (α : ℝ) :
    polydiskFamily n α =
      {f | IsLocallyBiholomorphicOn f (polydisk n) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧
        BddAbove {schwarzianOpNormAt f z | z ∈ polydisk n} ∧ schwarzianOpNorm f ≤ α} := by rfl

/-- Membership characterization for `polydiskFamily`. -/
@[simp] lemma mem_polydiskFamily_iff {n : ℕ} {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} :
    f ∈ polydiskFamily n α ↔
      IsLocallyBiholomorphicOn f (polydisk n) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧
        BddAbove {schwarzianOpNormAt f z | z ∈ polydisk n} ∧ schwarzianOpNorm f ≤ α := by rfl

/-- Membership characterization for `polydiskFamily` using `fderiv ℂ f 0 = id`. -/
lemma mem_polydiskFamily_iff_fderiv {n : ℕ} {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} :
    f ∈ polydiskFamily n α ↔
      IsLocallyBiholomorphicOn f (polydisk n) ∧ f 0 = 0 ∧
        fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) ∧
        HasBoundedSchwarzian f α := by
  rw [mem_polydiskFamily_iff, hasBoundedSchwarzian_def]
  refine ⟨fun ⟨hbih, hf0, hjac, hbdd, hle⟩ ↦ ⟨hbih, hf0, ?_, hbdd, hle⟩,
    fun ⟨hbih, hf0, hfd, hbdd, hle⟩ ↦ ⟨hbih, hf0, ?_, hbdd, hle⟩⟩
  · exact (fderiv_eq_id_iff_jacMatrix_eq_one
      (hbih.1.differentiableAt ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n)))).mpr hjac
  · exact (fderiv_eq_id_iff_jacMatrix_eq_one
      (hbih.1.differentiableAt ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n)))).mp hfd

/-- Membership characterization for `polydiskFamily` via the uniform quadratic Bergman bound. -/
lemma mem_polydiskFamily_iff_bound {n : ℕ} {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} :
    f ∈ polydiskFamily n α ↔
      IsLocallyBiholomorphicOn f (polydisk n) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧ 0 ≤ α ∧
        ∀ z ∈ polydisk n, ∀ v : Fin n → ℂ,
          bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2 := by
  rw [mem_polydiskFamily_iff]
  simp only [hasSchwarzianBound_iff f α]

/-- The identity map belongs to `polydiskFamily n α` whenever `0 ≤ α`. -/
lemma id_mem_polydiskFamily {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    (id : (Fin n → ℂ) → (Fin n → ℂ)) ∈ polydiskFamily n α := by
  rw [mem_polydiskFamily_iff_bound]
  have hid_bih : IsLocallyBiholomorphicOn (id : (Fin n → ℂ) → (Fin n → ℂ)) (polydisk n) := by
    rw [isLocallyBiholomorphicOn_iff]
    exact ⟨differentiableOn_id, fun z _ ↦ by
      rw [complexJacobian_def, jacMatrix_id, Matrix.det_one]; exact one_ne_zero⟩
  have hid_quad : ∀ z v, schwarzianQuad (id : (Fin n → ℂ) → (Fin n → ℂ)) z v = 0 := by
    intro z v; ext k
    rw [schwarzianQuad_apply_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hcoeff : schwarzianCoeff (id : (Fin n → ℂ) → (Fin n → ℂ)) k i j z = 0 := by
      have hid2 : ∀ l, cPartial2 i j (fun w : Fin n → ℂ ↦ w l) z = 0 := fun l ↦ by
        have hc : cPartial j (fun w : Fin n → ℂ ↦ w l) =
            fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) l j := funext fun w ↦ by
          change cPartial j (fun x ↦ id x l) w = _; rw [← jacMatrix_apply, jacMatrix_id]
        rw [cPartial2_def, hc, cPartial_def, fderiv_const_apply, zero_apply]
      have hJ : complexJacobian (id : (Fin n → ℂ) → (Fin n → ℂ)) = fun _ ↦ 1 := by
        ext w; rw [complexJacobian_def, jacMatrix_id, Matrix.det_one]
      have hJ1 : ∀ m, cPartial m (complexJacobian (id : (Fin n → ℂ) → (Fin n → ℂ))) z = 0 :=
        fun m ↦ by rw [hJ, cPartial_def, fderiv_const_apply, zero_apply]
      simp [schwarzianCoeff_def, hid2, hJ1]
    simp [hcoeff]
  refine ⟨hid_bih, rfl, jacMatrix_id 0, hα, fun z _ v ↦ ?_⟩
  rw [hid_quad, bergmanNorm_zero_right]
  exact mul_nonneg hα (sq_nonneg _)

/-- Monotonicity of `polydiskFamily` in the Schwarzian norm bound `α`. -/
lemma polydiskFamily_mono {n : ℕ} {α β : ℝ} (hαβ : α ≤ β) :
    polydiskFamily n α ⊆ polydiskFamily n β := fun _ hf ↦
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.trans hαβ⟩

/-- For negative `α`, `polydiskFamily n α` is empty. -/
lemma polydiskFamily_eq_empty_of_neg {n : ℕ} {α : ℝ} (hα : α < 0) :
    polydiskFamily n α = ∅ := by
  ext f; simp only [Set.mem_empty_iff_false, iff_false]
  intro hf
  have hnonneg : 0 ≤ α := (mem_polydiskFamily_iff_bound.mp hf).2.2.2.1
  linarith

/-- Every locally biholomorphic map `f` on `polydisk n` satisfying `HasBoundedSchwarzian f α`
induces a completely integrable canonical PDE system `schwarzianSystem f` satisfying
`polydiskPDEBounded (schwarzianSystem f) α`. -/
theorem polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {α : ℝ}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hbd : HasBoundedSchwarzian f α) :
    polydiskPDEBounded (schwarzianSystem f) α := by
  refine ⟨isCompletelyIntegrableCanonical_schwarzianSystem
    (isOpen_polydisk n) (convex_polydisk n) (zero_mem_polydisk n) hf, ?_, ?_⟩
  · simpa [pdeOpNormAt_schwarzianSystem] using hbd.1
  · simpa [pdeOpNorm_schwarzianSystem] using hbd.2

/-- Characterization of `pdeOpNormAt S z ≤ α` (`0 ≤ α`) at `z ∈ polydisk n` via the
quadratic Bergman-norm inequality for all vectors `v`. -/
lemma pdeOpNormAt_le_iff {n : ℕ} (S : SchwarzianPDE n)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) {α : ℝ} (hα : 0 ≤ α) :
    pdeOpNormAt S z ≤ α ↔
      ∀ v : Fin n → ℂ, bergmanNorm z (pdeQuad S z v) ≤ α * bergmanNorm z v ^ 2 := by
  refine ⟨fun hle v ↦ ?_, fun hbound ↦ ?_⟩
  · by_cases hv0 : bergmanNorm z v = 0
    · have hvz : v = 0 := (bergmanNorm_eq_zero_iff hz v).mp hv0
      subst hvz
      have hp0 : pdeQuad S z 0 = 0 := by ext k; simp
      rw [hp0]; simp
    · have hvpos : 0 < bergmanNorm z v :=
        lt_of_le_of_ne (bergmanNorm_nonneg z v) (Ne.symm hv0)
      let r : ℝ := bergmanNorm z v
      let w : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
      have hw_norm : bergmanNorm z w = 1 := by
        rw [bergmanNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
      have hw_le : bergmanNorm z (pdeQuad S z w) ≤ pdeOpNormAt S z :=
        le_csSup (bddAbove_pdeOpNormAt S hz) ⟨w, hw_norm, rfl⟩
      have hquad : bergmanNorm z (pdeQuad S z w) = (r ^ 2)⁻¹ * bergmanNorm z (pdeQuad S z v) := by
        dsimp only [w]
        rw [pdeQuad_smul, bergmanNorm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvpos), inv_pow]
      have hmul : (r ^ 2)⁻¹ * bergmanNorm z (pdeQuad S z v) ≤ α := by
        rw [← hquad]; exact hw_le.trans hle
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hvpos
      calc bergmanNorm z (pdeQuad S z v)
          = r ^ 2 * ((r ^ 2)⁻¹ * bergmanNorm z (pdeQuad S z v)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr2.ne', one_mul]
        _ ≤ r ^ 2 * α := mul_le_mul_of_nonneg_left hmul hr2.le
        _ = α * bergmanNorm z v ^ 2 := by rw [mul_comm]
  · refine Real.sSup_le ?_ hα
    rintro _ ⟨v, hv, rfl⟩
    simpa [hv] using hbound v

/-- Equivalence characterizing a global PDE operator bound `‖P‖ ≤ α` via uniform quadratic
Bergman bounds on `polydisk n` (including `0 ≤ α` for `n = 0`). -/
theorem hasPDEBound_iff {n : ℕ} (S : SchwarzianPDE n) (α : ℝ) :
    (BddAbove {pdeOpNormAt S z | z ∈ polydisk n} ∧ pdeOpNorm S ≤ α) ↔
      (0 ≤ α ∧
        ∀ z ∈ polydisk n, ∀ v : Fin n → ℂ,
          bergmanNorm z (pdeQuad S z v) ≤ α * bergmanNorm z v ^ 2) := by
  refine ⟨fun ⟨hbdd, hle⟩ ↦ ?_, fun ⟨hα, hbound⟩ ↦ ?_⟩
  · have hα : 0 ≤ α := (pdeOpNorm_nonneg S).trans hle
    refine ⟨hα, fun z hz v ↦ ?_⟩
    have hzle : pdeOpNormAt S z ≤ α := (le_csSup hbdd ⟨z, hz, rfl⟩).trans hle
    exact (pdeOpNormAt_le_iff S hz hα).mp hzle v
  · have hpt : ∀ z ∈ polydisk n, pdeOpNormAt S z ≤ α := fun z hz ↦
      (pdeOpNormAt_le_iff S hz hα).mpr (hbound z hz)
    refine ⟨⟨α, by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩, Real.sSup_le ?_ hα⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hpt z hz

/-! ### Polydisk Automorphisms, Metric Invariance, and Composition Norm Bound -/

/-- Coordinatewise Möbius map `Complex.polydiscMoebius a` maps `polydisk n` into itself. -/
lemma mapsTo_polydisk_polydiscMoebius {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ polydisk n) :
    MapsTo (Complex.polydiscMoebius a) (polydisk n) (polydisk n) :=
  Complex.mapsTo_polydiscMoebius_ball ha

private lemma hasDerivAt_moebius1D_deriv (b p : ℂ) (hp : 1 - starRingEnd ℂ b * p ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ (1 - starRingEnd ℂ b * b) / (1 - starRingEnd ℂ b * s) ^ 2)
      (2 * starRingEnd ℂ b * (1 - starRingEnd ℂ b * b) / (1 - starRingEnd ℂ b * p) ^ 3) p := by
  have hden : HasDerivAt (fun s : ℂ ↦ 1 - starRingEnd ℂ b * s) (-starRingEnd ℂ b) p := by
    simpa using ((hasDerivAt_id p).const_mul (starRingEnd ℂ b)).const_sub 1
  have hsq : HasDerivAt (fun s : ℂ ↦ (1 - starRingEnd ℂ b * s) ^ 2)
      (2 * (1 - starRingEnd ℂ b * p) ^ 1 * (-starRingEnd ℂ b)) p :=
    HasDerivAt.pow hden 2
  have hinv := hsq.inv (pow_ne_zero 2 hp)
  have hmul := (hasDerivAt_const p (1 - starRingEnd ℂ b * b)).mul hinv
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ div_eq_mul_inv _ _) |>.congr_deriv
    ?_
  simp only [zero_mul, zero_add, pow_one]
  field_simp [hp]

/-- Explicit diagonal Jacobian matrix of the polydisk automorphism `Complex.polydiscMoebius a`
at `z ∈ polydisk n`. -/
theorem jacMatrix_polydiscMoebius {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) :
    jacMatrix (Complex.polydiscMoebius a) z =
      Matrix.diagonal fun i ↦
        (1 - starRingEnd ℂ (a i) * a i) / (1 - starRingEnd ℂ (a i) * z i) ^ 2 := by
  have hdiff := (Complex.differentiableOn_polydiscMoebius_ball ha).differentiableAt
    ((isOpen_polydisk n).mem_nhds hz)
  ext l j
  have hcoord : DifferentiableAt ℂ (fun w ↦ Complex.polydiscMoebius a w l) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l).differentiableAt.comp z hdiff
  rw [jacMatrix_apply, cPartial_eq_deriv_update hcoord j]
  by_cases hlj : l = j
  · subst hlj
    have hupd : (fun s : ℂ ↦ Complex.polydiscMoebius a (update z l s) l) =
        fun s ↦ (s - a l) / (1 - starRingEnd ℂ (a l) * s) := by
      ext s; simp [Complex.polydiscMoebius_apply]
    have hden : 1 - starRingEnd ℂ (a l) * z l ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
        (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp hz l))
        (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha l))
    rw [hupd, (TauCeti.hasDerivAt_unitDiscMoebiusFormula (a l) (z l) hden).deriv]
    simp [Matrix.diagonal]
  · have hupd : (fun s : ℂ ↦ Complex.polydiscMoebius a (update z j s) l) =
        fun _ ↦ Complex.polydiscMoebius a z l := by
      ext s; simp [Complex.polydiscMoebius_apply, Function.update_of_ne hlj]
    rw [hupd, deriv_const]
    simp [Matrix.diagonal, hlj]

/-- Entrywise evaluation of `jacMatrix (Complex.polydiscMoebius a) z`. -/
lemma jacMatrix_polydiscMoebius_apply {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (l j : Fin n) :
    jacMatrix (Complex.polydiscMoebius a) z l j =
      if l = j then (1 - starRingEnd ℂ (a l) * a l) / (1 - starRingEnd ℂ (a l) * z l) ^ 2
      else 0 := by
  rw [jacMatrix_polydiscMoebius ha hz, Matrix.diagonal_apply]

/-- For `a ∈ polydisk n`, the coordinatewise Möbius map `Complex.polydiscMoebius a` is locally
biholomorphic on `polydisk n`. -/
theorem isLocallyBiholomorphicOn_polydiscMoebius {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ polydisk n) :
    IsLocallyBiholomorphicOn (Complex.polydiscMoebius a) (polydisk n) := by
  rw [isLocallyBiholomorphicOn_iff]
  refine ⟨Complex.differentiableOn_polydiscMoebius_ball ha, fun z hz ↦ ?_⟩
  rw [complexJacobian_def, jacMatrix_polydiscMoebius ha hz, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have ha0 : 1 - starRingEnd ℂ (a i) * a i ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
      (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha i))
      (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha i))
  have hz0 : 1 - starRingEnd ℂ (a i) * z i ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
      (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp hz i))
      (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha i))
  exact div_ne_zero ha0 (pow_ne_zero 2 hz0)

/-- Invariance of the polydisk Bergman norm under the polydisk automorphism
`Complex.polydiscMoebius a` for `a ∈ polydisk n`. -/
theorem bergmanNorm_polydiscMoebius_jacMatrix {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (v : Fin n → ℂ) :
    bergmanNorm (Complex.polydiscMoebius a z)
      (jacMatrix (Complex.polydiscMoebius a) z *ᵥ v) = bergmanNorm z v := by
  rw [bergmanNorm_def, bergmanNorm_def, bergmanNormSq_def, bergmanNormSq_def]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hai : ‖a i‖ < 1 := mem_polydisk_iff.mp ha i
  have hzi : ‖z i‖ < 1 := mem_polydisk_iff.mp hz i
  have hden_ne : 1 - starRingEnd ℂ (a i) * z i ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
      (mem_ball_zero_iff.mpr hzi) (mem_ball_zero_iff.mpr hai)
  have hden_pos : 0 < ‖1 - starRingEnd ℂ (a i) * z i‖ := norm_pos_iff.mpr hden_ne
  have ha_pos : 0 < 1 - ‖a i‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hai
  have hz_pos : 0 < 1 - ‖z i‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzi
  have hconj : 1 - starRingEnd ℂ (a i) * a i = ((1 - ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have hnum_norm : ‖1 - starRingEnd ℂ (a i) * a i‖ = 1 - ‖a i‖ ^ 2 := by
    rw [hconj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
  have hmv : (jacMatrix (Complex.polydiscMoebius a) z *ᵥ v) i =
      ((1 - starRingEnd ℂ (a i) * a i) / (1 - starRingEnd ℂ (a i) * z i) ^ 2) * v i := by
    rw [jacMatrix_polydiscMoebius ha hz, Matrix.mulVec_diagonal]
  have htop : ‖(jacMatrix (Complex.polydiscMoebius a) z *ᵥ v) i‖ ^ 2 =
      ((1 - ‖a i‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (a i) * z i‖ ^ 4) * ‖v i‖ ^ 2 := by
    rw [hmv, norm_mul, norm_div, hnum_norm, norm_pow, mul_pow, div_pow,
      show (‖1 - starRingEnd ℂ (a i) * z i‖ ^ 2) ^ 2 = ‖1 - starRingEnd ℂ (a i) * z i‖ ^ 4
        by ring]
  have hbot1 : 1 - ‖Complex.polydiscMoebius a z i‖ ^ 2 =
      ((1 - ‖z i‖ ^ 2) * (1 - ‖a i‖ ^ 2)) / ‖1 - starRingEnd ℂ (a i) * z i‖ ^ 2 := by
    rw [Complex.polydiscMoebius_apply, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_pos.ne')]
    rw [TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z i) (a i)]
  have hbot : (1 - ‖Complex.polydiscMoebius a z i‖ ^ 2) ^ 2 =
      ((1 - ‖z i‖ ^ 2) ^ 2 * (1 - ‖a i‖ ^ 2) ^ 2) / ‖1 - starRingEnd ℂ (a i) * z i‖ ^ 4 := by
    rw [hbot1, div_pow, mul_pow]
    congr 1; ring
  rw [htop, hbot]
  field_simp [ha_pos.ne', hz_pos.ne', hden_pos.ne']

private lemma cPartial2_polydiscMoebius {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (i j l : Fin n) :
    cPartial2 i j (fun w ↦ Complex.polydiscMoebius a w l) z =
      if l = i ∧ l = j then
        2 * starRingEnd ℂ (a l) * (1 - starRingEnd ℂ (a l) * a l) /
          (1 - starRingEnd ℂ (a l) * z l) ^ 3
      else 0 := by
  have hev : cPartial j (fun w ↦ Complex.polydiscMoebius a w l) =ᶠ[𝓝 z]
      fun w ↦ if l = j then
        (1 - starRingEnd ℂ (a l) * a l) / (1 - starRingEnd ℂ (a l) * w l) ^ 2 else 0 := by
    filter_upwards [(isOpen_polydisk n).mem_nhds hz] with w hw
    rw [← jacMatrix_apply, jacMatrix_polydiscMoebius_apply ha hw l j]
  have hc2 : cPartial2 i j (fun w ↦ Complex.polydiscMoebius a w l) z =
      cPartial i (fun w ↦ if l = j then
        (1 - starRingEnd ℂ (a l) * a l) / (1 - starRingEnd ℂ (a l) * w l) ^ 2 else 0) z := by
    rw [cPartial2_def, cPartial_def, hev.fderiv_eq, ← cPartial_def]
  rw [hc2]
  by_cases hlj : l = j
  · subst hlj
    simp only [↓reduceIte]
    have hden : 1 - starRingEnd ℂ (a l) * z l ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
        (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp hz l))
        (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha l))
    have hdiff_l : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦
        (1 - starRingEnd ℂ (a l) * a l) / (1 - starRingEnd ℂ (a l) * w l) ^ 2) z :=
      (hasDerivAt_moebius1D_deriv (a l) (z l) hden).differentiableAt.comp z
        (f := fun w : Fin n → ℂ ↦ w l) (differentiable_apply l z)
    rw [cPartial_eq_deriv_update hdiff_l i]
    by_cases hli : l = i
    · subst hli
      have hupd : (fun s : ℂ ↦ (1 - starRingEnd ℂ (a l) * a l) /
          (1 - starRingEnd ℂ (a l) * update z l s l) ^ 2) =
          fun s ↦ (1 - starRingEnd ℂ (a l) * a l) / (1 - starRingEnd ℂ (a l) * s) ^ 2 := by
        ext s; simp
      rw [hupd, (hasDerivAt_moebius1D_deriv (a l) (z l) hden).deriv]
      simp
    · have hupd : (fun s : ℂ ↦ (1 - starRingEnd ℂ (a l) * a l) /
          (1 - starRingEnd ℂ (a l) * update z i s l) ^ 2) =
          fun _ ↦ (1 - starRingEnd ℂ (a l) * a l) / (1 - starRingEnd ℂ (a l) * z l) ^ 2 := by
        ext s; simp [Function.update_of_ne hli]
      rw [hupd, deriv_const]
      simp [hli]
  · simp [hlj, cPartial_def]

/-- Unified formula for the Oda Schwarzian coefficients of `Complex.polydiscMoebius a`. -/
theorem schwarzianCoeff_polydiscMoebius {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (k i j : Fin n) :
    let ρ : Fin n → ℂ := fun m ↦ 2 * starRingEnd ℂ (a m) / (1 - starRingEnd ℂ (a m) * z m)
    schwarzianCoeff (Complex.polydiscMoebius a) k i j z =
      (if i = k ∧ j = k then (1 : ℂ) else 0) * ρ k -
        (1 / ((n : ℂ) + 1)) *
          ((if k = i then (1 : ℂ) else 0) * ρ j + (if k = j then (1 : ℂ) else 0) * ρ i) := by
  intro ρ
  have hbih := isLocallyBiholomorphicOn_polydiscMoebius ha
  have hinv_mat : (jacMatrix (Complex.polydiscMoebius a) z)⁻¹ =
      Matrix.diagonal fun l ↦
        (1 - starRingEnd ℂ (a l) * z l) ^ 2 / (1 - starRingEnd ℂ (a l) * a l) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [jacMatrix_polydiscMoebius ha hz, Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      have ha0 : 1 - starRingEnd ℂ (a r) * a r ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha r))
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha r))
      have hz0 : 1 - starRingEnd ℂ (a r) * z r ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp hz r))
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha r))
      simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
      field_simp [ha0, hz0]
    · simp [hrs]
  have hterm1 : ∀ k' i' j',
      ∑ l, cPartial2 i' j' (fun w ↦ Complex.polydiscMoebius a w l) z *
          (jacMatrix (Complex.polydiscMoebius a) z)⁻¹ k' l =
        (if i' = k' ∧ j' = k' then (1 : ℂ) else 0) * ρ k' := by
    intro k' i' j'
    have hsum : ∀ l, cPartial2 i' j' (fun w ↦ Complex.polydiscMoebius a w l) z *
        (jacMatrix (Complex.polydiscMoebius a) z)⁻¹ k' l =
        if l = k' then cPartial2 i' j' (fun w ↦ Complex.polydiscMoebius a w k') z *
          ((1 - starRingEnd ℂ (a k') * z k') ^ 2 / (1 - starRingEnd ℂ (a k') * a k'))
        else 0 := fun l ↦ by
      by_cases hlk : l = k'
      · subst hlk; simp [hinv_mat]
      · simp [hinv_mat, Ne.symm hlk, hlk]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      cPartial2_polydiscMoebius ha hz i' j' k']
    by_cases h : i' = k' ∧ j' = k'
    · have ha0 : 1 - starRingEnd ℂ (a k') * a k' ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha k'))
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha k'))
      have hz0 : 1 - starRingEnd ℂ (a k') * z k' ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp hz k'))
          (mem_ball_zero_iff.mpr (mem_polydisk_iff.mp ha k'))
      simp only [h.1, h.2, and_self, ↓reduceIte, one_mul, ρ]
      field_simp [ha0, hz0]
    · have h' : ¬ (k' = i' ∧ k' = j') := fun hc ↦ h ⟨hc.1.symm, hc.2.symm⟩
      simp [h, h']
  have hlog : ∀ m,
      cPartial m (complexJacobian (Complex.polydiscMoebius a)) z /
        complexJacobian (Complex.polydiscMoebius a) z = ρ m := fun m ↦ by
    rw [cPartial_complexJacobian_div (isOpen_polydisk n) hbih.1 hz (hbih.2 z hz) m]
    have hsum : ∀ k', ∑ l, cPartial2 m k' (fun w ↦ Complex.polydiscMoebius a w l) z *
        (jacMatrix (Complex.polydiscMoebius a) z)⁻¹ k' l =
        if k' = m then ρ m else 0 := fun k' ↦ by
      rw [hterm1 k' m k']
      by_cases hkm : k' = m
      · subst hkm; simp [ρ]
      · simp [hkm, Ne.symm hkm]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [schwarzianCoeff_def, hterm1 k i j, hlog j, hlog i]

/-- Diagonal Schwarzian coefficient `S^k_{kk} ψ_a(z) = ((n - 1) / (n + 1)) (ψ_k'' / ψ_k')(z_k)`. -/
lemma schwarzianCoeff_polydiscMoebius_diag {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (k : Fin n) :
    schwarzianCoeff (Complex.polydiscMoebius a) k k k z =
      (((n : ℂ) - 1) / ((n : ℂ) + 1)) *
        (2 * starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z k)) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [schwarzianCoeff_polydiscMoebius ha hz k k k]
  simp only [and_self, ↓reduceIte, one_mul]
  field_simp [hn1]; ring

/-- Expression of the scalar derivative ratio `ψ_k''(z_k) / ψ_k'(z_k)` for a single coordinate
of `Complex.polydiscMoebius a`. -/
lemma deriv_deriv_div_deriv_moebius1D {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    let ψ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
    deriv (deriv ψ) z / deriv ψ z = 2 * starRingEnd ℂ a / (1 - starRingEnd ℂ a * z) := by
  intro ψ
  have hev : deriv ψ =ᶠ[𝓝 z]
      fun w ↦ (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    have hden : 1 - starRingEnd ℂ a * w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw (mem_ball_zero_iff.mpr ha)
    exact (TauCeti.hasDerivAt_unitDiscMoebiusFormula a w hden).deriv
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
      (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr ha)
  have ha0 : 1 - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
      (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr ha)
  rw [hev.deriv_eq, hev.eq_of_nhds, (hasDerivAt_moebius1D_deriv a z hden).deriv]
  field_simp [ha0, hden]

/-- Diagonal Schwarzian coefficient `S^k_{jj} ψ_a(z) = 0` when `j ≠ k`. -/
lemma schwarzianCoeff_polydiscMoebius_diag_ne {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) {k j : Fin n} (hjk : j ≠ k) :
    schwarzianCoeff (Complex.polydiscMoebius a) k j j z = 0 := by
  rw [schwarzianCoeff_polydiscMoebius ha hz k j j]
  simp [hjk, hjk.symm]

/-- Mixed Schwarzian coefficient `S^k_{kj} ψ_a(z) = -(1 / (n + 1)) (ψ_j'' / ψ_j')(z_j)` when
`j ≠ k`. -/
lemma schwarzianCoeff_polydiscMoebius_left {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) {k j : Fin n} (hjk : j ≠ k) :
    schwarzianCoeff (Complex.polydiscMoebius a) k k j z =
      -(1 / ((n : ℂ) + 1)) *
        (2 * starRingEnd ℂ (a j) / (1 - starRingEnd ℂ (a j) * z j)) := by
  rw [schwarzianCoeff_polydiscMoebius ha hz k k j]
  simp [hjk, hjk.symm]

/-- Mixed Schwarzian coefficient `S^k_{ik} ψ_a(z) = -(1 / (n + 1)) (ψ_i'' / ψ_i')(z_i)` when
`i ≠ k`. -/
lemma schwarzianCoeff_polydiscMoebius_right {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) {k i : Fin n} (hik : i ≠ k) :
    schwarzianCoeff (Complex.polydiscMoebius a) k i k z =
      -(1 / ((n : ℂ) + 1)) *
        (2 * starRingEnd ℂ (a i) / (1 - starRingEnd ℂ (a i) * z i)) := by
  rw [schwarzianCoeff_polydiscMoebius ha hz k i k]
  simp [hik, hik.symm]

/-- Off-diagonal Schwarzian coefficient `S^k_{ij} ψ_a(z) = 0` when `i ≠ k` and `j ≠ k`. -/
lemma schwarzianCoeff_polydiscMoebius_ne {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) {k i j : Fin n}
    (hik : i ≠ k) (hjk : j ≠ k) :
    schwarzianCoeff (Complex.polydiscMoebius a) k i j z = 0 := by
  rw [schwarzianCoeff_polydiscMoebius ha hz k i j]
  simp [hik, hik.symm, hjk.symm]

/-- Explicit coordinate formula for `schwarzianQuad (Complex.polydiscMoebius a) z v`:
`S_{ψ_a}(z)(v)_k = (v_k / (n + 1)) * ((n - 1) * ρ_k v_k - 2 ∑_{j ≠ k} ρ_j v_j)`. -/
theorem schwarzianQuad_polydiscMoebius {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (v : Fin n → ℂ) (k : Fin n) :
    let ρ : Fin n → ℂ := fun m ↦ 2 * starRingEnd ℂ (a m) / (1 - starRingEnd ℂ (a m) * z m)
    schwarzianQuad (Complex.polydiscMoebius a) z v k =
      (v k / ((n : ℂ) + 1)) *
        (((n : ℂ) - 1) * ρ k * v k - 2 * ∑ j ∈ Finset.univ.erase k, ρ j * v j) := by
  intro ρ
  rw [schwarzianQuad_apply_eq_sum]
  simp_rw [schwarzianCoeff_polydiscMoebius ha hz k, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : ∑ i, ∑ j, v i * v j * ((if i = k ∧ j = k then (1 : ℂ) else 0) * ρ k) =
      v k * v k * ρ k := by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [mul_assoc]
  have h2 : ∑ i, ∑ j, v i * v j * (1 / ((n : ℂ) + 1) * ((if k = i then (1 : ℂ) else 0) * ρ j)) =
      (v k / ((n : ℂ) + 1)) * ∑ j, ρ j * v j := by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have h3 : ∑ i, ∑ j, v i * v j * (1 / ((n : ℂ) + 1) * ((if k = j then (1 : ℂ) else 0) * ρ i)) =
      (v k / ((n : ℂ) + 1)) * ∑ i, ρ i * v i := by
    rw [Finset.sum_comm, Finset.sum_eq_single k
      (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hj.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
  rw [h1, h2, h3]
  have herase : ∑ j, ρ j * v j = ρ k * v k + ∑ j ∈ Finset.univ.erase k, ρ j * v j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ ρ j * v j) (Finset.mem_univ k)).symm
  rw [herase]
  field_simp [hn1]; ring

/-- Quadratic Bergman-norm estimate for `schwarzianQuad (Complex.polydiscMoebius a)` at every
`z ∈ polydisk n` and vector `v`. -/
theorem bergmanNorm_schwarzianQuad_polydiscMoebius_le {n : ℕ} {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (v : Fin n → ℂ) :
    bergmanNorm z (schwarzianQuad (Complex.polydiscMoebius a) z v) ≤
      (2 * Real.sqrt 2 * ‖a‖) * bergmanNorm z v ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hq0 : schwarzianQuad (Complex.polydiscMoebius a) z v = 0 := by ext k; exact Fin.elim0 k
    rw [hq0, bergmanNorm_zero_right]; positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnm1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℕ) ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have : (1 : ℝ) ≤ n := by exact_mod_cast this
    linarith
  let ρ : Fin n → ℂ := fun m ↦ 2 * starRingEnd ℂ (a m) / (1 - starRingEnd ℂ (a m) * z m)
  let D : Fin n → ℂ := fun k ↦
    ((n : ℂ) - 1) * ρ k * v k - 2 * ∑ j ∈ Finset.univ.erase k, ρ j * v j
  have hquad_k : ∀ k, schwarzianQuad (Complex.polydiscMoebius a) z v k =
      (v k / ((n : ℂ) + 1)) * D k :=
    fun k ↦ schwarzianQuad_polydiscMoebius ha hz v k
  have hρ_le : ∀ j, ‖ρ j‖ ≤ 4 * ‖a j‖ / (1 - ‖z j‖ ^ 2) := fun j ↦ by
    have haj : ‖a j‖ < 1 := mem_polydisk_iff.mp ha j
    have hzj : ‖z j‖ < 1 := mem_polydisk_iff.mp hz j
    have hzpos : 0 < 1 - ‖z j‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzj
    have hden_ge : (1 - ‖z j‖ ^ 2) / 2 ≤ ‖1 - starRingEnd ℂ (a j) * z j‖ := by
      have h1 : 1 - ‖a j‖ * ‖z j‖ ≤ ‖1 - starRingEnd ℂ (a j) * z j‖ := by
        simpa [norm_mul, norm_conj] using norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (a j) * z j)
      have h2 : 1 - ‖z j‖ ≤ 1 - ‖a j‖ * ‖z j‖ := by nlinarith [norm_nonneg (z j)]
      have h3 : (1 - ‖z j‖ ^ 2) / 2 ≤ 1 - ‖z j‖ := by nlinarith [norm_nonneg (z j)]
      exact (h3.trans h2).trans h1
    have hden_pos : 0 < ‖1 - starRingEnd ℂ (a j) * z j‖ :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [show ‖ρ j‖ = 2 * ‖a j‖ / ‖1 - starRingEnd ℂ (a j) * z j‖ by
      dsimp only [ρ]; rw [norm_div, norm_mul, Complex.norm_ofNat, norm_conj]]
    rw [div_le_div_iff₀ hden_pos hzpos]
    linarith [mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (by positivity : (0 : ℝ) ≤ 2)
      (norm_nonneg (a j)))]
  have hD_le : ∀ k, ‖D k‖ ^ 2 ≤ 8 * ((n : ℝ) + 1) ^ 2 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2 := fun k ↦ by
    let c : Fin n → ℝ := fun j ↦ if j = k then (n : ℝ) - 1 else 2
    have hD_tri : ‖D k‖ ≤ 4 * ∑ j, (c j * ‖a j‖) * (‖v j‖ / (1 - ‖z j‖ ^ 2)) := by
      have hsplit : ∑ j, (c j * ‖a j‖) * (‖v j‖ / (1 - ‖z j‖ ^ 2)) =
          ((n : ℝ) - 1) * ‖a k‖ * (‖v k‖ / (1 - ‖z k‖ ^ 2)) +
            ∑ j ∈ Finset.univ.erase k, 2 * ‖a j‖ * (‖v j‖ / (1 - ‖z j‖ ^ 2)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        congr 1
        · simp [c, mul_assoc]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [c, Finset.ne_of_mem_erase hj, mul_assoc]
      calc ‖D k‖
          ≤ ‖((n : ℂ) - 1) * ρ k * v k‖ + ‖2 * ∑ j ∈ Finset.univ.erase k, ρ j * v j‖ :=
            norm_sub_le _ _
        _ = |(n : ℝ) - 1| * ‖ρ k‖ * ‖v k‖ + 2 * ‖∑ j ∈ Finset.univ.erase k, ρ j * v j‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
            have hnc : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
            rw [hnc, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ((n : ℝ) - 1) * (4 * ‖a k‖ / (1 - ‖z k‖ ^ 2)) * ‖v k‖ +
              2 * ∑ j ∈ Finset.univ.erase k, ‖ρ j‖ * ‖v j‖ := by
            rw [abs_of_nonneg hnm1_nonneg]
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le_two)
            · gcongr; exact hρ_le k
            · simpa only [norm_mul] using norm_sum_le (Finset.univ.erase k) (fun j ↦ ρ j * v j)
        _ ≤ ((n : ℝ) - 1) * (4 * ‖a k‖ / (1 - ‖z k‖ ^ 2)) * ‖v k‖ +
              2 * ∑ j ∈ Finset.univ.erase k, (4 * ‖a j‖ / (1 - ‖z j‖ ^ 2)) * ‖v j‖ := by
            gcongr with j _; exact hρ_le j
        _ = 4 * (((n : ℝ) - 1) * ‖a k‖ * (‖v k‖ / (1 - ‖z k‖ ^ 2)) +
              ∑ j ∈ Finset.univ.erase k, 2 * ‖a j‖ * (‖v j‖ / (1 - ‖z j‖ ^ 2))) := by
            rw [Finset.mul_sum, mul_add]; congr 1
            · ring
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 4 * ∑ j, (c j * ‖a j‖) * (‖v j‖ / (1 - ‖z j‖ ^ 2)) := by rw [hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ c j * ‖a j‖) (fun j ↦ ‖v j‖ / (1 - ‖z j‖ ^ 2))
    have hc_sum : ∑ j : Fin n, c j ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hsplit : ∑ j : Fin n, c j ^ 2 = c k ^ 2 + ∑ j ∈ Finset.univ.erase k, c j ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ 2) (Finset.mem_univ k)).symm
      have her : ∑ j ∈ Finset.univ.erase k, c j ^ 2 = ((n : ℝ) - 1) * 4 := by
        have hcongr : ∑ j ∈ Finset.univ.erase k, c j ^ 2 =
            ∑ _j ∈ Finset.univ.erase k, (4 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.ne_of_mem_erase hj]; norm_num
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0),
          Nat.cast_one]
      rw [hsplit, her, show c k ^ 2 = ((n : ℝ) - 1) ^ 2 by simp [c]]
      nlinarith
    have ha_sum : ∑ j : Fin n, (c j * ‖a j‖) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * ‖a‖ ^ 2 := by
      calc ∑ j : Fin n, (c j * ‖a j‖) ^ 2
          ≤ ∑ j : Fin n, c j ^ 2 * ‖a‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a j) 2) (sq_nonneg _)
        _ = (∑ j : Fin n, c j ^ 2) * ‖a‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ ((n : ℝ) + 1) ^ 2 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hc_sum (sq_nonneg _)
    have hv_sum : ∑ j : Fin n, (‖v j‖ / (1 - ‖z j‖ ^ 2)) ^ 2 = bergmanNorm z v ^ 2 / 2 := by
      rw [bergmanNorm_sq, bergmanNormSq_def]; simp_rw [div_pow]; ring
    calc ‖D k‖ ^ 2
        ≤ (4 * ∑ j, (c j * ‖a j‖) * (‖v j‖ / (1 - ‖z j‖ ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hD_tri 2
      _ = 16 * (∑ j, (c j * ‖a j‖) * (‖v j‖ / (1 - ‖z j‖ ^ 2))) ^ 2 := by ring
      _ ≤ 16 * ((∑ j, (c j * ‖a j‖) ^ 2) * (∑ j, (‖v j‖ / (1 - ‖z j‖ ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ 16 * ((((n : ℝ) + 1) ^ 2 * ‖a‖ ^ 2) * (bergmanNorm z v ^ 2 / 2)) := by
          rw [hv_sum]; gcongr
      _ = 8 * ((n : ℝ) + 1) ^ 2 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2 := by ring
  have hsq_bound : bergmanNorm z (schwarzianQuad (Complex.polydiscMoebius a) z v) ^ 2 ≤
      (2 * Real.sqrt 2 * ‖a‖ * bergmanNorm z v ^ 2) ^ 2 := by
    rw [bergmanNorm_sq, bergmanNormSq_def]
    have hnc : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
    calc 2 * ∑ k, ‖schwarzianQuad (Complex.polydiscMoebius a) z v k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2
        = ∑ k, (2 * ‖v k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2) * (‖D k‖ ^ 2 / ((n : ℝ) + 1) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hquad_k k, norm_mul, norm_div, hnc, mul_pow, div_pow]; ring
      _ ≤ ∑ k, (2 * ‖v k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2) *
            (8 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))
          rw [div_le_iff₀ (sq_pos_of_pos hn1_pos)]
          calc ‖D k‖ ^ 2
              ≤ 8 * ((n : ℝ) + 1) ^ 2 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2 := hD_le k
            _ = 8 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2 * ((n : ℝ) + 1) ^ 2 := by ring
      _ = (2 * ∑ k, ‖v k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2) * (8 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = bergmanNorm z v ^ 2 * (8 * ‖a‖ ^ 2 * bergmanNorm z v ^ 2) := by
          rw [bergmanNorm_sq, bergmanNormSq_def]
      _ = (2 * Real.sqrt 2 * ‖a‖ * bergmanNorm z v ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 * ‖a‖ * bergmanNorm z v ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (norm_nonneg _))
      (sq_nonneg _)
  exact (sq_le_sq₀ (bergmanNorm_nonneg _ _) hnonneg).mp hsq_bound

/-- Boundedness of the pointwise Schwarzian operator norm of `Complex.polydiscMoebius a` on
`polydisk n`. -/
lemma bddAbove_schwarzianOpNorm_polydiscMoebius {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ polydisk n) :
    BddAbove {schwarzianOpNormAt (Complex.polydiscMoebius a) z | z ∈ polydisk n} :=
  ((hasSchwarzianBound_iff (Complex.polydiscMoebius a) (2 * Real.sqrt 2 * ‖a‖)).mpr
    ⟨by positivity, fun z hz v ↦ bergmanNorm_schwarzianQuad_polydiscMoebius_le ha hz v⟩).1

/-- Global Schwarzian operator norm bound `‖S_{ψ_a}‖ ≤ 2 √2 ‖a‖` for any `a ∈ polydisk n`,
valid for every dimension `n : ℕ`. -/
theorem schwarzianOpNorm_polydiscMoebius_le {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ polydisk n) :
    schwarzianOpNorm (Complex.polydiscMoebius a) ≤ 2 * Real.sqrt 2 * ‖a‖ :=
  ((hasSchwarzianBound_iff (Complex.polydiscMoebius a) (2 * Real.sqrt 2 * ‖a‖)).mpr
    ⟨by positivity, fun z hz v ↦ bergmanNorm_schwarzianQuad_polydiscMoebius_le ha hz v⟩).2

/-- Quadratic chain rule for the Schwarzian operator under composition with
`Complex.polydiscMoebius a`. -/
theorem schwarzianQuad_comp_polydiscMoebius {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) {a z : Fin n → ℂ}
    (ha : a ∈ polydisk n) (hz : z ∈ polydisk n) (v : Fin n → ℂ) :
    schwarzianQuad (f ∘ Complex.polydiscMoebius a) z v =
      schwarzianQuad (Complex.polydiscMoebius a) z v +
        (jacMatrix (Complex.polydiscMoebius a) z)⁻¹ *ᵥ
          schwarzianQuad f (Complex.polydiscMoebius a z)
            (jacMatrix (Complex.polydiscMoebius a) z *ᵥ v) := by
  have hψ := isLocallyBiholomorphicOn_polydiscMoebius ha
  have hmap := mapsTo_polydisk_polydiscMoebius ha
  ext k
  rw [Pi.add_apply, schwarzianQuad_apply_eq_sum, schwarzianQuad_apply_eq_sum]
  simp_rw [schwarzianCoeff_comp (isOpen_polydisk n) (isOpen_polydisk n) hf hψ hmap hz k,
    mul_add, Finset.sum_add_distrib]
  congr 1
  let J := jacMatrix (Complex.polydiscMoebius a) z
  let w := J *ᵥ v
  change ∑ i, ∑ j, v i * v j * ∑ l, ∑ m, ∑ r,
      schwarzianCoeff f r l m (Complex.polydiscMoebius a z) * J l i * J m j * J⁻¹ k r =
    (J⁻¹ *ᵥ schwarzianQuad f (Complex.polydiscMoebius a z) w) k
  rw [Matrix.mulVec, dotProduct]
  have hrhs : ∑ r, J⁻¹ k r * schwarzianQuad f (Complex.polydiscMoebius a z) w r =
      ∑ r, ∑ l, ∑ m, ∑ i, ∑ j,
        v i * v j * (schwarzianCoeff f r l m (Complex.polydiscMoebius a z) *
          J l i * J m j * J⁻¹ k r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [schwarzianQuad_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [w, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrhs]
  let F : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ := fun i j l m r ↦
    v i * v j * (schwarzianCoeff f r l m (Complex.polydiscMoebius a z) * J l i * J m j * J⁻¹ k r)
  have hinner : ∀ i j, ∑ l, ∑ m, ∑ r, F i j l m r = ∑ r, ∑ l, ∑ m, F i j l m r :=
    fun i j ↦ (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have houter_r : ∑ i, ∑ j, ∑ r, ∑ l, ∑ m, F i j l m r =
      ∑ r, ∑ i, ∑ j, ∑ l, ∑ m, F i j l m r :=
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hswap_lm : ∀ r, ∑ i, ∑ j, ∑ l, ∑ m, F i j l m r =
      ∑ l, ∑ m, ∑ i, ∑ j, F i j l m r := fun r ↦ by
    have h1 : ∑ i, ∑ j, ∑ l, ∑ m, F i j l m r = ∑ l, ∑ i, ∑ j, ∑ m, F i j l m r :=
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
  calc ∑ i, ∑ j, v i * v j * ∑ l, ∑ m, ∑ r,
          schwarzianCoeff f r l m (Complex.polydiscMoebius a z) * J l i * J m j * J⁻¹ k r
      = ∑ i, ∑ j, ∑ l, ∑ m, ∑ r, F i j l m r := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i, ∑ j, ∑ r, ∑ l, ∑ m, F i j l m r :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hinner i j
    _ = ∑ r, ∑ i, ∑ j, ∑ l, ∑ m, F i j l m r := houter_r
    _ = ∑ r, ∑ l, ∑ m, ∑ i, ∑ j, F i j l m r :=
        Finset.sum_congr rfl fun r _ ↦ hswap_lm r

/-- Triangle inequality for the Schwarzian operator norm under right composition with a polydisk
automorphism `Complex.polydiscMoebius a`. -/
theorem schwarzianOpNorm_comp_polydiscMoebius_le_add {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {α : ℝ} {a : Fin n → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hbd : HasBoundedSchwarzian f α) (ha : a ∈ polydisk n) :
    BddAbove {schwarzianOpNormAt (f ∘ Complex.polydiscMoebius a) z | z ∈ polydisk n} ∧
      schwarzianOpNorm (f ∘ Complex.polydiscMoebius a) ≤
        schwarzianOpNorm f + schwarzianOpNorm (Complex.polydiscMoebius a) := by
  have hψ := isLocallyBiholomorphicOn_polydiscMoebius ha
  have hmap := mapsTo_polydisk_polydiscMoebius ha
  have hf_bound := (hasBoundedSchwarzian_iff f α).mp hbd
  have hψ_bdd := bddAbove_schwarzianOpNorm_polydiscMoebius ha
  have hψ_bound := (hasSchwarzianBound_iff (Complex.polydiscMoebius a)
    (schwarzianOpNorm (Complex.polydiscMoebius a))).mp ⟨hψ_bdd, le_rfl⟩
  have hf_norm_bound := (hasSchwarzianBound_iff f (schwarzianOpNorm f)).mp ⟨hbd.1, le_rfl⟩
  refine (hasSchwarzianBound_iff (f ∘ Complex.polydiscMoebius a)
    (schwarzianOpNorm f + schwarzianOpNorm (Complex.polydiscMoebius a))).mpr ⟨?_, ?_⟩
  · exact add_nonneg (schwarzianOpNorm_nonneg f) (schwarzianOpNorm_nonneg _)
  · intro z hz v
    let ψ := Complex.polydiscMoebius a
    let J := jacMatrix ψ z
    have hquad := schwarzianQuad_comp_polydiscMoebius hf ha hz v
    have htri : bergmanNorm z (schwarzianQuad (f ∘ ψ) z v) ≤
        bergmanNorm z (schwarzianQuad ψ z v) +
          bergmanNorm z (J⁻¹ *ᵥ schwarzianQuad f (ψ z) (J *ᵥ v)) := by
      rw [hquad]; exact bergmanNorm_add_le z _ _
    have hinv_norm : bergmanNorm z (J⁻¹ *ᵥ schwarzianQuad f (ψ z) (J *ᵥ v)) =
        bergmanNorm (ψ z) (schwarzianQuad f (ψ z) (J *ᵥ v)) := by
      have hmul : J *ᵥ (J⁻¹ *ᵥ schwarzianQuad f (ψ z) (J *ᵥ v)) =
          schwarzianQuad f (ψ z) (J *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J (hψ.2 z hz), Matrix.one_mulVec]
      conv_rhs => rw [← hmul]
      exact (bergmanNorm_polydiscMoebius_jacMatrix ha hz _).symm
    have hψ_le := hψ_bound.2 z hz v
    have hf_le := hf_norm_bound.2 (ψ z) (hmap hz) (J *ᵥ v)
    rw [bergmanNorm_polydiscMoebius_jacMatrix ha hz v] at hf_le
    calc bergmanNorm z (schwarzianQuad (f ∘ ψ) z v)
        ≤ bergmanNorm z (schwarzianQuad ψ z v) +
            bergmanNorm (ψ z) (schwarzianQuad f (ψ z) (J *ᵥ v)) := by
          rw [← hinv_norm]; exact htri
      _ ≤ schwarzianOpNorm ψ * bergmanNorm z v ^ 2 +
            schwarzianOpNorm f * bergmanNorm z v ^ 2 := add_le_add hψ_le hf_le
      _ = (schwarzianOpNorm f + schwarzianOpNorm ψ) * bergmanNorm z v ^ 2 := by ring

/-- Automorphism norm-growth bound: if `f` is locally biholomorphic on `polydisk n` with
`HasBoundedSchwarzian f α` and `a ∈ polydisk n`, then `f ∘ Complex.polydiscMoebius a` has bounded
Schwarzian operator norm on `polydisk n` at most `α + 2 √2 ‖a‖`. -/
theorem schwarzianOpNorm_comp_polydiscMoebius_le {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {α : ℝ} {a : Fin n → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hbd : HasBoundedSchwarzian f α) (ha : a ∈ polydisk n) :
    BddAbove {schwarzianOpNormAt (f ∘ Complex.polydiscMoebius a) z | z ∈ polydisk n} ∧
      schwarzianOpNorm (f ∘ Complex.polydiscMoebius a) ≤ α + 2 * Real.sqrt 2 * ‖a‖ := by
  obtain ⟨hbdd, hle⟩ := schwarzianOpNorm_comp_polydiscMoebius_le_add hf hbd ha
  exact ⟨hbdd, hle.trans (add_le_add hbd.2 (schwarzianOpNorm_polydiscMoebius_le ha))⟩

end Papers.arxiv_2208_06934
