module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Optimization Models (Section 4)

Formalization of the four numerical test problems in Section 4 of Donat
and López-Ureña, `arXiv:2207.12136`:
1. 1D Poisson BVP (, Section 4.1): `poisson1DSrc`, `poisson1DMatrix`
   (symmetry & `Matrix.PosDef`), `poisson1DRHS`, and quadratic objective `poisson1DObj`.
2. 2D Poisson BVP (, Section 4.1): `poisson2DSrc` (`ContDiff ℝ ⊤`),
   5-point Laplacian `poisson2DMatrix` (symmetry & `Matrix.PosDef`), `poisson2DRHS`, and
   quadratic objective `poisson2DObj`.
3. Minimal surface MINS (, Section 4.2): `minsTerm`, `minsBC`,
   `minsInitGuess`, `minsObj`, convexity (`ConvexOn ℝ Set.univ`), and smoothness (`ContDiff ℝ ⊤`).
4. MOREBV (, Section 4.2): `morebvResidual`, `morebvObj`, nonnegativity,
   `ContDiff ℝ ⊤`, and disproof of convexity (`¬ ConvexOn ℝ Set.univ (morebvObj J)`) for `J ≥ 2`.

## Main declarations

* `Papers.arxiv_2207_12136.poisson1DSrc`, `Papers.arxiv_2207_12136.poisson1DMatrix`,
  `Papers.arxiv_2207_12136.poisson1DMatrix_isSymm`,
  `Papers.arxiv_2207_12136.poisson1DMatrix_posDef`, `Papers.arxiv_2207_12136.poisson1DObj`.
* `Papers.arxiv_2207_12136.poisson2DSrc`, `Papers.arxiv_2207_12136.poisson2DSrc_contDiff`,
  `Papers.arxiv_2207_12136.poisson2DMatrix`, `Papers.arxiv_2207_12136.poisson2DMatrix_isSymm`,
  `Papers.arxiv_2207_12136.poisson2DMatrix_posDef`, `Papers.arxiv_2207_12136.poisson2DObj`.
* `Papers.arxiv_2207_12136.minsObj`, `Papers.arxiv_2207_12136.minsInitGuess`,
  `Papers.arxiv_2207_12136.minsObj_convexOn`, `Papers.arxiv_2207_12136.minsObj_contDiff`.
* `Papers.arxiv_2207_12136.morebvObj`, `Papers.arxiv_2207_12136.morebvObj_nonneg`,
  `Papers.arxiv_2207_12136.morebvObj_contDiff`,
  `Papers.arxiv_2207_12136.morebvObj_not_convexOn`.

## Source correspondence

`MRoptimization_final.tex`:
*  (lines 1203–1235): `poisson1DSrc`, `poisson1DMatrix`, `poisson1DRHS`,
  `poisson1DObj`, `poisson1DMatrix_isSymm`, `poisson1DMatrix_posDef`.
*  (lines 1378–1418): `poisson2DSrc`, `poisson2DSrc_contDiff`,
  `poisson2DMatrix`, `poisson2DRHS`, `poisson2DObj`, `poisson2DMatrix_isSymm`,
  `poisson2DMatrix_posDef`.
*  (lines 1486–1509): `minsTerm`, `minsBC`, `minsInitGuess`,
  `minsInitGuess_boundary`, `minsObj`, `minsObj_convexOn`, `minsObj_contDiff`.
*  (lines 1550–1567): `morebvResidual`, `morebvObj`, `morebvObj_nonneg`,
  `morebvObj_contDiff`, `morebvObj_not_convexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12136

open scoped BigOperators Matrix

section Helpers

/-- Evaluate a `Finset.univ` sum of `if P i then f i else 0` when `P` picks out `i₀`. -/
private lemma sum_ite_eq_of_iff {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (P : ι → Prop) [DecidablePred P] (f : ι → α) (i₀ : ι) (hi₀ : ∀ i, P i ↔ i = i₀) :
    (∑ i : ι, if P i then f i else 0) = f i₀ := by
  classical
  have h : (∑ i : ι, if P i then f i else 0) = ∑ i : ι, if i = i₀ then f i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [hi₀ i]
  simp [h]

/-- Discrete summation by parts for a sequence vanishing at `0` and `J`. -/
private lemma sum_diff_sq_eq_sum_interior (J : ℕ) (v : ℕ → ℝ) (hv0 : v 0 = 0)
    (hvJ : v J = 0) :
    ∑ k : Fin J, (v (k.1 + 1) - v k.1) ^ 2 =
      ∑ i : Fin (J - 1), v (i.1 + 1) * (2 * v (i.1 + 1) - v i.1 - v (i.1 + 2)) := by
  cases J with
  | zero => simp
  | succ m =>
    have hsplit : (∑ k : Fin (m + 1), (v (k.1 + 1) - v k.1) ^ 2) =
        (∑ k : Fin (m + 1), v (k.1 + 1) * (v (k.1 + 1) - v k.1)) -
          ∑ k : Fin (m + 1), v k.1 * (v (k.1 + 1) - v k.1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : (∑ k : Fin (m + 1), v (k.1 + 1) * (v (k.1 + 1) - v k.1)) =
        ∑ i : Fin m, v (i.1 + 1) * (v (i.1 + 1) - v i.1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ v (k + 1) * (v (k + 1) - v k)) (m + 1),
        Finset.sum_range_succ, hvJ, zero_mul, add_zero,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ v (k + 1) * (v (k + 1) - v k)) m]
    have h2 : (∑ k : Fin (m + 1), v k.1 * (v (k.1 + 1) - v k.1)) =
        ∑ i : Fin m, v (i.1 + 1) * (v (i.1 + 2) - v (i.1 + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ v k * (v (k + 1) - v k)) (m + 1),
        Finset.sum_range_succ', hv0, zero_mul, add_zero,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ v (k + 1) * (v (k + 2) - v (k + 1))) m]
    rw [hsplit, h1, h2, ← Finset.sum_sub_distrib]
    change (∑ i : Fin m, (v (i.1 + 1) * (v (i.1 + 1) - v i.1) -
        v (i.1 + 1) * (v (i.1 + 2) - v (i.1 + 1)))) =
      ∑ i : Fin m, v (i.1 + 1) * (2 * v (i.1 + 1) - v i.1 - v (i.1 + 2))
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Convexity of `(1 / 2) zᵀ A z - bᵀ z` when `A` is symmetric and positive semidefinite. -/
private lemma quadForm_convexOn {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hSymm : A.IsSymm) (hNonneg : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)) (b : n → ℝ) :
    ConvexOn ℝ Set.univ (fun z : n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  have hxy : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hSymm.eq, dotProduct_comm]
  have hexp_diff : (x - y) ⬝ᵥ (A *ᵥ (x - y)) =
      x ⬝ᵥ (A *ᵥ x) - 2 * (x ⬝ᵥ (A *ᵥ y)) + y ⬝ᵥ (A *ᵥ y) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hxy]; ring
  have hexp_comb : (t • x + s • y) ⬝ᵥ (A *ᵥ (t • x + s • y)) =
      t ^ 2 * (x ⬝ᵥ (A *ᵥ x)) + 2 * (t * s) * (x ⬝ᵥ (A *ᵥ y)) + s ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hxy]; ring
  have hs_eq : s = 1 - t := by linarith
  have hts_sq : t * (x ⬝ᵥ (A *ᵥ x)) + s * (y ⬝ᵥ (A *ᵥ y)) -
      (t • x + s • y) ⬝ᵥ (A *ᵥ (t • x + s • y)) = t * s * ((x - y) ⬝ᵥ (A *ᵥ (x - y))) := by
    rw [hexp_comb, hexp_diff, hs_eq]; ring
  have hnonneg : 0 ≤ t * s * ((x - y) ⬝ᵥ (A *ᵥ (x - y))) :=
    mul_nonneg (mul_nonneg ht hs) (hNonneg (x - y))
  have hlin : b ⬝ᵥ (t • x + s • y) = t * (b ⬝ᵥ x) + s * (b ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  dsimp only; rw [smul_eq_mul, smul_eq_mul, hlin]; linarith

/-- Smoothness (`ContDiff ℝ ⊤`) of the quadratic form `(1 / 2) zᵀ A z - bᵀ z`. -/
private lemma quadForm_contDiff {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ) :
    ContDiff ℝ ⊤ (fun z : n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z) := by
  have h1 : ContDiff ℝ ⊤ (fun z : n → ℝ ↦ z ⬝ᵥ (A *ᵥ z)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : n ↦ ℝ) i).mul
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : n ↦ ℝ) j))
  have h2 : ContDiff ℝ ⊤ (fun z : n → ℝ ↦ b ⬝ᵥ z) := by
    simp only [dotProduct]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : n ↦ ℝ) i)
  exact (contDiff_const.mul h1).sub h2

end Helpers

section Poisson1D

/-- Right-hand side forcing function `f(t) := 10^6 t (1 - t)(t - 1/2)(t - 1/4)(3/4 - t)` of the
1D Poisson boundary value problem. -/
noncomputable def poisson1DSrc (t : ℝ) : ℝ :=
  10 ^ 6 * t * (1 - t) * (t - 1 / 2) * (t - 1 / 4) * (3 / 4 - t)

/-- Definitional unfolding of `poisson1DSrc`. -/
theorem poisson1DSrc_def : poisson1DSrc =
    fun t : ℝ ↦ 10 ^ 6 * t * (1 - t) * (t - 1 / 2) * (t - 1 / 4) * (3 / 4 - t) := by rfl

/-- Pointwise evaluation of `poisson1DSrc`. -/
@[simp] theorem poisson1DSrc_apply (t : ℝ) :
    poisson1DSrc t =
      10 ^ 6 * t * (1 - t) * (t - 1 / 2) * (t - 1 / 4) * (3 / 4 - t) := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `poisson1DSrc`. -/
theorem poisson1DSrc_contDiff : ContDiff ℝ ⊤ poisson1DSrc := by
  rw [poisson1DSrc_def]
  exact (((((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))

/-- Coefficient matrix `A ∈ ℝ^{(J-1) × (J-1)}` for the centered second-order discretization of
, with diagonal `2 J^2 + 2` and sub/superdiagonal `-J^2`. -/
noncomputable def poisson1DMatrix (J : ℕ) : Matrix (Fin (J - 1)) (Fin (J - 1)) ℝ :=
  fun i j ↦ if i = j then 2 * (J : ℝ) ^ 2 + 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -((J : ℝ) ^ 2) else 0

/-- Definitional unfolding of `poisson1DMatrix`. -/
theorem poisson1DMatrix_def (J : ℕ) : poisson1DMatrix J = fun i j ↦
    if i = j then 2 * (J : ℝ) ^ 2 + 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -((J : ℝ) ^ 2) else 0 := by rfl

/-- Entrywise evaluation of `poisson1DMatrix`. -/
@[simp] theorem poisson1DMatrix_apply (J : ℕ) (i j : Fin (J - 1)) : poisson1DMatrix J i j =
    if i = j then 2 * (J : ℝ) ^ 2 + 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -((J : ℝ) ^ 2) else 0 := by rfl

/-- Symmetry of `poisson1DMatrix J`. -/
theorem poisson1DMatrix_isSymm (J : ℕ) : (poisson1DMatrix J).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, poisson1DMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hij' : i ≠ j := fun h ↦ hij h.symm
    simp only [hij, hij', ↓reduceIte, or_comm]

/-- Zero-Dirichlet boundary extension of `z : Fin (J - 1) → ℝ` to all `k : ℕ`. -/
noncomputable def poisson1DExt (J : ℕ) (z : Fin (J - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k < J then z ⟨k - 1, by omega⟩ else 0

/-- Definitional unfolding of `poisson1DExt`. -/
theorem poisson1DExt_def (J : ℕ) (z : Fin (J - 1) → ℝ) : poisson1DExt J z =
    fun k ↦ if h : 1 ≤ k ∧ k < J then z ⟨k - 1, by omega⟩ else 0 := by rfl

/-- Pointwise evaluation of `poisson1DExt`. -/
@[simp] theorem poisson1DExt_apply (J : ℕ) (z : Fin (J - 1) → ℝ) (k : ℕ) :
    poisson1DExt J z k = if h : 1 ≤ k ∧ k < J then z ⟨k - 1, by omega⟩ else 0 := by rfl

/-- Left boundary condition `z₀ = 0` for `poisson1DExt`. -/
theorem poisson1DExt_zero (J : ℕ) (z : Fin (J - 1) → ℝ) : poisson1DExt J z 0 = 0 := by simp

/-- Right boundary condition `z_J = 0` for `poisson1DExt`. -/
theorem poisson1DExt_self (J : ℕ) (z : Fin (J - 1) → ℝ) : poisson1DExt J z J = 0 := by simp

/-- Interior evaluation `poisson1DExt J z (i + 1) = z i`. -/
theorem poisson1DExt_succ (J : ℕ) (z : Fin (J - 1) → ℝ) (i : Fin (J - 1)) :
    poisson1DExt J z (i.1 + 1) = z i := by
  simp [show 1 ≤ i.1 + 1 ∧ i.1 + 1 < J by omega]

/-- Exact finite-difference expression for `(poisson1DMatrix J *ᵥ z) i`. -/
theorem poisson1DMatrix_mulVec_apply (J : ℕ) (z : Fin (J - 1) → ℝ) (i : Fin (J - 1)) :
    (poisson1DMatrix J *ᵥ z) i =
      (-poisson1DExt J z i.1 + 2 * z i - poisson1DExt J z (i.1 + 2)) * (J : ℝ) ^ 2 +
        2 * z i := by
  have hterm : ∀ j : Fin (J - 1), poisson1DMatrix J i j * z j =
      (if j = i then (2 * (J : ℝ) ^ 2 + 2) * z j else 0) +
      (if j.1 + 1 = i.1 then -((J : ℝ) ^ 2) * z j else 0) +
      (if i.1 + 1 = j.1 then -((J : ℝ) ^ 2) * z j else 0) := by
    intro j; simp only [poisson1DMatrix_apply, Fin.ext_iff]; split_ifs <;> first | omega | ring
  simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (J - 1), if j = i then (2 * (J : ℝ) ^ 2 + 2) * z j else 0) =
      (2 * (J : ℝ) ^ 2 + 2) * z i := by simp
  have hs2 : (∑ j : Fin (J - 1), if j.1 + 1 = i.1 then -((J : ℝ) ^ 2) * z j else 0) =
      -((J : ℝ) ^ 2) * poisson1DExt J z i.1 := by
    by_cases hi : 1 ≤ i.1
    · rw [sum_ite_eq_of_iff _ _ ⟨i.1 - 1, by omega⟩ fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩]
      simp [show 1 ≤ i.1 ∧ i.1 < J by omega]
    · simp [show ∀ j : Fin (J - 1), ¬(j.1 + 1 = i.1) by intro j; omega, hi]
  have hs3 : (∑ j : Fin (J - 1), if i.1 + 1 = j.1 then -((J : ℝ) ^ 2) * z j else 0) =
      -((J : ℝ) ^ 2) * poisson1DExt J z (i.1 + 2) := by
    by_cases hi : i.1 + 2 < J
    · rw [sum_ite_eq_of_iff _ _ ⟨i.1 + 1, by omega⟩ fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; rfl⟩]
      simp [show 1 ≤ i.1 + 2 ∧ i.1 + 2 < J by omega]
    · simp [show ∀ j : Fin (J - 1), ¬(i.1 + 1 = j.1) by intro j; omega, hi]
  rw [hs1, hs2, hs3]; ring

/-- Quadratic-form expansion of `poisson1DMatrix J`. -/
theorem poisson1D_dotProduct_mulVec (J : ℕ) (z : Fin (J - 1) → ℝ) :
    z ⬝ᵥ (poisson1DMatrix J *ᵥ z) =
      (J : ℝ) ^ 2 * ∑ k : Fin J, (poisson1DExt J z (k.1 + 1) - poisson1DExt J z k.1) ^ 2 +
        2 * ∑ i : Fin (J - 1), (z i) ^ 2 := by
  rw [sum_diff_sq_eq_sum_interior J (poisson1DExt J z) (poisson1DExt_zero J z)
    (poisson1DExt_self J z)]
  simp only [dotProduct, poisson1DMatrix_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [poisson1DExt_succ]; ring

/-- Positive definiteness (`Matrix.PosDef`) of `poisson1DMatrix J` for all `J : ℕ`. -/
theorem poisson1DMatrix_posDef (J : ℕ) : (poisson1DMatrix J).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (poisson1DMatrix_isSymm J)) fun z hz ↦ ?_
  rw [star_trivial, poisson1D_dotProduct_mulVec]
  have hdiff : 0 ≤ (J : ℝ) ^ 2 *
      ∑ k : Fin J, (poisson1DExt J z (k.1 + 1) - poisson1DExt J z k.1) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (J - 1), z i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have hsq : 0 < ∑ i : Fin (J - 1), (z i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (z i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  linarith

/-- Right-hand side vector `b ∈ ℝ^{J-1}` for  (`b_i = f((i + 1) / J)`). -/
noncomputable def poisson1DRHS (J : ℕ) : Fin (J - 1) → ℝ :=
  fun i ↦ poisson1DSrc (((i.1 + 1 : ℕ) : ℝ) / J)

/-- Definitional unfolding of `poisson1DRHS`. -/
theorem poisson1DRHS_def (J : ℕ) :
    poisson1DRHS J = fun i ↦ poisson1DSrc (((i.1 + 1 : ℕ) : ℝ) / J) := by rfl

/-- Pointwise evaluation of `poisson1DRHS`. -/
@[simp] theorem poisson1DRHS_apply (J : ℕ) (i : Fin (J - 1)) :
    poisson1DRHS J i = poisson1DSrc (((i.1 + 1 : ℕ) : ℝ) / J) := by rfl

/-- Quadratic objective `(1/2) zᵀ A z - bᵀ z` associated to
(via `\cref{prop:F-quad}`). -/
noncomputable def poisson1DObj (J : ℕ) (z : Fin (J - 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (poisson1DMatrix J *ᵥ z)) - poisson1DRHS J ⬝ᵥ z

/-- Definitional unfolding of `poisson1DObj`. -/
theorem poisson1DObj_def (J : ℕ) : poisson1DObj J =
    fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (poisson1DMatrix J *ᵥ z)) - poisson1DRHS J ⬝ᵥ z := by rfl

/-- Pointwise evaluation of `poisson1DObj`. -/
@[simp] theorem poisson1DObj_apply (J : ℕ) (z : Fin (J - 1) → ℝ) : poisson1DObj J z =
    (1 / 2 : ℝ) * (z ⬝ᵥ (poisson1DMatrix J *ᵥ z)) - poisson1DRHS J ⬝ᵥ z := by rfl

/-- Discrete energy expansion of `poisson1DObj`. -/
theorem poisson1DObj_eq_energy (J : ℕ) (z : Fin (J - 1) → ℝ) :
    poisson1DObj J z = (1 / 2 : ℝ) *
        ((J : ℝ) ^ 2 * ∑ k : Fin J, (poisson1DExt J z (k.1 + 1) - poisson1DExt J z k.1) ^ 2 +
          2 * ∑ i : Fin (J - 1), (z i) ^ 2) - poisson1DRHS J ⬝ᵥ z := by
  rw [poisson1DObj_apply, poisson1D_dotProduct_mulVec]

/-- Global convexity of `poisson1DObj J`. -/
theorem poisson1DObj_convexOn (J : ℕ) : ConvexOn ℝ Set.univ (poisson1DObj J) := by
  rw [poisson1DObj_def]
  refine quadForm_convexOn (poisson1DMatrix J) (poisson1DMatrix_isSymm J) (fun v ↦ ?_)
    (poisson1DRHS J)
  rw [poisson1D_dotProduct_mulVec]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Smoothness (`ContDiff ℝ ⊤`) of `poisson1DObj J`. -/
theorem poisson1DObj_contDiff (J : ℕ) : ContDiff ℝ ⊤ (poisson1DObj J) := by
  rw [poisson1DObj_def]; exact quadForm_contDiff (poisson1DMatrix J) (poisson1DRHS J)

end Poisson1D

section Poisson2D

/-- Smooth non-polynomial right-hand side `f(x, y) = sin(4 π x(1 - x) y(1 - y))` of the 2D
Poisson boundary value problem. -/
noncomputable def poisson2DSrc (p : ℝ × ℝ) : ℝ :=
  Real.sin (4 * Real.pi * p.1 * (1 - p.1) * p.2 * (1 - p.2))

/-- Definitional unfolding of `poisson2DSrc`. -/
theorem poisson2DSrc_def : poisson2DSrc =
    fun p : ℝ × ℝ ↦ Real.sin (4 * Real.pi * p.1 * (1 - p.1) * p.2 * (1 - p.2)) := by rfl

/-- Pointwise evaluation of `poisson2DSrc`. -/
@[simp] theorem poisson2DSrc_apply (p : ℝ × ℝ) :
    poisson2DSrc p = Real.sin (4 * Real.pi * p.1 * (1 - p.1) * p.2 * (1 - p.2)) := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `poisson2DSrc`. -/
theorem poisson2DSrc_contDiff : ContDiff ℝ ⊤ poisson2DSrc := by
  rw [poisson2DSrc_def]
  exact ((((contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)).mul
    contDiff_snd).mul (contDiff_const.sub contDiff_snd)).sin

/-- Classical 5-point Laplacian matrix `A ∈ ℝ^{(J-1)^2 × (J-1)^2}`, with
diagonal `4` and `-1` on horizontal/vertical interior grid neighbors. -/
noncomputable def poisson2DMatrix (J : ℕ) :
    Matrix (Fin (J - 1) × Fin (J - 1)) (Fin (J - 1) × Fin (J - 1)) ℝ :=
  fun p q ↦ if p = q then 4
    else if ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2 = q.2) ∨
        (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) then -1 else 0

/-- Definitional unfolding of `poisson2DMatrix`. -/
theorem poisson2DMatrix_def (J : ℕ) : poisson2DMatrix J = fun p q ↦ if p = q then 4
    else if ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2 = q.2) ∨
        (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) then -1 else 0 := by rfl

/-- Entrywise evaluation of `poisson2DMatrix`. -/
@[simp] theorem poisson2DMatrix_apply (J : ℕ) (p q : Fin (J - 1) × Fin (J - 1)) :
    poisson2DMatrix J p q = if p = q then 4
      else if ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2 = q.2) ∨
          (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) then -1 else 0 := by rfl

/-- Symmetry of `poisson2DMatrix J`. -/
theorem poisson2DMatrix_isSymm (J : ℕ) : (poisson2DMatrix J).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, poisson2DMatrix_apply]
  by_cases hpq : q = p
  · subst hpq; simp
  · have hpq' : p ≠ q := fun h ↦ hpq h.symm
    simp only [hpq, hpq', ↓reduceIte, eq_comm, or_comm]

/-- Zero-Dirichlet boundary extension of `z : Fin (J - 1) × Fin (J - 1) → ℝ` to `ℕ × ℕ`. -/
noncomputable def poisson2DExt (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) (i j : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i < J ∧ 1 ≤ j ∧ j < J then
    z (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0

/-- Definitional unfolding of `poisson2DExt`. -/
theorem poisson2DExt_def (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) :
    poisson2DExt J z = fun i j ↦ if h : 1 ≤ i ∧ i < J ∧ 1 ≤ j ∧ j < J then
      z (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 := by rfl

/-- Pointwise evaluation of `poisson2DExt`. -/
@[simp] theorem poisson2DExt_apply (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) (i j : ℕ) :
    poisson2DExt J z i j = if h : 1 ≤ i ∧ i < J ∧ 1 ≤ j ∧ j < J then
      z (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 := by rfl

/-- Boundary vanishing of `poisson2DExt` at `i = 0`. -/
theorem poisson2DExt_zero_left (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) (j : ℕ) :
    poisson2DExt J z 0 j = 0 := by simp

/-- Boundary vanishing of `poisson2DExt` at `i = J`. -/
theorem poisson2DExt_self_left (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) (j : ℕ) :
    poisson2DExt J z J j = 0 := by simp

/-- Boundary vanishing of `poisson2DExt` at `j = 0`. -/
theorem poisson2DExt_zero_right (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) (i : ℕ) :
    poisson2DExt J z i 0 = 0 := by simp

/-- Boundary vanishing of `poisson2DExt` at `j = J`. -/
theorem poisson2DExt_self_right (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) (i : ℕ) :
    poisson2DExt J z i J = 0 := by simp

/-- Interior evaluation `poisson2DExt J z (i + 1) (j + 1) = z (i, j)`. -/
theorem poisson2DExt_succ (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ)
    (i j : Fin (J - 1)) : poisson2DExt J z (i.1 + 1) (j.1 + 1) = z (i, j) := by
  simp [show 1 ≤ i.1 + 1 ∧ i.1 + 1 < J ∧ 1 ≤ j.1 + 1 ∧ j.1 + 1 < J by omega]

/-- Exact 5-point stencil formula for `(poisson2DMatrix J *ᵥ z) p`. -/
theorem poisson2DMatrix_mulVec_apply (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ)
    (p : Fin (J - 1) × Fin (J - 1)) :
    (poisson2DMatrix J *ᵥ z) p =
      4 * z p - poisson2DExt J z p.1.1 (p.2.1 + 1) - poisson2DExt J z (p.1.1 + 2) (p.2.1 + 1) -
        poisson2DExt J z (p.1.1 + 1) p.2.1 - poisson2DExt J z (p.1.1 + 1) (p.2.1 + 2) := by
  have hterm : ∀ q : Fin (J - 1) × Fin (J - 1), poisson2DMatrix J p q * z q =
      (if q = p then 4 * z q else 0) +
      (if q.1.1 + 1 = p.1.1 ∧ q.2.1 + 1 = p.2.1 + 1 then -z q else 0) +
      (if q.1.1 + 1 = p.1.1 + 2 ∧ q.2.1 + 1 = p.2.1 + 1 then -z q else 0) +
      (if q.1.1 + 1 = p.1.1 + 1 ∧ q.2.1 + 1 = p.2.1 then -z q else 0) +
      (if q.1.1 + 1 = p.1.1 + 1 ∧ q.2.1 + 1 = p.2.1 + 2 then -z q else 0) := by
    intro q; simp only [poisson2DMatrix_apply, Prod.ext_iff, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  have hpick (a b : ℕ) : (∑ q : Fin (J - 1) × Fin (J - 1),
      if q.1.1 + 1 = a ∧ q.2.1 + 1 = b then -z q else 0) = -poisson2DExt J z a b := by
    by_cases h : 1 ≤ a ∧ a < J ∧ 1 ≤ b ∧ b < J
    · rw [sum_ite_eq_of_iff _ _ (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩) fun q ↦
        ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)),
          fun hq ↦ by subst hq; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩]
      simp [h]
    · have h0 : ∀ q : Fin (J - 1) × Fin (J - 1), ¬(q.1.1 + 1 = a ∧ q.2.1 + 1 = b) := by
        intro q ⟨_, _⟩; have := q.1.isLt; have := q.2.isLt; omega
      simp [h0, h]
  simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib]
  rw [show (∑ q : Fin (J - 1) × Fin (J - 1), if q = p then 4 * z q else 0) = 4 * z p by simp,
    hpick p.1.1 (p.2.1 + 1), hpick (p.1.1 + 2) (p.2.1 + 1),
    hpick (p.1.1 + 1) p.2.1, hpick (p.1.1 + 1) (p.2.1 + 2)]
  ring

/-- Quadratic-form expansion of `poisson2DMatrix J` as squared `x`- and `y`-edge differences. -/
theorem poisson2D_dotProduct_mulVec (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) :
    z ⬝ᵥ (poisson2DMatrix J *ᵥ z) =
      (∑ j : Fin (J - 1), ∑ i : Fin J,
          (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z i.1 (j.1 + 1)) ^ 2) +
        (∑ i : Fin (J - 1), ∑ j : Fin J,
          (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z (i.1 + 1) j.1) ^ 2) := by
  have hx : ∀ j : Fin (J - 1), (∑ i : Fin J,
      (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z i.1 (j.1 + 1)) ^ 2) =
      ∑ i : Fin (J - 1), z (i, j) * (2 * z (i, j) - poisson2DExt J z i.1 (j.1 + 1) -
        poisson2DExt J z (i.1 + 2) (j.1 + 1)) := fun j ↦ by
    rw [sum_diff_sq_eq_sum_interior J (fun i ↦ poisson2DExt J z i (j.1 + 1))
      (poisson2DExt_zero_left J z (j.1 + 1)) (poisson2DExt_self_left J z (j.1 + 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [poisson2DExt_succ]
  have hy : ∀ i : Fin (J - 1), (∑ j : Fin J,
      (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z (i.1 + 1) j.1) ^ 2) =
      ∑ j : Fin (J - 1), z (i, j) * (2 * z (i, j) - poisson2DExt J z (i.1 + 1) j.1 -
        poisson2DExt J z (i.1 + 1) (j.1 + 2)) := fun i ↦ by
    rw [sum_diff_sq_eq_sum_interior J (fun j ↦ poisson2DExt J z (i.1 + 1) j)
      (poisson2DExt_zero_right J z (i.1 + 1)) (poisson2DExt_self_right J z (i.1 + 1))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [poisson2DExt_succ]
  simp_rw [hx, hy]
  rw [Finset.sum_comm (f := fun j i ↦ z (i, j) * (2 * z (i, j) -
      poisson2DExt J z i.1 (j.1 + 1) - poisson2DExt J z (i.1 + 2) (j.1 + 1))),
    ← Finset.sum_add_distrib]
  simp only [dotProduct, Fintype.sum_prod_type, poisson2DMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive definiteness (`Matrix.PosDef`) of `poisson2DMatrix J` for all `J ≥ 2`. -/
theorem poisson2DMatrix_posDef (J : ℕ) (hJ : 2 ≤ J) : (poisson2DMatrix J).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (poisson2DMatrix_isSymm J)) fun z hz ↦ ?_
  rw [star_trivial, poisson2D_dotProduct_mulVec]
  have hx_nn : 0 ≤ ∑ j : Fin (J - 1), ∑ i : Fin J,
      (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z i.1 (j.1 + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy_nn : 0 ≤ ∑ i : Fin (J - 1), ∑ j : Fin J,
      (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z (i.1 + 1) j.1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_contra hle; push Not at hle
  have hsum0 : (∑ j : Fin (J - 1), ∑ i : Fin J,
      (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z i.1 (j.1 + 1)) ^ 2) = 0 := by
    linarith
  have hedges : ∀ (j : Fin (J - 1)) (i : Fin J),
      poisson2DExt J z (i.1 + 1) (j.1 + 1) = poisson2DExt J z i.1 (j.1 + 1) := fun j i ↦ by
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hj0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  have hvanish : ∀ (j : Fin (J - 1)) (k : ℕ), k ≤ J → poisson2DExt J z k (j.1 + 1) = 0 := by
    intro j k hk; induction k with
    | zero => exact poisson2DExt_zero_left J z (j.1 + 1)
    | succ k ih => rw [hedges j ⟨k, by omega⟩]; exact ih (by omega)
  apply hz; ext ⟨i, j⟩
  have h0 := hvanish j (i.1 + 1) (by omega); rwa [poisson2DExt_succ] at h0

/-- Right-hand side vector `b` for  (`b_{i,j} = f((i+1)/J, (j+1)/J) / J^2`). -/
noncomputable def poisson2DRHS (J : ℕ) : Fin (J - 1) × Fin (J - 1) → ℝ :=
  fun p ↦ (1 / (J : ℝ) ^ 2) * poisson2DSrc (((p.1.1 + 1 : ℕ) : ℝ) / J, ((p.2.1 + 1 : ℕ) : ℝ) / J)

/-- Definitional unfolding of `poisson2DRHS`. -/
theorem poisson2DRHS_def (J : ℕ) : poisson2DRHS J = fun p ↦ (1 / (J : ℝ) ^ 2) *
    poisson2DSrc (((p.1.1 + 1 : ℕ) : ℝ) / J, ((p.2.1 + 1 : ℕ) : ℝ) / J) := by rfl

/-- Pointwise evaluation of `poisson2DRHS`. -/
@[simp] theorem poisson2DRHS_apply (J : ℕ) (p : Fin (J - 1) × Fin (J - 1)) : poisson2DRHS J p =
    (1 / (J : ℝ) ^ 2) *
      poisson2DSrc (((p.1.1 + 1 : ℕ) : ℝ) / J, ((p.2.1 + 1 : ℕ) : ℝ) / J) := by rfl

/-- Quadratic objective `(1/2) zᵀ A z - bᵀ z` associated to . -/
noncomputable def poisson2DObj (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (poisson2DMatrix J *ᵥ z)) - poisson2DRHS J ⬝ᵥ z

/-- Definitional unfolding of `poisson2DObj`. -/
theorem poisson2DObj_def (J : ℕ) : poisson2DObj J =
    fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (poisson2DMatrix J *ᵥ z)) - poisson2DRHS J ⬝ᵥ z := by rfl

/-- Pointwise evaluation of `poisson2DObj`. -/
@[simp] theorem poisson2DObj_apply (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) :
    poisson2DObj J z =
      (1 / 2 : ℝ) * (z ⬝ᵥ (poisson2DMatrix J *ᵥ z)) - poisson2DRHS J ⬝ᵥ z := by rfl

/-- Discrete Dirichlet-energy expansion of `poisson2DObj`. -/
theorem poisson2DObj_eq_energy (J : ℕ) (z : Fin (J - 1) × Fin (J - 1) → ℝ) :
    poisson2DObj J z = (1 / 2 : ℝ) *
        ((∑ j : Fin (J - 1), ∑ i : Fin J,
            (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z i.1 (j.1 + 1)) ^ 2) +
          (∑ i : Fin (J - 1), ∑ j : Fin J,
            (poisson2DExt J z (i.1 + 1) (j.1 + 1) - poisson2DExt J z (i.1 + 1) j.1) ^ 2)) -
        poisson2DRHS J ⬝ᵥ z := by
  rw [poisson2DObj_apply, poisson2D_dotProduct_mulVec]

/-- Global convexity of `poisson2DObj J`. -/
theorem poisson2DObj_convexOn (J : ℕ) : ConvexOn ℝ Set.univ (poisson2DObj J) := by
  rw [poisson2DObj_def]
  refine quadForm_convexOn (poisson2DMatrix J) (poisson2DMatrix_isSymm J) (fun v ↦ ?_)
    (poisson2DRHS J)
  rw [poisson2D_dotProduct_mulVec]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Smoothness (`ContDiff ℝ ⊤`) of `poisson2DObj J`. -/
theorem poisson2DObj_contDiff (J : ℕ) : ContDiff ℝ ⊤ (poisson2DObj J) := by
  rw [poisson2DObj_def]; exact quadForm_contDiff (poisson2DMatrix J) (poisson2DRHS J)

end Poisson2D

section MINS

/-- Elementary area integrand `√(1 + a^2 + b^2)` in MINS. -/
noncomputable def minsTerm (a b : ℝ) : ℝ := Real.sqrt (1 + a ^ 2 + b ^ 2)

/-- Definitional unfolding of `minsTerm`. -/
theorem minsTerm_def : minsTerm = fun a b : ℝ ↦ Real.sqrt (1 + a ^ 2 + b ^ 2) := by rfl

/-- Pointwise evaluation of `minsTerm`. -/
@[simp] theorem minsTerm_apply (a b : ℝ) : minsTerm a b = Real.sqrt (1 + a ^ 2 + b ^ 2) := by rfl

/-- Lower bound `1 ≤ minsTerm a b`. -/
theorem one_le_minsTerm (a b : ℝ) : 1 ≤ minsTerm a b := by
  rw [minsTerm_apply, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- Convexity of `(a, b) ↦ √(1 + a^2 + b^2)` on `ℝ × ℝ`. -/
theorem minsTerm_convexOn : ConvexOn ℝ Set.univ (fun v : ℝ × ℝ ↦ minsTerm v.1 v.2) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  simp only [minsTerm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set A : ℝ := 1 + x.1 ^ 2 + x.2 ^ 2
  set B : ℝ := 1 + y.1 ^ 2 + y.2 ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hCS_sq : (1 + x.1 * y.1 + x.2 * y.2) ^ 2 ≤ A * B := by
    have hdiff : A * B - (1 + x.1 * y.1 + x.2 * y.2) ^ 2 =
        (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 + (x.1 * y.2 - x.2 * y.1) ^ 2 := by dsimp [A, B]; ring
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2), sq_nonneg (x.1 * y.2 - x.2 * y.1)]
  have hCS : 1 + x.1 * y.1 + x.2 * y.2 ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA B]; exact Real.le_sqrt_of_sq_le hCS_sq
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc 1 + (t * x.1 + s * y.1) ^ 2 + (t * x.2 + s * y.2) ^ 2
      = (t + s) ^ 2 + (t * x.1 + s * y.1) ^ 2 + (t * x.2 + s * y.2) ^ 2 := by rw [hts, one_pow]
    _ = t ^ 2 * A + s ^ 2 * B + 2 * (t * s) * (1 + x.1 * y.1 + x.2 * y.2) := by
        dsimp [A, B]; ring
    _ ≤ t ^ 2 * A + s ^ 2 * B + 2 * (t * s) * (Real.sqrt A * Real.sqrt B) := by gcongr
    _ = (t * Real.sqrt A + s * Real.sqrt B) ^ 2 := by
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring

/-- Boundary datum `u₀(x, y)` of MINS:
`x(1 - x)` if `y ∈ {0, 1}`, else `0`. -/
noncomputable def minsBC (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 ∨ p.2 = 1 then p.1 * (1 - p.1) else 0

/-- Definitional unfolding of `minsBC`. -/
theorem minsBC_def :
    minsBC = fun p : ℝ × ℝ ↦ if p.2 = 0 ∨ p.2 = 1 then p.1 * (1 - p.1) else 0 := by rfl

/-- Pointwise evaluation of `minsBC`. -/
@[simp] theorem minsBC_apply (p : ℝ × ℝ) :
    minsBC p = if p.2 = 0 ∨ p.2 = 1 then p.1 * (1 - p.1) else 0 := by rfl

/-- Initial guess `z^{L,0}_{i,j} = (i / J)(1 - i / J)` on `(Fin (J + 1) × Fin (J + 1))`. -/
noncomputable def minsInitGuess (J : ℕ) : Fin (J + 1) × Fin (J + 1) → ℝ :=
  fun p ↦ ((p.1 : ℝ) / J) * (1 - (p.1 : ℝ) / J)

/-- Definitional unfolding of `minsInitGuess`. -/
theorem minsInitGuess_def (J : ℕ) :
    minsInitGuess J = fun p ↦ ((p.1 : ℝ) / J) * (1 - (p.1 : ℝ) / J) := by rfl

/-- Pointwise evaluation of `minsInitGuess`. -/
@[simp] theorem minsInitGuess_apply (J : ℕ) (p : Fin (J + 1) × Fin (J + 1)) :
    minsInitGuess J p = ((p.1 : ℝ) / J) * (1 - (p.1 : ℝ) / J) := by rfl

/-- `minsInitGuess J` satisfies the Dirichlet boundary condition `minsBC` on `∂[0, 1]^2`. -/
theorem minsInitGuess_boundary (J : ℕ) (hJ : 1 ≤ J) (p : Fin (J + 1) × Fin (J + 1))
    (hp : p.1.1 = 0 ∨ p.1.1 = J ∨ p.2.1 = 0 ∨ p.2.1 = J) :
    minsInitGuess J p = minsBC (((p.1 : ℝ) / J), ((p.2 : ℝ) / J)) := by
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [minsInitGuess_apply, minsBC_apply]
  rcases hp with h | h | h | h <;> simp [h, div_self hJ_ne]

/-- Discrete minimal surface objective function (, lines 1497–1502). -/
noncomputable def minsObj (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ) : ℝ :=
  (1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J,
    (minsTerm ((J : ℝ) * (z (p.1.castSucc, p.2.succ) - z (p.1.castSucc, p.2.castSucc)))
        ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.castSucc, p.2.succ))) +
      minsTerm ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.succ, p.2.castSucc)))
        ((J : ℝ) * (z (p.1.succ, p.2.castSucc) - z (p.1.castSucc, p.2.castSucc))))

/-- Definitional unfolding of `minsObj`. -/
theorem minsObj_def (J : ℕ) : minsObj J = fun z ↦ (1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J,
    (minsTerm ((J : ℝ) * (z (p.1.castSucc, p.2.succ) - z (p.1.castSucc, p.2.castSucc)))
        ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.castSucc, p.2.succ))) +
      minsTerm ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.succ, p.2.castSucc)))
        ((J : ℝ) * (z (p.1.succ, p.2.castSucc) - z (p.1.castSucc, p.2.castSucc)))) := by rfl

/-- Pointwise evaluation of `minsObj`. -/
@[simp] theorem minsObj_apply (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ) :
    minsObj J z = (1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J,
      (minsTerm ((J : ℝ) * (z (p.1.castSucc, p.2.succ) - z (p.1.castSucc, p.2.castSucc)))
          ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.castSucc, p.2.succ))) +
        minsTerm ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.succ, p.2.castSucc)))
          ((J : ℝ) * (z (p.1.succ, p.2.castSucc) - z (p.1.castSucc, p.2.castSucc)))) := by rfl

/-- Nonnegativity of `minsObj J z`. -/
theorem minsObj_nonneg (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ) : 0 ≤ minsObj J z := by
  rw [minsObj_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ add_nonneg
    (le_trans zero_le_one (one_le_minsTerm _ _)) (le_trans zero_le_one (one_le_minsTerm _ _)))

/-- Global convexity of the MINS objective `minsObj J`. -/
theorem minsObj_convexOn (J : ℕ) : ConvexOn ℝ Set.univ (minsObj J) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  have hpair : ∀ q₁ q₂ r₁ r₂ : Fin (J + 1) × Fin (J + 1),
      minsTerm ((J : ℝ) * ((t • x + s • y) q₁ - (t • x + s • y) q₂))
          ((J : ℝ) * ((t • x + s • y) r₁ - (t • x + s • y) r₂)) ≤
        t * minsTerm ((J : ℝ) * (x q₁ - x q₂)) ((J : ℝ) * (x r₁ - x r₂)) +
          s * minsTerm ((J : ℝ) * (y q₁ - y q₂)) ((J : ℝ) * (y r₁ - y r₂)) := by
    intro q₁ q₂ r₁ r₂
    have h1 : (J : ℝ) * ((t • x + s • y) q₁ - (t • x + s • y) q₂) =
        t * ((J : ℝ) * (x q₁ - x q₂)) + s * ((J : ℝ) * (y q₁ - y q₂)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : (J : ℝ) * ((t • x + s • y) r₁ - (t • x + s • y) r₂) =
        t * ((J : ℝ) * (x r₁ - x r₂)) + s * ((J : ℝ) * (y r₁ - y r₂)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2]
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      minsTerm_convexOn.2 (Set.mem_univ ((J : ℝ) * (x q₁ - x q₂), (J : ℝ) * (x r₁ - x r₂)))
        (Set.mem_univ ((J : ℝ) * (y q₁ - y q₂), (J : ℝ) * (y r₁ - y r₂))) ht hs hts
  let cell (z : Fin (J + 1) × Fin (J + 1) → ℝ) (p : Fin J × Fin J) : ℝ :=
    minsTerm ((J : ℝ) * (z (p.1.castSucc, p.2.succ) - z (p.1.castSucc, p.2.castSucc)))
        ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.castSucc, p.2.succ))) +
      minsTerm ((J : ℝ) * (z (p.1.succ, p.2.succ) - z (p.1.succ, p.2.castSucc)))
        ((J : ℝ) * (z (p.1.succ, p.2.castSucc) - z (p.1.castSucc, p.2.castSucc)))
  have hcell (p : Fin J × Fin J) : cell (t • x + s • y) p ≤ t * cell x p + s * cell y p :=
    (add_le_add
      (hpair (p.1.castSucc, p.2.succ) (p.1.castSucc, p.2.castSucc)
        (p.1.succ, p.2.succ) (p.1.castSucc, p.2.succ))
      (hpair (p.1.succ, p.2.succ) (p.1.succ, p.2.castSucc)
        (p.1.succ, p.2.castSucc) (p.1.castSucc, p.2.castSucc))).trans_eq
      (by dsimp [cell]; ring)
  simp only [minsObj_apply, smul_eq_mul]
  calc (1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J, cell (t • x + s • y) p
      ≤ (1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J, (t * cell x p + s * cell y p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hcell p) (by positivity)
    _ = t * ((1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J, cell x p) +
          s * ((1 / (2 * (J : ℝ) ^ 2)) * ∑ p : Fin J × Fin J, cell y p) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of the MINS objective `minsObj J`. -/
theorem minsObj_contDiff (J : ℕ) : ContDiff ℝ ⊤ (minsObj J) := by
  have hterm : ∀ q₁ q₂ r₁ r₂ : Fin (J + 1) × Fin (J + 1), ContDiff ℝ ⊤
      (fun z : Fin (J + 1) × Fin (J + 1) → ℝ ↦
        minsTerm ((J : ℝ) * (z q₁ - z q₂)) ((J : ℝ) * (z r₁ - z r₂))) := by
    intro q₁ q₂ r₁ r₂; simp only [minsTerm_def]
    refine ContDiff.sqrt ?_ fun z ↦ by positivity
    let ev (q : Fin (J + 1) × Fin (J + 1)) :
        ContDiff ℝ ⊤ (fun z : Fin (J + 1) × Fin (J + 1) → ℝ ↦ z q) :=
      contDiff_apply ℝ (fun _ ↦ ℝ) q
    exact (contDiff_const.add ((contDiff_const.mul ((ev q₁).sub (ev q₂))).pow 2)).add
      ((contDiff_const.mul ((ev r₁).sub (ev r₂))).pow 2)
  rw [minsObj_def]
  exact contDiff_const.mul (ContDiff.sum fun p _ ↦ (hterm _ _ _ _).add (hterm _ _ _ _))

end MINS

section MOREBV

/-- Interior residual at shifted index `(i, j) : Fin (J - 1) × Fin (J - 1)` corresponding to
grid node `(i + 1, j + 1)` in the MOREBV problem. -/
noncomputable def morebvResidual (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ)
    (i j : Fin (J - 1)) : ℝ :=
  4 * z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) - z (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
    z (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) - z (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩) -
    z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) +
    (z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) +
      ((i.1 + 1 : ℕ) : ℝ) / J + ((j.1 + 1 : ℕ) : ℝ) / J + 1) ^ 3 / (2 * (J : ℝ) ^ 2)

/-- Definitional unfolding of `morebvResidual`. -/
theorem morebvResidual_def (J : ℕ) : morebvResidual J = fun z i j ↦
    4 * z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) - z (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
      z (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) - z (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩) -
      z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) +
      (z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) +
        ((i.1 + 1 : ℕ) : ℝ) / J + ((j.1 + 1 : ℕ) : ℝ) / J + 1) ^ 3 / (2 * (J : ℝ) ^ 2) := by rfl

/-- Pointwise evaluation of `morebvResidual`. -/
@[simp] theorem morebvResidual_apply (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ)
    (i j : Fin (J - 1)) : morebvResidual J z i j =
    4 * z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) - z (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
      z (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) - z (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩) -
      z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) +
      (z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) +
        ((i.1 + 1 : ℕ) : ℝ) / J + ((j.1 + 1 : ℕ) : ℝ) / J + 1) ^ 3 / (2 * (J : ℝ) ^ 2) := by rfl

/-- Nonlinear least-squares objective `F(z) := ∑_{i,j=1}^{J-1} (morebvResidual J z i j)^2` of
the MOREBV problem (, lines 1564–1567). -/
noncomputable def morebvObj (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ) : ℝ :=
  ∑ p : Fin (J - 1) × Fin (J - 1), (morebvResidual J z p.1 p.2) ^ 2

/-- Definitional unfolding of `morebvObj`. -/
theorem morebvObj_def (J : ℕ) : morebvObj J =
    fun z ↦ ∑ p : Fin (J - 1) × Fin (J - 1), (morebvResidual J z p.1 p.2) ^ 2 := by rfl

/-- Pointwise evaluation of `morebvObj`. -/
@[simp] theorem morebvObj_apply (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ) :
    morebvObj J z = ∑ p : Fin (J - 1) × Fin (J - 1), (morebvResidual J z p.1 p.2) ^ 2 := by rfl

/-- Nonnegativity of `morebvObj J z`. -/
theorem morebvObj_nonneg (J : ℕ) (z : Fin (J + 1) × Fin (J + 1) → ℝ) : 0 ≤ morebvObj J z := by
  rw [morebvObj_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Smoothness (`ContDiff ℝ ⊤`) of the MOREBV objective `morebvObj J`. -/
theorem morebvObj_contDiff (J : ℕ) : ContDiff ℝ ⊤ (morebvObj J) := by
  have hres : ∀ i j : Fin (J - 1), ContDiff ℝ ⊤
      (fun z : Fin (J + 1) × Fin (J + 1) → ℝ ↦ morebvResidual J z i j) := by
    intro i j; simp only [morebvResidual_apply]
    let ev (a b : Fin (J + 1)) :
        ContDiff ℝ ⊤ (fun z : Fin (J + 1) × Fin (J + 1) → ℝ ↦ z (a, b)) :=
      contDiff_apply ℝ (fun _ ↦ ℝ) (a, b)
    have hlin : ContDiff ℝ ⊤ (fun z : Fin (J + 1) × Fin (J + 1) → ℝ ↦
        4 * z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          z (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          z (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          z (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩) -
          z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩)) :=
      ((((contDiff_const.mul (ev _ _)).sub (ev _ _)).sub (ev _ _)).sub (ev _ _)).sub (ev _ _)
    have hcub : ContDiff ℝ ⊤ (fun z : Fin (J + 1) × Fin (J + 1) → ℝ ↦
        (z (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) +
          ((i.1 + 1 : ℕ) : ℝ) / J + ((j.1 + 1 : ℕ) : ℝ) / J + 1) ^ 3 /
          (2 * (J : ℝ) ^ 2)) :=
      ((((((ev _ _).add contDiff_const).add contDiff_const).add
        contDiff_const).pow 3).div_const _)
    exact hlin.add hcub
  rw [morebvObj_def]; exact ContDiff.sum fun p _ ↦ (hres p.1 p.2).pow 2

/-- Non-convexity of the MOREBV objective `morebvObj J` for every grid size `J ≥ 2`.
Taking `z₀` equal to `100 J^2` at boundary node `(0, 1)` and `0` elsewhere, and perturbing
`z_{1,1}` by `±1`, yields `(1/2)(F(z_+) + F(z_-)) < F(z₀)`. -/
theorem morebvObj_not_convexOn {J : ℕ} (hJ : 2 ≤ J) : ¬ ConvexOn ℝ Set.univ (morebvObj J) := by
  intro hconv
  let z0 : Fin (J + 1) × Fin (J + 1) → ℝ :=
    fun p ↦ if p.1.1 = 0 ∧ p.2.1 = 1 then 100 * (J : ℝ) ^ 2 else 0
  let δ : Fin (J + 1) × Fin (J + 1) → ℝ := fun p ↦ if p.1.1 = 1 ∧ p.2.1 = 1 then 1 else 0
  let zp : Fin (J + 1) × Fin (J + 1) → ℝ := z0 + δ
  let zm : Fin (J + 1) × Fin (J + 1) → ℝ := z0 - δ
  have hmid : (1 / 2 : ℝ) • zp + (1 / 2 : ℝ) • zm = z0 := by
    ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zp, zm]; ring
  have hineq := hconv.2 (Set.mem_univ zp) (Set.mem_univ zm)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hineq
  let q0 : Fin (J - 1) × Fin (J - 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let term (q : Fin (J - 1) × Fin (J - 1)) : ℝ :=
    (1 / 2 : ℝ) * (morebvResidual J zp q.1 q.2) ^ 2 +
      (1 / 2 : ℝ) * (morebvResidual J zm q.1 q.2) ^ 2 - (morebvResidual J z0 q.1 q.2) ^ 2
  have hsum_eq : (1 / 2 : ℝ) * morebvObj J zp + (1 / 2 : ℝ) * morebvObj J zm - morebvObj J z0 =
      ∑ q : Fin (J - 1) × Fin (J - 1), term q := by
    simp only [morebvObj_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      term]
  have hsplit := (Finset.add_sum_erase Finset.univ term (Finset.mem_univ q0)).symm
  have hother : ∀ q ∈ Finset.univ.erase q0,
      term q ≤ (if q.1.1 = 1 ∧ q.2.1 = 0 then (1 : ℝ) else 0) +
        (if q.1.1 = 0 ∧ q.2.1 = 1 then (1 : ℝ) else 0) := by
    intro q hq
    have hq_ne : q ≠ q0 := (Finset.mem_erase.mp hq).1
    have hδc : δ (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩) = 0 := by
      simp only [δ]; rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩
      exact absurd (Prod.ext (Fin.ext (by dsimp [q0] at *; omega))
        (Fin.ext (by dsimp [q0] at *; omega))) hq_ne
    have hδr : δ (⟨q.1.1 + 2, by omega⟩, ⟨q.2.1 + 1, by omega⟩) = 0 := by
      simp [δ, show q.1.1 + 2 ≠ 1 by omega]
    have hδt : δ (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 2, by omega⟩) = 0 := by
      simp [δ, show q.2.1 + 2 ≠ 1 by omega]
    let d : ℝ := -δ (⟨q.1.1, by omega⟩, ⟨q.2.1 + 1, by omega⟩) -
      δ (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1, by omega⟩)
    have hrp : morebvResidual J zp q.1 q.2 = morebvResidual J z0 q.1 q.2 + d := by
      simp only [morebvResidual_apply, zp, Pi.add_apply, hδc, hδr, hδt, add_zero, d]; ring
    have hrm : morebvResidual J zm q.1 q.2 = morebvResidual J z0 q.1 q.2 - d := by
      simp only [morebvResidual_apply, zm, Pi.sub_apply, hδc, hδr, hδt, sub_zero, d]; ring
    have hterm_q : term q = d ^ 2 := by dsimp [term]; rw [hrp, hrm]; ring
    rw [hterm_q]
    have hδl : δ (⟨q.1.1, by omega⟩, ⟨q.2.1 + 1, by omega⟩) =
        if q.1.1 = 1 ∧ q.2.1 = 0 then 1 else 0 := by dsimp [δ]; congr 1; exact propext (by omega)
    have hδb : δ (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1, by omega⟩) =
        if q.1.1 = 0 ∧ q.2.1 = 1 then 1 else 0 := by dsimp [δ]; congr 1; exact propext (by omega)
    dsimp [d]; rw [hδl, hδb]; split_ifs <;> first | omega | norm_num
  have hbound_other : ∑ q ∈ Finset.univ.erase q0, term q ≤ 2 := by
    have hle1 : ∑ q ∈ Finset.univ.erase q0, term q ≤ ∑ q : Fin (J - 1) × Fin (J - 1),
        ((if q.1.1 = 1 ∧ q.2.1 = 0 then (1 : ℝ) else 0) +
          (if q.1.1 = 0 ∧ q.2.1 = 1 then (1 : ℝ) else 0)) :=
      (Finset.sum_le_sum hother).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity)
    have hs_le (a b : ℕ) : (∑ q : Fin (J - 1) × Fin (J - 1),
        if q.1.1 = a ∧ q.2.1 = b then (1 : ℝ) else 0) ≤ 1 := by
      by_cases hab : a < J - 1 ∧ b < J - 1
      · rw [sum_ite_eq_of_iff _ _ (⟨a, hab.1⟩, ⟨b, hab.2⟩) fun q ↦
          ⟨fun ⟨ha, hb⟩ ↦ Prod.ext (Fin.ext ha) (Fin.ext hb),
            fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩]
      · simp [show ∀ q : Fin (J - 1) × Fin (J - 1), ¬(q.1.1 = a ∧ q.2.1 = b) by
          intro q ⟨_, _⟩; have := q.1.isLt; have := q.2.isLt; omega]
    rw [Finset.sum_add_distrib] at hle1; linarith [hs_le 1 0, hs_le 0 1]
  let c : ℝ := 2 / (J : ℝ) + 1
  have hr0_val :
      morebvResidual J z0 q0.1 q0.2 = -100 * (J : ℝ) ^ 2 + c ^ 3 / (2 * (J : ℝ) ^ 2) := by
    simp only [morebvResidual_apply, q0, Nat.zero_add, z0, c]; norm_num; ring
  have hrp_val : morebvResidual J zp q0.1 q0.2 =
      4 - 100 * (J : ℝ) ^ 2 + (1 + c) ^ 3 / (2 * (J : ℝ) ^ 2) := by
    simp only [morebvResidual_apply, q0, Nat.zero_add, zp, Pi.add_apply, z0, δ, c]; norm_num; ring
  have hrm_val : morebvResidual J zm q0.1 q0.2 =
      -4 - 100 * (J : ℝ) ^ 2 + (-1 + c) ^ 3 / (2 * (J : ℝ) ^ 2) := by
    simp only [morebvResidual_apply, q0, Nat.zero_add, zm, Pi.sub_apply, z0, δ, c]; norm_num; ring
  have hJR2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ_pos : (0 : ℝ) < J := by linarith
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [show (0 : ℝ) ≤ 2 / J by positivity]
  have hc2 : c ≤ 2 := by
    have : (2 : ℝ) / J ≤ 1 := div_le_one_of_le₀ hJR2 hJ_pos.le
    dsimp [c]; linarith
  have hterm0 : term q0 + 2 =
      (-1200 * (J : ℝ) ^ 4 * c + 72 * (J : ℝ) ^ 4 + 48 * (J : ℝ) ^ 2 * c ^ 2 +
        16 * (J : ℝ) ^ 2 + 15 * c ^ 4 + 15 * c ^ 2 + 1) / (4 * (J : ℝ) ^ 4) := by
    dsimp [term]; rw [hr0_val, hrp_val, hrm_val]; field_simp; ring
  have hJ2_ge : (4 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
  have hJ4_ge : (16 : ℝ) ≤ (J : ℝ) ^ 4 := by nlinarith
  have hc2_le : c ^ 2 ≤ 4 := by nlinarith
  have hc4_le : c ^ 4 ≤ 16 := by nlinarith [sq_nonneg c]
  have hnum_neg : -1200 * (J : ℝ) ^ 4 * c + 72 * (J : ℝ) ^ 4 + 48 * (J : ℝ) ^ 2 * c ^ 2 +
      16 * (J : ℝ) ^ 2 + 15 * c ^ 4 + 15 * c ^ 2 + 1 < 0 := by
    have h1 : -1200 * (J : ℝ) ^ 4 * c ≤ -1200 * (J : ℝ) ^ 4 := by
      nlinarith [pow_nonneg hJ_pos.le 4]
    have h2 : 48 * (J : ℝ) ^ 2 * c ^ 2 ≤ 48 * (J : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_left hc2_le (by positivity)).trans (by nlinarith)
    have h3 : 16 * (J : ℝ) ^ 2 ≤ 4 * (J : ℝ) ^ 4 := by nlinarith
    linarith
  have hneg : term q0 + 2 < 0 := by
    rw [hterm0]; exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  linarith

end MOREBV

end Papers.arxiv_2207_12136
