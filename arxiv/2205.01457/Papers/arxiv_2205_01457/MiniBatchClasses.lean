module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v1),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01457.ConjugateLosses
public import Papers.arxiv_2205_01457.ConvexDuality
public import Papers.arxiv_2205_01457.MiniBatchProx
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Mini-Batch Proximal Classes: `(P, c)` Parameterization, HalfSquared, Logistic, and Hinge

Formalization of Section 4.2 (`MiniBatchConvLinOptimizer` `(P, c)` dual parameterization and the
concrete `HalfSquared`, `Logistic`, and `Hinge` mini-batch classes) of `arXiv:2205.01457v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `(P, c)` parameterization: `miniBatchP`, `miniBatchC`, `miniBatchDualReal`, and
  `miniBatchDual_eq_miniBatchDualReal`.
* `HalfSquared` class: `miniBatchHalfSquaredDual`, `miniBatchDual_halfSquaredLoss_eq`,
  `posDef_transpose_mul_add_nat_smul_one`, `cholesky_miniBatchHalfSquared_solve`,
  `miniBatchHalfSquaredDual_isMaxOn_iff`, and `halfSquared_miniBatch_cholesky_recovery`.
* `Logistic` class: `miniBatchBox`, `nonempty_miniBatchBox`, `isCompact_miniBatchBox`,
  `convex_miniBatchBox`, `miniBatchLogisticDual`, `miniBatchDual_softplus_eq`,
  `miniBatchDual_softplus_of_mem`, `miniBatchDual_softplus_of_notMem`,
  `continuousOn_miniBatchLogisticDual`, `strictConcaveOn_miniBatchLogisticDual`,
  `existsUnique_isMaxOn_miniBatchLogisticDual`, `mem_Ioo_of_isMaxOn_miniBatchLogisticDual`, and
  `logistic_miniBatch_recovery`.
* `Hinge` class: `miniBatchHingeDual`, `miniBatchDual_relu_eq`,
  `miniBatchDual_relu_of_mem`, `miniBatchDual_relu_of_notMem`,
  `continuousOn_miniBatchHingeDual`, `isMaxOn_miniBatchDual_relu_iff`,
  `hinge_miniBatch_attainment_and_recovery`, and
  `exists_miniBatchHinge_missing_minus_sign_counterexample`.
* Non-vacuity witness: `nonvacuity_miniBatch_fin2`.

## Source correspondence

* Section 4.2 `(P, c)` (`proxpt.tex:858-898`): `miniBatchP`, `miniBatchC`, `miniBatchDualReal`,
  `miniBatchDual_eq_miniBatchDualReal`.
* Section 4.2.1 `HalfSquared` (`proxpt.tex:899-932`): `miniBatchHalfSquaredDual`,
  `miniBatchDual_halfSquaredLoss_eq`, `posDef_transpose_mul_add_nat_smul_one`,
  `cholesky_miniBatchHalfSquared_solve`, `miniBatchHalfSquaredDual_isMaxOn_iff`,
  `halfSquared_miniBatch_cholesky_recovery`.
* Section 4.2.2 `Logistic` (`proxpt.tex:933-965`): `miniBatchBox`, `isCompact_miniBatchBox`,
  `convex_miniBatchBox`, `miniBatchLogisticDual`, `miniBatchDual_softplus_eq`,
  `continuousOn_miniBatchLogisticDual`, `strictConcaveOn_miniBatchLogisticDual`,
  `existsUnique_isMaxOn_miniBatchLogisticDual`, `mem_Ioo_of_isMaxOn_miniBatchLogisticDual`,
  `logistic_miniBatch_recovery`.
* Section 4.2.3 `Hinge` (`proxpt.tex:967-1001`): `miniBatchHingeDual`,
  `miniBatchDual_relu_eq`, `isMaxOn_miniBatchDual_relu_iff`,
  `hinge_miniBatch_attainment_and_recovery`,
  `exists_miniBatchHinge_missing_minus_sign_counterexample`.

## Formalization Notes

In `arXiv:2205.01457v1`, both the generic dual oracle prose (`proxpt.tex:858`) and the `Hinge` dual
display (`proxpt.tex:970`) omit the leading minus sign on `(1 / 2) * ‖P s‖₂²`, writing
`+(1 / 2) * ‖P s‖₂²` instead of `-(1 / 2) * ‖P s‖₂²` (whereas the derived dual at
`proxpt.tex:849, 854`, the `HalfSquared` display at `proxpt.tex:903`, and the `CVXPY` code in
`proxpt.tex:950, 989` include the negative sign). The missing minus sign yields a wrong dual
maximizer and primal iterate on `1 × 1` `Hinge` regression, witnessed by
`exists_miniBatchHinge_missing_minus_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### Private inner-product, matrix, and `EReal` helpers -/

section Helpers

private lemma inner_transpose_toEuclideanLin {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪Aᵀ.toEuclideanLin s, x⟫ = ⟪s, A.toEuclideanLin x⟫ := by
  have hadj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_mul_apply {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, M.toEuclideanLin y⟫ = ⟪M.toEuclideanLin x, y⟫ := by
  have hadj := congrArg (fun L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) ↦
    ⟪x, L y⟫) (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M)
  simp only [hM.eq] at hadj
  exact hadj.trans (LinearMap.adjoint_inner_right M.toEuclideanLin x y)

private lemma ereal_coe_sum {ι : Type*} (S : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ S, r i : ℝ) : EReal) = ∑ i ∈ S, (r i : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_ne_bot {ι : Type*} {S : Finset ι} {u : ι → EReal}
    (hu : ∀ i ∈ S, u i ≠ ⊥) : ∑ i ∈ S, u i ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hu a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_top_of_exists_top {ι : Type*} {S : Finset ι} {u : ι → EReal}
    (hbot : ∀ i ∈ S, u i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ S) (htop : u i₀ = ⊤) :
    ∑ i ∈ S, u i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase S u hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private lemma coe_pos_mul_ne_bot {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact top_ne_bot

private lemma quad_neg_norm_concaveOn {m d : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin m))) (hS : Convex ℝ S) :
    ConcaveOn ℝ S (fun s ↦ -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫) := by
  refine ⟨hS, fun s₁ _ s₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  set u₁ := P.toEuclideanLin s₁; set u₂ := P.toEuclideanLin s₂
  have hlin : P.toEuclideanLin (a₁ • s₁ + a₂ • s₂) = a₁ • u₁ + a₂ • u₂ := by
    simp [u₁, u₂, map_add, map_smul]
  have hgap : a₁ * ‖u₁‖ ^ 2 + a₂ * ‖u₂‖ ^ 2 - ‖a₁ • u₁ + a₂ • u₂‖ ^ 2 =
      a₁ * a₂ * ‖u₁ - u₂‖ ^ 2 := by
    have hb : a₂ = 1 - a₁ := by linarith
    subst hb
    have hadd := norm_add_sq_real (a₁ • u₁) ((1 - a₁) • u₂)
    have hsub := norm_sub_sq_real u₁ u₂
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs, real_inner_smul_left, real_inner_smul_right] at hadd
    rw [hadd, hsub]; ring
  have hle_sq : ‖P.toEuclideanLin (a₁ • s₁ + a₂ • s₂)‖ ^ 2 ≤ a₁ * ‖u₁‖ ^ 2 + a₂ * ‖u₂‖ ^ 2 := by
    rw [hlin]; linarith [hgap, mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg ‖u₁ - u₂‖)]
  have hinner : ⟪c, a₁ • s₁ + a₂ • s₂⟫ = a₁ * ⟪c, s₁⟫ + a₂ * ⟪c, s₂⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hinner]; linarith

end Helpers

/-! ### Section 4.2: `(P, c)` dual parameterization -/

section Parameterization

variable {m d : ℕ}

/-- Matrix dual factor `P = √η • Aᵀ` passed to `MiniBatchConvLinOptimizer` dual solvers. -/
def miniBatchP (A : Matrix (Fin m) (Fin d) ℝ) (η : ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Real.sqrt η • Aᵀ

/-- Unapplied defining formula for `miniBatchP`. -/
theorem miniBatchP_def : miniBatchP (m := m) (d := d) = fun A η ↦ Real.sqrt η • Aᵀ := (rfl)

/-- Pointwise evaluation formula for `miniBatchP`. -/
@[simp] theorem miniBatchP_apply (A : Matrix (Fin m) (Fin d) ℝ) (η : ℝ) :
    miniBatchP A η = Real.sqrt η • Aᵀ := (rfl)

/-- Affine linear prediction vector `c = A xₜ + b` passed to `MiniBatchConvLinOptimizer` dual
solvers. -/
def miniBatchC (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin xₜ + b

/-- Unapplied defining formula for `miniBatchC`. -/
theorem miniBatchC_def : miniBatchC (m := m) (d := d) = fun A xₜ b ↦ A.toEuclideanLin xₜ + b :=
  (rfl)

/-- Pointwise evaluation formula for `miniBatchC`. -/
@[simp] theorem miniBatchC_apply (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) : miniBatchC A xₜ b = A.toEuclideanLin xₜ + b := (rfl)

/-- Real-valued `(P, c)`-parameterized mini-batch dual objective
`s ↦ -(1 / 2) * ‖P s‖ ^ 2 + ⟪c, s⟫ - ∑ i, (m : ℝ)⁻¹ * hStarReal (m * s i)`. -/
def miniBatchDualReal (hStarReal : ℝ → ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ -
    ∑ i : Fin m, (m : ℝ)⁻¹ * hStarReal ((m : ℝ) * s i)

/-- Unapplied defining formula for `miniBatchDualReal`. -/
theorem miniBatchDualReal_def (hStarReal : ℝ → ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    miniBatchDualReal hStarReal P c = fun s ↦
      -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ -
        ∑ i : Fin m, (m : ℝ)⁻¹ * hStarReal ((m : ℝ) * s i) := (rfl)

/-- Pointwise evaluation formula for `miniBatchDualReal`. -/
@[simp] theorem miniBatchDualReal_apply (hStarReal : ℝ → ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) :
    miniBatchDualReal hStarReal P c s =
      -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ -
        ∑ i : Fin m, (m : ℝ)⁻¹ * hStarReal ((m : ℝ) * s i) := (rfl)

private lemma miniBatchDual_eq_miniBatchDualReal_of_nonneg
    {h : ℝ → EReal} {hStarReal : ℝ → ℝ}
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) (s : EuclideanSpace ℝ (Fin m))
    (hconj : ∀ i : Fin m,
      TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i) =
        (hStarReal ((m : ℝ) * s i) : EReal)) :
    miniBatchDual h A xₜ b η s =
      (miniBatchDualReal hStarReal (miniBatchP A η) (miniBatchC A xₜ b) s : EReal) := by
  rw [miniBatchDual_apply, miniBatchDualReal_apply, miniBatchP_apply, miniBatchC_apply]
  have hnorm : ‖(Real.sqrt η • Aᵀ).toEuclideanLin s‖ ^ 2 = η * ‖Aᵀ.toEuclideanLin s‖ ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hη]
  have hi (i : Fin m) : (((m : ℝ)⁻¹ : ℝ) : EReal) *
      TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i) =
      (((m : ℝ)⁻¹ * hStarReal ((m : ℝ) * s i) : ℝ) : EReal) := by
    rw [hconj i, ← EReal.coe_mul]
  rw [hnorm, Finset.sum_congr rfl fun i _ ↦ hi i, ← ereal_coe_sum, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]
  ring

/-- Equivalence between `miniBatchDual` and `miniBatchDualReal` under `(P, c)` parameterization
when `0 < η` and `h* (m * s i)` equals `(hStarReal (m * s i) : EReal)` for all `i`. -/
theorem miniBatchDual_eq_miniBatchDualReal {h : ℝ → EReal} {hStarReal : ℝ → ℝ}
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin m))
    (hconj : ∀ i : Fin m,
      TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i) =
        (hStarReal ((m : ℝ) * s i) : EReal)) :
    miniBatchDual h A xₜ b η s =
      (miniBatchDualReal hStarReal (miniBatchP A η) (miniBatchC A xₜ b) s : EReal) :=
  miniBatchDual_eq_miniBatchDualReal_of_nonneg A xₜ b hη.le s hconj

end Parameterization

/-! ### Section 4.2.1: `HalfSquared` class and Cholesky SPD solve -/

section HalfSquaredClass

variable {m d : ℕ}

/-- Real-valued dual objective for the mini-batch `HalfSquared` class:
`s ↦ -(1 / 2) * ⟪s, (Pᵀ * P + (m : ℝ) • 1) s⟫ + ⟪c, s⟫`. -/
def miniBatchHalfSquaredDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(1 / 2) * ⟪s, (Pᵀ * P + (m : ℝ) • 1).toEuclideanLin s⟫ + ⟪c, s⟫

/-- Unapplied defining formula for `miniBatchHalfSquaredDual`. -/
theorem miniBatchHalfSquaredDual_def (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    miniBatchHalfSquaredDual P c = fun s ↦
      -(1 / 2) * ⟪s, (Pᵀ * P + (m : ℝ) • 1).toEuclideanLin s⟫ + ⟪c, s⟫ := (rfl)

/-- Pointwise evaluation formula for `miniBatchHalfSquaredDual`. -/
@[simp] theorem miniBatchHalfSquaredDual_apply (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) :
    miniBatchHalfSquaredDual P c s =
      -(1 / 2) * ⟪s, (Pᵀ * P + (m : ℝ) • 1).toEuclideanLin s⟫ + ⟪c, s⟫ := (rfl)

/-- Identity relating `miniBatchDual` for `halfSquaredLoss` to `miniBatchHalfSquaredDual`
under `(P, c)` parameterization (`0 < m`, `0 ≤ η`). -/
theorem miniBatchDual_halfSquaredLoss_eq (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 ≤ η) (s : EuclideanSpace ℝ (Fin m)) :
    miniBatchDual (fun z ↦ (halfSquaredLoss z : EReal)) A xₜ b η s =
      (miniBatchHalfSquaredDual (miniBatchP A η) (miniBatchC A xₜ b) s : EReal) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  rw [miniBatchDual_eq_miniBatchDualReal_of_nonneg (hStarReal := halfSquaredLoss) A xₜ b hη s
    fun _ ↦ fenchelConjugate_halfSquaredLoss _, EReal.coe_eq_coe_iff, miniBatchDualReal_apply,
    miniBatchHalfSquaredDual_apply]
  set P := miniBatchP A η
  have h1 : (Pᵀ * P).toEuclideanLin s = Pᵀ.toEuclideanLin (P.toEuclideanLin s) := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have h2 : ((m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin s = (m : ℝ) • s := by
    ext i; simp
  have h3 : ⟪s, Pᵀ.toEuclideanLin (P.toEuclideanLin s)⟫ = ‖P.toEuclideanLin s‖ ^ 2 := by
    rw [← inner_transpose_toEuclideanLin Pᵀ, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
  have h4 : ⟪s, (m : ℝ) • s⟫ = (m : ℝ) * ∑ i : Fin m, (s i) ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have hquad : ⟪s, (Pᵀ * P + (m : ℝ) • 1).toEuclideanLin s⟫ =
      ‖P.toEuclideanLin s‖ ^ 2 + (m : ℝ) * ∑ i : Fin m, (s i) ^ 2 := by
    rw [map_add, LinearMap.add_apply, h1, h2, inner_add_right, h3, h4]
  have hi (i : Fin m) : (m : ℝ)⁻¹ * halfSquaredLoss ((m : ℝ) * s i) =
      (1 / 2) * (m : ℝ) * (s i) ^ 2 := by
    rw [halfSquaredLoss_apply]; field_simp [hm_pos.ne']
  rw [hquad, Finset.sum_congr rfl fun i _ ↦ hi i, ← Finset.mul_sum]; ring

/-- For `0 < m` and any `P : Matrix (Fin d) (Fin m) ℝ`, `Pᵀ * P + (m : ℝ) • 1` is symmetric
positive definite. -/
theorem posDef_transpose_mul_add_nat_smul_one (P : Matrix (Fin d) (Fin m) ℝ) (hm : 0 < m) :
    (Pᵀ * P + (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  have hPTP : (Pᵀ * P).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  exact Matrix.PosDef.posSemidef_add hPTP (Matrix.PosDef.one.smul (Nat.cast_pos.2 hm))

/-- Cholesky factorization `L * Lᵀ = Pᵀ * P + m • 1`, invertibility of `L` and `Lᵀ`, and
equivalence between Cholesky triangular solves and `(Pᵀ * P + m • 1)⁻¹ c` (`0 < m`). -/
theorem cholesky_miniBatchHalfSquared_solve (P : Matrix (Fin d) (Fin m) ℝ) (hm : 0 < m)
    (c sStar : EuclideanSpace ℝ (Fin m)) :
    let hM := posDef_transpose_mul_add_nat_smul_one P hm
    let L := TauCeti.cholesky
      ⟨⟨Pᵀ * P + (m : ℝ) • 1, Matrix.isHermitian_iff_isSelfAdjoint.1 hM.isHermitian⟩, hM⟩
    L.1 * L.1ᵀ = Pᵀ * P + (m : ℝ) • 1 ∧ IsUnit L.1 ∧ IsUnit L.1ᵀ ∧
      ((L.1 *ᵥ (L.1ᵀ *ᵥ sStar.ofLp) = c.ofLp) ↔
        sStar = (Pᵀ * P + (m : ℝ) • 1)⁻¹.toEuclideanLin c) := by
  intro hM L
  have hmul : L.1 * L.1ᵀ = Pᵀ * P + (m : ℝ) • 1 := TauCeti.cholesky_mul_transpose _
  have hdet_L : L.1.det ≠ 0 := fun h0 ↦ hM.det_pos.ne' <| by
    rw [← hmul, Matrix.det_mul, h0, zero_mul]
  have hunit_L : IsUnit L.1 := (Matrix.isUnit_iff_isUnit_det L.1).2 (isUnit_iff_ne_zero.2 hdet_L)
  have hdet_unit : IsUnit (Pᵀ * P + (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit
  refine ⟨hmul, hunit_L, (Matrix.isUnit_transpose L.1).2 hunit_L, ?_⟩
  rw [Matrix.mulVec_mulVec, hmul]
  refine ⟨fun h ↦ WithLp.ofLp_injective 2 ?_, fun h ↦ ?_⟩
  · calc sStar.ofLp
        = ((Pᵀ * P + (m : ℝ) • 1)⁻¹ * (Pᵀ * P + (m : ℝ) • 1)) *ᵥ sStar.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
      _ = (Pᵀ * P + (m : ℝ) • 1)⁻¹ *ᵥ c.ofLp := by rw [← Matrix.mulVec_mulVec, h]
  · rw [h]
    change (Pᵀ * P + (m : ℝ) • 1) *ᵥ ((Pᵀ * P + (m : ℝ) • 1)⁻¹ *ᵥ c.ofLp) = c.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]

/-- Characterization of global maximizers of `miniBatchHalfSquaredDual P c` (`0 < m`). -/
theorem miniBatchHalfSquaredDual_isMaxOn_iff (P : Matrix (Fin d) (Fin m) ℝ) (hm : 0 < m)
    (c s : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (miniBatchHalfSquaredDual P c) Set.univ s ↔
      s = (Pᵀ * P + (m : ℝ) • 1)⁻¹.toEuclideanLin c := by
  set M := Pᵀ * P + (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hM : M.PosDef := posDef_transpose_mul_add_nat_smul_one P hm
  have hdet_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  set sStar := M⁻¹.toEuclideanLin c
  have hMsStar : M.toEuclideanLin sStar = c := by
    dsimp only [sStar]; rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv M hdet_unit]
    ext i; simp
  have hdiff (x : EuclideanSpace ℝ (Fin m)) :
      miniBatchHalfSquaredDual P c sStar - miniBatchHalfSquaredDual P c x =
        (1 / 2) * ⟪x - sStar, M.toEuclideanLin (x - sStar)⟫ := by
    have hsym := inner_toEuclideanLin_symm hM.isHermitian sStar x
    have h3 := inner_toEuclideanLin_symm hM.isHermitian sStar sStar
    have h4 : ⟪x, M.toEuclideanLin sStar⟫ = ⟪M.toEuclideanLin sStar, x⟫ := real_inner_comm _ _
    simp only [miniBatchHalfSquaredDual_apply]
    change -(1 / 2) * ⟪sStar, M.toEuclideanLin sStar⟫ + ⟪c, sStar⟫ -
        (-(1 / 2) * ⟪x, M.toEuclideanLin x⟫ + ⟪c, x⟫) =
      (1 / 2) * ⟪x - sStar, M.toEuclideanLin (x - sStar)⟫
    rw [← hMsStar, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h3, hsym, h4]; ring
  rw [isMaxOn_univ_iff]
  refine ⟨fun hmax ↦ by_contra fun hne ↦ ?_, fun h x ↦ ?_⟩
  · have hle := hmax sStar
    have hne' : (s - sStar).ofLp ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < ⟪s - sStar, M.toEuclideanLin (s - sStar)⟫ := by
      simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hM.dotProduct_mulVec_pos hne'
    linarith [hdiff s]
  · rw [h]
    have hnn : 0 ≤ ⟪x - sStar, M.toEuclideanLin (x - sStar)⟫ := by
      simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hM.posSemidef.dotProduct_mulVec_nonneg (x - sStar).ofLp
    linarith [hdiff x]

/-- End-to-end `HalfSquared` mini-batch Cholesky dual solve and primal proximal recovery (`0 < m`,
`0 < η`). -/
theorem halfSquared_miniBatch_cholesky_recovery (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) :
    let P := miniBatchP A η
    let c := miniBatchC A xₜ b
    let M := Pᵀ * P + (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
    let hM := posDef_transpose_mul_add_nat_smul_one P hm
    let L := TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.1 hM.isHermitian⟩, hM⟩
    let sStar := M⁻¹.toEuclideanLin c
    let xStar := xₜ - η • Aᵀ.toEuclideanLin sStar
    IsMaxOn (miniBatchDual (fun z ↦ (halfSquaredLoss z : EReal)) A xₜ b η) Set.univ sStar ∧
      (∀ s, IsMaxOn (miniBatchDual (fun z ↦ (halfSquaredLoss z : EReal)) A xₜ b η) Set.univ s →
        s = sStar) ∧
      L.1 *ᵥ (L.1ᵀ *ᵥ sStar.ofLp) = c.ofLp ∧
      TauCeti.proximalMap (miniBatchLoss (fun z ↦ (halfSquaredLoss z : EReal)) A b)
        ⟨η, hη.le⟩ xₜ = xStar ∧
      IsMinOn (fun x ↦ miniBatchLoss (fun z ↦ (halfSquaredLoss z : EReal)) A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) Set.univ xStar ∧
      (∀ y, IsMinOn (fun x ↦ miniBatchLoss (fun z ↦ (halfSquaredLoss z : EReal)) A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) Set.univ y → y = xStar) := by
  intro P c M hM L sStar xStar
  have heq (s : EuclideanSpace ℝ (Fin m)) := miniBatchDual_halfSquaredLoss_eq A xₜ b hm hη.le s
  have hmax_dual : IsMaxOn (miniBatchDual (fun z ↦ (halfSquaredLoss z : EReal)) A xₜ b η)
      Set.univ sStar := isMaxOn_univ_iff.2 fun s ↦ by
    rw [heq s, heq sStar, EReal.coe_le_coe_iff]
    exact isMaxOn_univ_iff.1 ((miniBatchHalfSquaredDual_isMaxOn_iff P hm c sStar).2 rfl) s
  have huniq_dual : ∀ s,
      IsMaxOn (miniBatchDual (fun z ↦ (halfSquaredLoss z : EReal)) A xₜ b η) Set.univ s →
        s = sStar := fun s hs ↦
    (miniBatchHalfSquaredDual_isMaxOn_iff P hm c s).1 <| isMaxOn_univ_iff.2 fun u ↦ by
      have hu := isMaxOn_univ_iff.1 hs u
      rwa [heq u, heq s, EReal.coe_le_coe_iff] at hu
  obtain ⟨hprox, hmin, huniq⟩ := proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual
    isProper_halfSquaredLoss convex_epigraph_halfSquaredLoss
    lowerSemicontinuous_halfSquaredLoss_ereal A xₜ b hm hη hmax_dual
  exact ⟨hmax_dual, huniq_dual, (cholesky_miniBatchHalfSquared_solve P hm c sStar).2.2.2.2 rfl,
    hprox, hmin, huniq⟩

end HalfSquaredClass

/-! ### Section 4.2.2: `Logistic` class -/

section LogisticClass

variable {m d : ℕ}

/-- The mini-batch dual box constraint set `[0, (m : ℝ)⁻¹]^m` in `EuclideanSpace ℝ (Fin m)`. -/
def miniBatchBox (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {s | ∀ i : Fin m, s i ∈ Set.Icc 0 (m : ℝ)⁻¹}

/-- Defining formula for `miniBatchBox`. -/
theorem miniBatchBox_def (m : ℕ) :
    miniBatchBox m = {s | ∀ i : Fin m, s i ∈ Set.Icc 0 (m : ℝ)⁻¹} := (rfl)

/-- Membership characterization for `miniBatchBox`. -/
@[simp] theorem mem_miniBatchBox (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    s ∈ miniBatchBox m ↔ ∀ i : Fin m, s i ∈ Set.Icc 0 (m : ℝ)⁻¹ := Iff.rfl

/-- `0` always belongs to `miniBatchBox m`. -/
theorem nonempty_miniBatchBox (m : ℕ) : (miniBatchBox m).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, inv_nonneg.2 (Nat.cast_nonneg m)⟩⟩

/-- `miniBatchBox m` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_miniBatchBox (m : ℕ) : IsCompact (miniBatchBox m) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have himg : miniBatchBox m = e '' Set.univ.pi (fun _ : Fin m ↦ Set.Icc 0 (m : ℝ)⁻¹) := by
    ext s
    exact ⟨fun hs ↦ ⟨s.ofLp, fun i _ ↦ hs i, rfl⟩,
      fun ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ fun i ↦ hu i trivial⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

/-- `miniBatchBox m` is convex. -/
theorem convex_miniBatchBox (m : ℕ) : Convex ℝ (miniBatchBox m) :=
  fun _ hs _ ht _ _ ha hb hab i ↦ convex_Icc 0 (m : ℝ)⁻¹ (hs i) (ht i) ha hb hab

private lemma miniBatchDual_eq_of_box_conjugate {h : ℝ → EReal} {hStarReal : ℝ → ℝ}
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin m)) [Decidable (s ∈ miniBatchBox m)]
    (hconj_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.fenchelConjugate (innerₗ ℝ) h u = (hStarReal u : EReal))
    (hconj_notMem : ∀ u ∉ Set.Icc (0 : ℝ) 1,
      TauCeti.fenchelConjugate (innerₗ ℝ) h u = ⊤)
    (hconj_ne_bot : ∀ u : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊥) :
    miniBatchDual h A xₜ b η s =
      if s ∈ miniBatchBox m then
        (miniBatchDualReal hStarReal (miniBatchP A η) (miniBatchC A xₜ b) s : EReal)
      else ⊥ := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  have hmem_iff (i : Fin m) : (m : ℝ) * s i ∈ Set.Icc (0 : ℝ) 1 ↔ s i ∈ Set.Icc 0 (m : ℝ)⁻¹ :=
    ⟨fun h ↦ ⟨nonneg_of_mul_nonneg_right h.1 hm_pos,
        calc s i = (m : ℝ)⁻¹ * ((m : ℝ) * s i) := (inv_mul_cancel_left₀ hm_pos.ne' (s i)).symm
          _ ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h.2 hc.le
          _ = (m : ℝ)⁻¹ := mul_one _⟩,
      fun h ↦ ⟨mul_nonneg hm_pos.le h.1,
        calc (m : ℝ) * s i ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h.2 hm_pos.le
          _ = 1 := mul_inv_cancel₀ hm_pos.ne'⟩⟩
  split_ifs with hs
  · exact miniBatchDual_eq_miniBatchDualReal A xₜ b hη s fun i ↦
      hconj_mem _ ((hmem_iff i).2 (hs i))
  · simp only [mem_miniBatchBox, not_forall] at hs
    obtain ⟨i₀, hi₀⟩ := hs
    have hsum_top : (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
        TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i)) = ⊤ :=
      ereal_sum_eq_top_of_exists_top (fun _ _ ↦ coe_pos_mul_ne_bot hc (hconj_ne_bot _))
        (Finset.mem_univ i₀)
        (by rw [hconj_notMem _ fun h ↦ hi₀ ((hmem_iff i₀).1 h), EReal.coe_mul_top_of_pos hc])
    rw [miniBatchDual_apply, hsum_top, EReal.sub_top]

/-- Real-valued dual objective on `miniBatchBox m` for the mini-batch `Logistic` class. -/
def miniBatchLogisticDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ +
    ∑ i : Fin m, (m : ℝ)⁻¹ * Real.binEntropy ((m : ℝ) * s i)

/-- Unapplied defining formula for `miniBatchLogisticDual`. -/
theorem miniBatchLogisticDual_def (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    miniBatchLogisticDual P c = fun s ↦
      -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ +
        ∑ i : Fin m, (m : ℝ)⁻¹ * Real.binEntropy ((m : ℝ) * s i) := (rfl)

/-- Pointwise evaluation formula for `miniBatchLogisticDual`. -/
@[simp] theorem miniBatchLogisticDual_apply (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) :
    miniBatchLogisticDual P c s =
      -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ +
        ∑ i : Fin m, (m : ℝ)⁻¹ * Real.binEntropy ((m : ℝ) * s i) := (rfl)

/-- Equivalence between `miniBatchDual` for `Real.softplus` and `miniBatchLogisticDual` inside
`miniBatchBox m`, taking value `⊥` outside `miniBatchBox m` (`0 < m`, `0 < η`). -/
theorem miniBatchDual_softplus_eq (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) (s : EuclideanSpace ℝ (Fin m)) [Decidable (s ∈ miniBatchBox m)] :
    miniBatchDual (fun z ↦ (Real.softplus z : EReal)) A xₜ b η s =
      if s ∈ miniBatchBox m then
        (miniBatchLogisticDual (miniBatchP A η) (miniBatchC A xₜ b) s : EReal)
      else ⊥ := by
  have hbox := miniBatchDual_eq_of_box_conjugate (h := fun z ↦ (Real.softplus z : EReal))
    (hStarReal := fun u ↦ -Real.binEntropy u) A xₜ b hm hη s
    (fun u hu ↦ by rw [fenchelConjugate_softplus, TauCeti.erealIndicator_of_mem hu, add_zero])
    (fun u hu ↦ by
      rw [fenchelConjugate_softplus, TauCeti.erealIndicator_of_notMem hu,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
    (fun u ↦ by
      rw [fenchelConjugate_softplus]
      exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩)
  convert hbox using 2
  simp [miniBatchLogisticDual_apply, miniBatchDualReal_apply, sub_eq_add_neg]

/-- Evaluation of `miniBatchDual` for `Real.softplus` inside `miniBatchBox m`. -/
theorem miniBatchDual_softplus_of_mem (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) {s : EuclideanSpace ℝ (Fin m)} (hs : s ∈ miniBatchBox m) :
    miniBatchDual (fun z ↦ (Real.softplus z : EReal)) A xₜ b η s =
      (miniBatchLogisticDual (miniBatchP A η) (miniBatchC A xₜ b) s : EReal) := by
  classical
  rw [miniBatchDual_softplus_eq A xₜ b hm hη s]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Evaluation of `miniBatchDual` for `Real.softplus` outside `miniBatchBox m`. -/
theorem miniBatchDual_softplus_of_notMem (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) {s : EuclideanSpace ℝ (Fin m)} (hs : s ∉ miniBatchBox m) :
    miniBatchDual (fun z ↦ (Real.softplus z : EReal)) A xₜ b η s = ⊥ := by
  classical
  rw [miniBatchDual_softplus_eq A xₜ b hm hη s]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- `miniBatchLogisticDual P c` is continuous on `miniBatchBox m`. -/
theorem continuousOn_miniBatchLogisticDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (miniBatchLogisticDual P c) (miniBatchBox m) := by
  have hP : Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦ P.toEuclideanLin s) :=
    P.toEuclideanLin.toContinuousLinearMap.continuous
  have hquad : Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦
      -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫) :=
    (continuous_const.mul (hP.norm.pow 2)).add (continuous_const.inner continuous_id)
  have hent : Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin m, (m : ℝ)⁻¹ * Real.binEntropy ((m : ℝ) * s i)) := by fun_prop
  rw [miniBatchLogisticDual_def]; exact (hquad.add hent).continuousOn

/-- For `0 < m`, `miniBatchLogisticDual P c` is strictly concave on `miniBatchBox m`. -/
theorem strictConcaveOn_miniBatchLogisticDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (hm : 0 < m) :
    StrictConcaveOn ℝ (miniBatchBox m) (miniBatchLogisticDual P c) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  have hent_strict : StrictConcaveOn ℝ (miniBatchBox m) (fun s ↦ ∑ i : Fin m, (m : ℝ)⁻¹ *
      (Real.negMulLog ((m : ℝ) * s i) + Real.negMulLog (1 - (m : ℝ) * s i))) := by
    refine ⟨convex_miniBatchBox m, fun s hs t ht hst a b ha hb hab ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, s i₀ ≠ t i₀ := by
      by_contra! hall; exact hst (by ext i; exact hall i)
    have hmem {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ miniBatchBox m) (i : Fin m) :
        (m : ℝ) * u i ∈ Set.Ici (0 : ℝ) ∧ 1 - (m : ℝ) * u i ∈ Set.Ici (0 : ℝ) :=
      ⟨mul_nonneg hm_pos.le (hu i).1, sub_nonneg.2 <|
        (mul_le_mul_of_nonneg_left (hu i).2 hm_pos.le).trans_eq (mul_inv_cancel₀ hm_pos.ne')⟩
    have hcomb1 (i : Fin m) :
        a * ((m : ℝ) * s i) + b * ((m : ℝ) * t i) = (m : ℝ) * (a • s + b • t) i := by simp; ring
    have hcomb2 (i : Fin m) :
        a * (1 - (m : ℝ) * s i) + b * (1 - (m : ℝ) * t i) = 1 - (m : ℝ) * (a • s + b • t) i := by
      simp; linear_combination hab
    have hterm_le (i : Fin m) :
        a * ((m : ℝ)⁻¹ * (Real.negMulLog ((m : ℝ) * s i) + Real.negMulLog (1 - (m : ℝ) * s i))) +
          b * ((m : ℝ)⁻¹ * (Real.negMulLog ((m : ℝ) * t i) +
            Real.negMulLog (1 - (m : ℝ) * t i)))
        ≤ (m : ℝ)⁻¹ * (Real.negMulLog ((m : ℝ) * (a • s + b • t) i) +
            Real.negMulLog (1 - (m : ℝ) * (a • s + b • t) i)) := by
      have h1 := Real.concaveOn_negMulLog.2 (hmem hs i).1 (hmem ht i).1 ha.le hb.le hab
      have h2 := Real.concaveOn_negMulLog.2 (hmem hs i).2 (hmem ht i).2 ha.le hb.le hab
      simp only [smul_eq_mul] at h1 h2; rw [hcomb1 i] at h1; rw [hcomb2 i] at h2
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc.le]
    have hterm_lt :
        a * ((m : ℝ)⁻¹ * (Real.negMulLog ((m : ℝ) * s i₀) +
            Real.negMulLog (1 - (m : ℝ) * s i₀))) +
          b * ((m : ℝ)⁻¹ * (Real.negMulLog ((m : ℝ) * t i₀) +
            Real.negMulLog (1 - (m : ℝ) * t i₀)))
        < (m : ℝ)⁻¹ * (Real.negMulLog ((m : ℝ) * (a • s + b • t) i₀) +
            Real.negMulLog (1 - (m : ℝ) * (a • s + b • t) i₀)) := by
      have h1 := Real.strictConcaveOn_negMulLog.2 (hmem hs i₀).1 (hmem ht i₀).1
        (fun h ↦ hi₀ (mul_left_cancel₀ hm_pos.ne' h)) ha hb hab
      have h2 := Real.concaveOn_negMulLog.2 (hmem hs i₀).2 (hmem ht i₀).2 ha.le hb.le hab
      simp only [smul_eq_mul] at h1 h2; rw [hcomb1 i₀] at h1; rw [hcomb2 i₀] at h2
      linarith [mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le h1 h2) hc]
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  have hadd := (quad_neg_norm_concaveOn P c (miniBatchBox m)
    (convex_miniBatchBox m)).add_strictConcaveOn hent_strict
  refine hadd.congr fun s _ ↦ ?_
  dsimp only [Pi.add_apply]
  rw [miniBatchLogisticDual_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Existence and uniqueness of the maximizer of `miniBatchLogisticDual P c` on `miniBatchBox m`
(`0 < m`). -/
theorem existsUnique_isMaxOn_miniBatchLogisticDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (hm : 0 < m) :
    ∃! sStar : EuclideanSpace ℝ (Fin m),
      sStar ∈ miniBatchBox m ∧ IsMaxOn (miniBatchLogisticDual P c) (miniBatchBox m) sStar := by
  obtain ⟨sStar, hsStar_mem, hsStar_max⟩ := (isCompact_miniBatchBox m).exists_isMaxOn
    (nonempty_miniBatchBox m) (continuousOn_miniBatchLogisticDual P c)
  refine ⟨sStar, ⟨hsStar_mem, hsStar_max⟩, fun s ⟨hs_mem, hs_max⟩ ↦ by_contra fun hne ↦ ?_⟩
  let mid := (1 / 2 : ℝ) • sStar + (1 / 2 : ℝ) • s
  have hmid_mem : mid ∈ miniBatchBox m :=
    (convex_miniBatchBox m) hsStar_mem hs_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConcaveOn_miniBatchLogisticDual P c hm).2 hsStar_mem hs_mem (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [isMaxOn_iff.1 hs_max sStar hsStar_mem, isMaxOn_iff.1 hsStar_max s hs_mem,
    isMaxOn_iff.1 hsStar_max mid hmid_mem]

private lemma logisticDual_perturb_gt (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (hm : 0 < m) {sStar : EuclideanSpace ℝ (Fin m)}
    (hs_mem : sStar ∈ miniBatchBox m) (i : Fin m) {dir : ℝ}
    (hbd : (dir = 1 ∧ sStar i = 0) ∨ (dir = -1 ∧ sStar i = (m : ℝ)⁻¹)) :
    ∃ s_t ∈ miniBatchBox m, miniBatchLogisticDual P c sStar < miniBatchLogisticDual P c s_t := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  have ht_map : Tendsto (fun t : ℝ ↦ (m : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ (m : ℝ) * t) (𝓝 0) (𝓝 ((m : ℝ) * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hm_pos ht
  have hneg_log : Tendsto (fun t : ℝ ↦ -Real.log ((m : ℝ) * t)) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht_map)
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  let slope : ℝ := dir * (c i - ⟪P.toEuclideanLin sStar, P.toEuclideanLin e⟫)
  have hcont : Tendsto (fun t : ℝ ↦ slope - (t / 2) * ‖P.toEuclideanLin e‖ ^ 2)
      (𝓝[>] 0) (𝓝 slope) := by
    have h : ContinuousAt (fun t : ℝ ↦ slope - (t / 2) * ‖P.toEuclideanLin e‖ ^ 2) 0 := by
      fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hev3 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < slope - (t / 2) * ‖P.toEuclideanLin e‖ ^ 2 - Real.log ((m : ℝ) * t) := by
    filter_upwards [(hcont.add_atTop hneg_log).eventually (eventually_gt_atTop 0)] with t ht
    linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < (m : ℝ)⁻¹ ∧
        0 < slope - (t / 2) * ‖P.toEuclideanLin e‖ ^ 2 - Real.log ((m : ℝ) * t) :=
    Filter.Eventually.and self_mem_nhdsWithin
      (Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hc)) hev3)
  obtain ⟨t, ht_pos, ht_lt, hslope⟩ := hev.exists
  let s_t := sStar + (dir * t) • e
  have hdir_sq : dir ^ 2 = 1 := by rcases hbd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hst_mem : s_t ∈ miniBatchBox m := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases hbd with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · simp [s_t, e, h0, ht_pos.le, ht_lt.le]
      · simp only [s_t, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
          smul_eq_mul, mul_one, h1]; exact ⟨by linarith, by linarith⟩
    · simpa [s_t, e, hj] using hs_mem j
  have hquad : -(1 / 2) * ‖P.toEuclideanLin s_t‖ ^ 2 + ⟪c, s_t⟫ -
      (-(1 / 2) * ‖P.toEuclideanLin sStar‖ ^ 2 + ⟪c, sStar⟫) =
      t * (slope - (t / 2) * ‖P.toEuclideanLin e‖ ^ 2) := by
    have hlin : P.toEuclideanLin s_t = P.toEuclideanLin sStar + (dir * t) • P.toEuclideanLin e := by
      simp [s_t, map_add, map_smul]
    have hcin : ⟪c, s_t⟫ - ⟪c, sStar⟫ = dir * t * c i := by
      rw [← inner_sub_right, show s_t - sStar = (dir * t) • e by simp [s_t],
        real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    rw [hlin, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, show (dir * t) ^ 2 = t ^ 2 by rw [mul_pow, hdir_sq, one_mul]]
    dsimp only [slope]; linarith
  have hent_i : -((m : ℝ)⁻¹ * ((m : ℝ) * s_t i * Real.log ((m : ℝ) * s_t i) +
        (1 - (m : ℝ) * s_t i) * Real.log (1 - (m : ℝ) * s_t i))) +
      ((m : ℝ)⁻¹ * ((m : ℝ) * sStar i * Real.log ((m : ℝ) * sStar i) +
        (1 - (m : ℝ) * sStar i) * Real.log (1 - (m : ℝ) * sStar i))) >
      -t * Real.log ((m : ℝ) * t) := by
    have hmt1 : (m : ℝ) * t < 1 :=
      (mul_lt_mul_of_pos_left ht_lt hm_pos).trans_eq (mul_inv_cancel₀ hm_pos.ne')
    have hneg : (1 - (m : ℝ) * t) * Real.log (1 - (m : ℝ) * t) < 0 :=
      Real.mul_log_neg (sub_pos.2 hmt1) (sub_lt_self 1 (mul_pos hm_pos ht_pos))
    have hcancel : (m : ℝ)⁻¹ * ((m : ℝ) * t * Real.log ((m : ℝ) * t)) =
        t * Real.log ((m : ℝ) * t) := by field_simp [hm_pos.ne']
    rcases hbd with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
    · have hs_ti : s_t i = t := by simp [s_t, e, h0]
      rw [hs_ti, h0]
      simp only [mul_zero, sub_zero, Real.log_zero, Real.log_one, add_zero]
      nlinarith [mul_neg_of_pos_of_neg hc hneg]
    · have hms_eq : (m : ℝ) * sStar i = 1 := by rw [h1]; exact mul_inv_cancel₀ hm_pos.ne'
      have hmst_eq : (m : ℝ) * s_t i = 1 - (m : ℝ) * t := by
        simp only [s_t, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
          smul_eq_mul, mul_one, mul_add]; nlinarith [hms_eq]
      have hmst_sub : 1 - (m : ℝ) * s_t i = (m : ℝ) * t := by rw [hmst_eq]; ring
      rw [hmst_sub, hms_eq, hmst_eq]
      simp only [sub_self, Real.log_one, Real.log_zero, mul_zero, add_zero]
      nlinarith [mul_neg_of_pos_of_neg hc hneg]
  have herase :
      (∑ j ∈ Finset.univ.erase i, (m : ℝ)⁻¹ *
        ((m : ℝ) * s_t j * Real.log ((m : ℝ) * s_t j) +
          (1 - (m : ℝ) * s_t j) * Real.log (1 - (m : ℝ) * s_t j))) =
      ∑ j ∈ Finset.univ.erase i, (m : ℝ)⁻¹ *
        ((m : ℝ) * sStar j * Real.log ((m : ℝ) * sStar j) +
          (1 - (m : ℝ) * sStar j) * Real.log (1 - (m : ℝ) * sStar j)) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [s_t, e, Finset.ne_of_mem_erase hj]
  refine ⟨s_t, hst_mem, ?_⟩
  have hbin (u : ℝ) : Real.binEntropy u = -(u * Real.log u + (1 - u) * Real.log (1 - u)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_eq_neg]; ring
  simp only [miniBatchLogisticDual_apply, hbin, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [herase]; nlinarith [mul_pos ht_pos hslope]

/-- Any maximizer `sStar ∈ miniBatchBox m` of `miniBatchLogisticDual P c` lies strictly in the
interior `(0, (m : ℝ)⁻¹)^m` (`0 < m`), proved via 1D boundary perturbation and
`Real.tendsto_log_nhdsGT_zero`. -/
theorem mem_Ioo_of_isMaxOn_miniBatchLogisticDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (hm : 0 < m) {sStar : EuclideanSpace ℝ (Fin m)}
    (hs_mem : sStar ∈ miniBatchBox m)
    (hs_max : IsMaxOn (miniBatchLogisticDual P c) (miniBatchBox m) sStar) :
    ∀ i : Fin m, sStar i ∈ Set.Ioo 0 (m : ℝ)⁻¹ := fun i ↦ by
  refine ⟨lt_of_le_of_ne (hs_mem i).1 fun h0 ↦ ?_, lt_of_le_of_ne (hs_mem i).2 fun h1 ↦ ?_⟩
  · obtain ⟨s_t, hst_mem, hlt⟩ :=
      logisticDual_perturb_gt P c hm hs_mem i (Or.inl ⟨rfl, h0.symm⟩)
    exact absurd (isMaxOn_iff.1 hs_max s_t hst_mem) (not_le_of_gt hlt)
  · obtain ⟨s_t, hst_mem, hlt⟩ :=
      logisticDual_perturb_gt P c hm hs_mem i (Or.inr ⟨rfl, h1⟩)
    exact absurd (isMaxOn_iff.1 hs_max s_t hst_mem) (not_le_of_gt hlt)

/-- End-to-end `Logistic` mini-batch dual existence, uniqueness, strict interiority, and primal
proximal recovery (`0 < m`, `0 < η`). -/
theorem logistic_miniBatch_recovery (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) :
    ∃! sStar : EuclideanSpace ℝ (Fin m),
      sStar ∈ miniBatchBox m ∧
      (∀ i : Fin m, sStar i ∈ Set.Ioo 0 (m : ℝ)⁻¹) ∧
      IsMaxOn (miniBatchDual (fun z ↦ (Real.softplus z : EReal)) A xₜ b η) Set.univ sStar ∧
      TauCeti.proximalMap (miniBatchLoss (fun z ↦ (Real.softplus z : EReal)) A b)
        ⟨η, hη.le⟩ xₜ = xₜ - η • Aᵀ.toEuclideanLin sStar ∧
      IsMinOn (fun x ↦ miniBatchLoss (fun z ↦ (Real.softplus z : EReal)) A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))
        Set.univ (xₜ - η • Aᵀ.toEuclideanLin sStar) ∧
      (∀ y, IsMinOn (fun x ↦ miniBatchLoss (fun z ↦ (Real.softplus z : EReal)) A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))
        Set.univ y → y = xₜ - η • Aᵀ.toEuclideanLin sStar) := by
  obtain ⟨sStar, ⟨hs_mem, hs_max_real⟩, hs_uniq⟩ :=
    existsUnique_isMaxOn_miniBatchLogisticDual (miniBatchP A η) (miniBatchC A xₜ b) hm
  have hs_ioo := mem_Ioo_of_isMaxOn_miniBatchLogisticDual
    (miniBatchP A η) (miniBatchC A xₜ b) hm hs_mem hs_max_real
  have hs_max_dual :
      IsMaxOn (miniBatchDual (fun z ↦ (Real.softplus z : EReal)) A xₜ b η) Set.univ sStar := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    by_cases hs : s ∈ miniBatchBox m
    · rw [miniBatchDual_softplus_of_mem A xₜ b hm hη hs,
        miniBatchDual_softplus_of_mem A xₜ b hm hη hs_mem, EReal.coe_le_coe_iff]
      exact isMaxOn_iff.1 hs_max_real s hs
    · rw [miniBatchDual_softplus_of_notMem A xₜ b hm hη hs]; exact bot_le
  obtain ⟨hprox, hmin, huniq⟩ := proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual
    isProper_softplus convex_epigraph_softplus lowerSemicontinuous_softplus_ereal
    A xₜ b hm hη hs_max_dual
  refine ⟨sStar, ⟨hs_mem, hs_ioo, hs_max_dual, hprox, hmin, huniq⟩, ?_⟩
  rintro s' ⟨hs'_mem, _, hs'_max, _, _, _⟩
  refine hs_uniq s' ⟨hs'_mem, isMaxOn_iff.2 fun s hs ↦ ?_⟩
  have hle := isMaxOn_univ_iff.1 hs'_max s
  rwa [miniBatchDual_softplus_of_mem A xₜ b hm hη hs,
    miniBatchDual_softplus_of_mem A xₜ b hm hη hs'_mem, EReal.coe_le_coe_iff] at hle

end LogisticClass

/-! ### Section 4.2.3: `Hinge` class and missing-minus-sign counterexample -/

section HingeClass

variable {m d : ℕ}

/-- Real-valued dual objective on `miniBatchBox m` for the mini-batch `Hinge` class:
`s ↦ -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫`. -/
def miniBatchHingeDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫

/-- Unapplied defining formula for `miniBatchHingeDual`. -/
theorem miniBatchHingeDual_def (P : Matrix (Fin d) (Fin m) ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    miniBatchHingeDual P c = fun s ↦ -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ := (rfl)

/-- Pointwise evaluation formula for `miniBatchHingeDual`. -/
@[simp] theorem miniBatchHingeDual_apply (P : Matrix (Fin d) (Fin m) ℝ)
    (c s : EuclideanSpace ℝ (Fin m)) :
    miniBatchHingeDual P c s = -(1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫ := (rfl)

/-- Equivalence between `miniBatchDual` for `Real.relu` and `miniBatchHingeDual` inside
`miniBatchBox m`, taking value `⊥` outside `miniBatchBox m` (`0 < m`, `0 < η`). -/
theorem miniBatchDual_relu_eq (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) (s : EuclideanSpace ℝ (Fin m)) [Decidable (s ∈ miniBatchBox m)] :
    miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η s =
      if s ∈ miniBatchBox m then
        (miniBatchHingeDual (miniBatchP A η) (miniBatchC A xₜ b) s : EReal)
      else ⊥ := by
  have hbox := miniBatchDual_eq_of_box_conjugate (h := fun z ↦ (Real.relu z : EReal))
    (hStarReal := fun _ ↦ 0) A xₜ b hm hη s
    (fun u hu ↦ by rw [fenchelConjugate_relu, TauCeti.erealIndicator_of_mem hu]; rfl)
    (fun u hu ↦ by rw [fenchelConjugate_relu, TauCeti.erealIndicator_of_notMem hu])
    (fun u ↦ by rw [fenchelConjugate_relu]; exact TauCeti.erealIndicator_ne_bot _ _)
  simpa [miniBatchHingeDual_apply, miniBatchDualReal_apply] using hbox

/-- Evaluation of `miniBatchDual` for `Real.relu` inside `miniBatchBox m`. -/
theorem miniBatchDual_relu_of_mem (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) {s : EuclideanSpace ℝ (Fin m)} (hs : s ∈ miniBatchBox m) :
    miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η s =
      (miniBatchHingeDual (miniBatchP A η) (miniBatchC A xₜ b) s : EReal) := by
  classical
  rw [miniBatchDual_relu_eq A xₜ b hm hη s]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Evaluation of `miniBatchDual` for `Real.relu` outside `miniBatchBox m`. -/
theorem miniBatchDual_relu_of_notMem (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) {s : EuclideanSpace ℝ (Fin m)} (hs : s ∉ miniBatchBox m) :
    miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η s = ⊥ := by
  classical
  rw [miniBatchDual_relu_eq A xₜ b hm hη s]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- `miniBatchHingeDual P c` is continuous on `miniBatchBox m`. -/
theorem continuousOn_miniBatchHingeDual (P : Matrix (Fin d) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (miniBatchHingeDual P c) (miniBatchBox m) := by
  have hP : Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦ P.toEuclideanLin s) :=
    P.toEuclideanLin.toContinuousLinearMap.continuous
  rw [miniBatchHingeDual_def]
  exact ((continuous_const.mul (hP.norm.pow 2)).add
    (continuous_const.inner continuous_id)).continuousOn

/-- Global maximization of `miniBatchDual` for `Real.relu` is equivalent to constrained
maximization of `miniBatchHingeDual` on `miniBatchBox m` (`0 < m`, `0 < η`). -/
theorem isMaxOn_miniBatchDual_relu_iff (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η) Set.univ sStar ↔
      sStar ∈ miniBatchBox m ∧
        IsMaxOn (miniBatchHingeDual (miniBatchP A η) (miniBatchC A xₜ b))
          (miniBatchBox m) sStar := by
  constructor
  · intro hmax
    have hs_mem : sStar ∈ miniBatchBox m := by
      by_contra hnot
      have h0 := isMaxOn_univ_iff.1 hmax 0
      have h0m : (0 : EuclideanSpace ℝ (Fin m)) ∈ miniBatchBox m :=
        fun _ ↦ ⟨le_rfl, inv_nonneg.2 (Nat.cast_nonneg m)⟩
      rw [miniBatchDual_relu_of_mem A xₜ b hm hη h0m,
        miniBatchDual_relu_of_notMem A xₜ b hm hη hnot] at h0
      simp only [miniBatchHingeDual_apply, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, inner_zero_right, add_zero] at h0
      exact not_le_of_gt (EReal.bot_lt_coe 0) h0
    refine ⟨hs_mem, isMaxOn_iff.2 fun s hs ↦ ?_⟩
    have hle := isMaxOn_univ_iff.1 hmax s
    rwa [miniBatchDual_relu_of_mem A xₜ b hm hη hs,
      miniBatchDual_relu_of_mem A xₜ b hm hη hs_mem, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hs_mem, hs_max⟩
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    by_cases hs : s ∈ miniBatchBox m
    · rw [miniBatchDual_relu_of_mem A xₜ b hm hη hs,
        miniBatchDual_relu_of_mem A xₜ b hm hη hs_mem, EReal.coe_le_coe_iff]
      exact isMaxOn_iff.1 hs_max s hs
    · rw [miniBatchDual_relu_of_notMem A xₜ b hm hη hs]; exact bot_le

/-- End-to-end `Hinge` mini-batch dual attainment on `miniBatchBox m` and unique primal proximal
recovery (`0 < m`, `0 < η`). -/
theorem hinge_miniBatch_attainment_and_recovery (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) {η : ℝ}
    (hm : 0 < m) (hη : 0 < η) :
    (∀ sStar : EuclideanSpace ℝ (Fin m),
      IsMaxOn (miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η) Set.univ sStar ↔
        sStar ∈ miniBatchBox m ∧
          IsMaxOn (miniBatchHingeDual (miniBatchP A η) (miniBatchC A xₜ b))
            (miniBatchBox m) sStar) ∧
    ∃ sStar ∈ miniBatchBox m,
      IsMaxOn (miniBatchHingeDual (miniBatchP A η) (miniBatchC A xₜ b)) (miniBatchBox m) sStar ∧
      IsMaxOn (miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η) Set.univ sStar ∧
      TauCeti.proximalMap (miniBatchLoss (fun z ↦ (Real.relu z : EReal)) A b) ⟨η, hη.le⟩ xₜ =
        xₜ - η • Aᵀ.toEuclideanLin sStar ∧
      IsMinOn (fun x ↦ miniBatchLoss (fun z ↦ (Real.relu z : EReal)) A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))
        Set.univ (xₜ - η • Aᵀ.toEuclideanLin sStar) ∧
      (∀ y, IsMinOn (fun x ↦ miniBatchLoss (fun z ↦ (Real.relu z : EReal)) A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))
        Set.univ y → y = xₜ - η • Aᵀ.toEuclideanLin sStar) := by
  obtain ⟨sStar, hs_mem, hs_max_real⟩ := (isCompact_miniBatchBox m).exists_isMaxOn
    (nonempty_miniBatchBox m) (continuousOn_miniBatchHingeDual (miniBatchP A η) (miniBatchC A xₜ b))
  have hs_max_dual :
      IsMaxOn (miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η) Set.univ sStar :=
    (isMaxOn_miniBatchDual_relu_iff A xₜ b hm hη sStar).2 ⟨hs_mem, hs_max_real⟩
  obtain ⟨hprox, hmin, huniq⟩ := proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual
    isProper_relu convex_epigraph_relu lowerSemicontinuous_relu_ereal
    A xₜ b hm hη hs_max_dual
  exact ⟨isMaxOn_miniBatchDual_relu_iff A xₜ b hm hη, sStar, hs_mem, hs_max_real,
    hs_max_dual, hprox, hmin, huniq⟩

/-- Genuine `1 × 1` counterexample (`A = 1`, `b = 0`, `xₜ = 0`, `η = 1`) showing that the
compiled `proxpt.tex:970` `Hinge` display `q_lit s = +(1 / 2) * ‖P s‖ ^ 2 + ⟪c, s⟫` missing the
leading minus sign is strictly maximized over `miniBatchBox 1` at `s = WithLp.toLp 2 ![1]`
(yielding primal step `-1`), whereas `miniBatchHingeDual` has unique maximizer `0`, `0` does not
maximize `q_lit`, and `TauCeti.proximalMap` equals `0 ≠ WithLp.toLp 2 ![-1]`. -/
theorem exists_miniBatchHinge_missing_minus_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let xₜ : EuclideanSpace ℝ (Fin 1) := 0
    let η : ℝ := 1
    let P := miniBatchP A η
    let c := miniBatchC A xₜ b
    let q_lit : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun s ↦ (1 / 2) * ‖P.toEuclideanLin s‖ ^ 2 + ⟪c, s⟫
    let s_lit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    P = 1 ∧ c = 0 ∧ s_lit ∈ miniBatchBox 1 ∧ IsMaxOn q_lit (miniBatchBox 1) s_lit ∧
      (∀ s ∈ miniBatchBox 1, s ≠ s_lit → q_lit s < q_lit s_lit) ∧
      xₜ - η • Aᵀ.toEuclideanLin s_lit = WithLp.toLp 2 ![-1] ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ miniBatchBox 1 ∧
      IsMaxOn (miniBatchHingeDual P c) (miniBatchBox 1) 0 ∧
      (∀ s ∈ miniBatchBox 1, IsMaxOn (miniBatchHingeDual P c) (miniBatchBox 1) s → s = 0) ∧
      ¬ IsMaxOn q_lit (miniBatchBox 1) 0 ∧
      TauCeti.proximalMap (miniBatchLoss (fun z ↦ (Real.relu z : EReal)) A b)
        ⟨η, zero_le_one⟩ xₜ = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ≠ WithLp.toLp 2 ![-1] := by
  intro A b xₜ η P c q_lit s_lit
  have hP : P = 1 := by simp [P, A, η]
  have hc : c = 0 := by simp [c, xₜ, b]
  have hnorm1 (s : EuclideanSpace ℝ (Fin 1)) : ‖s‖ ^ 2 = (s 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hq_val (s : EuclideanSpace ℝ (Fin 1)) : q_lit s = (1 / 2) * (s 0) ^ 2 := by
    simp [q_lit, hP, hc, hnorm1]
  have hhinge_val (s : EuclideanSpace ℝ (Fin 1)) :
      miniBatchHingeDual P c s = -(1 / 2) * (s 0) ^ 2 := by
    simp [miniBatchHingeDual_apply, hP, hc, hnorm1]
  have hs_lit_mem : s_lit ∈ miniBatchBox 1 := fun i ↦ by fin_cases i; simp [s_lit]
  have hs_lit0 : s_lit 0 = 1 := rfl
  have h00 : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := rfl
  have hq_max : IsMaxOn q_lit (miniBatchBox 1) s_lit := isMaxOn_iff.2 fun s hs ↦ by
    rw [hq_val, hq_val, hs_lit0]; have hs0 := hs 0
    simp only [Nat.cast_one, inv_one, Set.mem_Icc] at hs0; nlinarith [hs0.1, hs0.2]
  have hq_strict : ∀ s ∈ miniBatchBox 1, s ≠ s_lit → q_lit s < q_lit s_lit := fun s hs hne ↦ by
    rw [hq_val, hq_val, hs_lit0]; have hs0 := hs 0
    simp only [Nat.cast_one, inv_one, Set.mem_Icc] at hs0
    have hlt1 : s 0 < 1 := lt_of_le_of_ne hs0.2 fun he ↦ hne (by ext i; fin_cases i; exact he)
    nlinarith [hs0.1, hlt1]
  have hx_lit : xₜ - η • Aᵀ.toEuclideanLin s_lit = WithLp.toLp 2 ![-1] := by
    ext i; fin_cases i; simp [xₜ, η, A, s_lit]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ miniBatchBox 1 := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hh_max0 : IsMaxOn (miniBatchHingeDual P c) (miniBatchBox 1) 0 := isMaxOn_iff.2 fun s _ ↦ by
    rw [hhinge_val, hhinge_val, h00]; nlinarith [sq_nonneg (s 0)]
  have hh_uniq0 : ∀ s ∈ miniBatchBox 1,
      IsMaxOn (miniBatchHingeDual P c) (miniBatchBox 1) s → s = 0 := fun s _ hmax ↦ by
    have hle := isMaxOn_iff.1 hmax 0 h0_mem
    rw [hhinge_val, hhinge_val] at hle
    have hsq0 : (s 0) ^ 2 = 0 := le_antisymm (by simp at hle; linarith) (sq_nonneg _)
    ext i; fin_cases i; exact sq_eq_zero_iff.1 hsq0
  have hq_not0 : ¬ IsMaxOn q_lit (miniBatchBox 1) 0 := fun hmax ↦ by
    have hle := isMaxOn_iff.1 hmax s_lit hs_lit_mem
    rw [hq_val, hq_val, hs_lit0, h00] at hle; norm_num at hle
  have hdual_max0 : IsMaxOn (miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η) Set.univ 0 :=
    (isMaxOn_miniBatchDual_relu_iff A xₜ b Nat.one_pos zero_lt_one 0).2 ⟨h0_mem, hh_max0⟩
  have hprox0 : TauCeti.proximalMap (miniBatchLoss (fun z ↦ (Real.relu z : EReal)) A b)
      ⟨η, zero_le_one⟩ xₜ = 0 := by
    have hrec := (proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual isProper_relu
      convex_epigraph_relu lowerSemicontinuous_relu_ereal A xₜ b Nat.one_pos
      zero_lt_one hdual_max0).1
    rwa [map_zero, smul_zero, sub_zero] at hrec
  have hne01 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ WithLp.toLp 2 ![-1] := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h; simp at h0
  exact ⟨hP, hc, hs_lit_mem, hq_max, hq_strict, hx_lit, h0_mem, hh_max0, hh_uniq0, hq_not0,
    hprox0, hne01⟩

end HingeClass

/-! ### Joint two-dimensional non-vacuity witness across all three classes -/

section NonVacuityWitness

/-- Simultaneous non-degenerate `2 × 2` (`m = 2, d = 2`) joint witness verifying `HalfSquared`
Cholesky SPD recovery, `Logistic` unique strict-interior recovery, and `Hinge` box-constrained
recovery with nonzero dual and primal solutions across all three classes. -/
theorem nonvacuity_miniBatch_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let xₜ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let η : ℝ := 1
    let P := miniBatchP A η
    let c := miniBatchC A xₜ b
    let M := Pᵀ * P + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let hM := posDef_transpose_mul_add_nat_smul_one P (by norm_num)
    let L := TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.1 hM.isHermitian⟩, hM⟩
    let sSq := M⁻¹.toEuclideanLin c
    let xSq := xₜ - η • Aᵀ.toEuclideanLin sSq
    (0 < (2 : ℕ) ∧ 0 < η) ∧
      (L.1 * L.1ᵀ = M ∧ IsUnit L.1 ∧ IsUnit L.1ᵀ ∧
        L.1 *ᵥ (L.1ᵀ *ᵥ sSq.ofLp) = c.ofLp ∧ sSq ≠ 0 ∧ xSq ≠ 0 ∧
        IsMaxOn (miniBatchDual (fun z ↦ (halfSquaredLoss z : EReal)) A xₜ b η) Set.univ sSq ∧
        TauCeti.proximalMap (miniBatchLoss (fun z ↦ (halfSquaredLoss z : EReal)) A b)
          ⟨η, zero_le_one⟩ xₜ = xSq) ∧
      (∃! sLog : EuclideanSpace ℝ (Fin 2),
        sLog ∈ miniBatchBox 2 ∧ (∀ i : Fin 2, sLog i ∈ Set.Ioo 0 (2 : ℝ)⁻¹) ∧
        sLog ≠ 0 ∧ xₜ - η • Aᵀ.toEuclideanLin sLog ≠ 0 ∧
        IsMaxOn (miniBatchDual (fun z ↦ (Real.softplus z : EReal)) A xₜ b η) Set.univ sLog ∧
        TauCeti.proximalMap (miniBatchLoss (fun z ↦ (Real.softplus z : EReal)) A b)
          ⟨η, zero_le_one⟩ xₜ = xₜ - η • Aᵀ.toEuclideanLin sLog) ∧
      (∃ sHinge ∈ miniBatchBox 2,
        sHinge ≠ 0 ∧ xₜ - η • Aᵀ.toEuclideanLin sHinge ≠ 0 ∧
        IsMaxOn (miniBatchHingeDual P c) (miniBatchBox 2) sHinge ∧
        IsMaxOn (miniBatchDual (fun z ↦ (Real.relu z : EReal)) A xₜ b η) Set.univ sHinge ∧
        TauCeti.proximalMap (miniBatchLoss (fun z ↦ (Real.relu z : EReal)) A b)
          ⟨η, zero_le_one⟩ xₜ = xₜ - η • Aᵀ.toEuclideanLin sHinge) := by
  intro A xₜ b η P c M hM L sSq xSq
  have hm2 : 0 < (2 : ℕ) := by norm_num
  have hη1 : 0 < η := by norm_num [η]
  have hc0 : c 0 = 6 := by simp [c, A, xₜ, b, Matrix.toLpLin_apply]; norm_num
  have hc1 : c 1 = 4 := by simp [c, A, xₜ, b, Matrix.toLpLin_apply]; norm_num
  have hP_eq : P = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [P, A, η]
  have hM_mulVec : M *ᵥ sSq.ofLp = c.ofLp := by
    have hsolve := (cholesky_miniBatchHalfSquared_solve P hm2 c sSq).2.2.2.2 rfl
    rwa [Matrix.mulVec_mulVec, (cholesky_miniBatchHalfSquared_solve P hm2 c sSq).1] at hsolve
  have hsSq_ne : sSq ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : Fin 2 → ℝ ↦ u 0) hM_mulVec
    rw [h0] at h1; simp at h1; linarith [hc0]
  have hAT (s : EuclideanSpace ℝ (Fin 2)) :
      Aᵀ.toEuclideanLin s 0 = 2 * s 0 + s 1 ∧ Aᵀ.toEuclideanLin s 1 = s 0 + 2 * s 1 := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]
    refine ⟨?_, ?_⟩ <;> simp [A]
  have hxSq_ne : xSq ≠ 0 := fun h0 ↦ by
    have hAx : Aᵀ.toEuclideanLin sSq = xₜ := (sub_eq_zero.1 (by simpa [xSq, η] using h0)).symm
    have he0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hAx
    have he1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hAx
    have hx0 : xₜ 0 = 2 := rfl; have hx1 : xₜ 1 = 1 := rfl
    rw [(hAT sSq).1, hx0] at he0; rw [(hAT sSq).2, hx1] at he1
    have hM_entries : M 0 0 = 7 ∧ M 0 1 = 4 := by
      simp only [M, hP_eq, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul,
        Matrix.transpose_apply]
      refine ⟨?_, ?_⟩ <;> simp [A] <;> norm_num
    have hMs0 := congrArg (fun u : Fin 2 → ℝ ↦ u 0) hM_mulVec
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_entries.1, hM_entries.2] at hMs0
    change 7 * sSq 0 + 4 * sSq 1 = c 0 at hMs0; linarith [hc0]
  have hx_ne_of_box {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ miniBatchBox 2) :
      xₜ - η • Aᵀ.toEuclideanLin s ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    have hx0 : xₜ 0 = 2 := rfl
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, η, one_mul, PiLp.zero_apply,
      hx0, (hAT s).1] at hc
    linarith [(hs 0).2, (hs 1).2]
  have hsq_chol := cholesky_miniBatchHalfSquared_solve P hm2 c sSq
  have hsq_rec := halfSquared_miniBatch_cholesky_recovery A xₜ b hm2 hη1
  obtain ⟨sLog, ⟨hsLog_mem, hsLog_ioo, hsLog_max, hsLog_prox, _, _⟩, hsLog_uniq⟩ :=
    logistic_miniBatch_recovery A xₜ b hm2 hη1
  have hsLog_ne : sLog ≠ 0 := fun h0 ↦ by
    have hlt := (hsLog_ioo 0).1; rw [h0] at hlt; simp at hlt
  obtain ⟨_, sHinge, hsHinge_mem, hsHinge_max_real, hsHinge_max_dual, hsHinge_prox, _, _⟩ :=
    hinge_miniBatch_attainment_and_recovery A xₜ b hm2 hη1
  have hsHinge_ne : sHinge ≠ 0 := fun h0 ↦ by
    let sTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2⁻¹, 0]
    have hsTest_mem : sTest ∈ miniBatchBox 2 := fun i ↦ by fin_cases i <;> simp [sTest]
    have hle := isMaxOn_iff.1 hsHinge_max_real sTest hsTest_mem
    have h0v : miniBatchHingeDual P c sHinge = 0 := by simp [h0, miniBatchHingeDual_apply]
    have hst0 : sTest 0 = 2⁻¹ := rfl; have hst1 : sTest 1 = 0 := rfl
    have hp0 : (P.toEuclideanLin sTest) 0 = 1 := by
      rw [hP_eq]; change Aᵀ.toEuclideanLin sTest 0 = 1
      rw [(hAT sTest).1, hst0, hst1]; norm_num
    have hp1 : (P.toEuclideanLin sTest) 1 = 1 / 2 := by
      rw [hP_eq]; change Aᵀ.toEuclideanLin sTest 1 = 1 / 2
      rw [(hAT sTest).2, hst0, hst1]; norm_num
    have htv : miniBatchHingeDual P c sTest = 19 / 8 := by
      rw [miniBatchHingeDual_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hp0, hp1,
        PiLp.inner_apply, Fin.sum_univ_two, hst0, hst1, hc0, hc1]; norm_num
    linarith
  refine ⟨⟨hm2, hη1⟩,
    ⟨hsq_chol.1, hsq_chol.2.1, hsq_chol.2.2.1, hsq_rec.2.2.1, hsSq_ne, hxSq_ne, hsq_rec.1,
      hsq_rec.2.2.2.1⟩,
    ⟨sLog, ⟨hsLog_mem, hsLog_ioo, hsLog_ne, hx_ne_of_box hsLog_mem, hsLog_max, hsLog_prox⟩,
      fun s' ⟨hs'_mem, hs'_ioo, _, _, hs'_max, hs'_prox⟩ ↦
        let hrec := proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual isProper_softplus
          convex_epigraph_softplus lowerSemicontinuous_softplus_ereal A xₜ b hm2 hη1
          hs'_max
        hsLog_uniq s' ⟨hs'_mem, hs'_ioo, hs'_max, hs'_prox, hrec.2.1, hrec.2.2⟩⟩,
    ⟨sHinge, hsHinge_mem, hsHinge_ne, hx_ne_of_box hsHinge_mem, hsHinge_max_real,
      hsHinge_max_dual, hsHinge_prox⟩⟩

end NonVacuityWitness

end Papers.arxiv_2205_01457

end

end
