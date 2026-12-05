module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander N. Pchelintsev, "On a
   High-Precision Method for Studying Attractors of Dynamical Systems and Systems of Explosive
   Type", arXiv:2206.08195, https://arxiv.org/abs/2206.08195, DOI:
   https://doi.org/10.3390/math10081207. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "On a High-Precision Method for Studying Attractors of
Dynamical Systems and Systems of Explosive Type", arXiv:2206.08195 (v1),
https://arxiv.org/abs/2206.08195, https://doi.org/10.3390/math10081207.
Original paper copyright (c) 2022 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Quadratic, Explosive, and Piecewise-Smooth Dynamical Systems

Core mathematical definitions and canonical vector-field APIs for Alexander N. Pchelintsev,
"On a High-Precision Method for Studying Attractors of Dynamical Systems and Systems of Explosive
Type" (`arXiv:2206.08195v1`), formalized on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Papers.arxiv_2206_08195.QuadraticODE`: autonomous quadratic ODE `X' = B₀ + B₁ X + φ(X)` on
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2206_08195.QuadraticODE.phi`, `Papers.arxiv_2206_08195.QuadraticODE.eval`,
  `Papers.arxiv_2206_08195.QuadraticODE.eval_coord_sum`: quadratic nonlinearity
  `φ_p(X) = ⟪Q_p X, X⟫_ℝ` and full vector field, with norm bounds and regularity
  (`analyticAt_eval`, `contDiff_eval`).
- `Papers.arxiv_2206_08195.QuadraticODE.mu`: quadratic coefficient norm bound
  `n * max_p ‖Q_p‖`.
- `Papers.arxiv_2206_08195.IsQuadraticODESolOn`,
  `Papers.arxiv_2206_08195.IsQuadraticODESolAt`,
  `Papers.arxiv_2206_08195.HasVerticalAsymptoteAt`,
  `Papers.arxiv_2206_08195.HasFiniteBlowUpTime`:
  ODE solution and finite-time vertical asymptote predicates.
- `Papers.arxiv_2206_08195.vec1`, `Papers.arxiv_2206_08195.vec3`,
  `Papers.arxiv_2206_08195.lorenzODE`:
  1D/3D Euclidean coordinate constructors and the Lorenz system,
  symmetry, equilibria, and divergence trace.
- `Papers.arxiv_2206_08195.tanExplosionODE`,
  `Papers.arxiv_2206_08195.populationExplosionODE`: the scalar explosive test equations
  `x₁' = 1 + x₁²` and `x₁' = k x₁²`.
- `Papers.arxiv_2206_08195.gotthansPetrzelaGenField`,
  `Papers.arxiv_2206_08195.gotthansPetrzelaODE`:
  the 3D Gotthans–Petržela family and quadratic specialization.
- `Papers.arxiv_2206_08195.ChuaParams`, `Papers.arxiv_2206_08195.chuaPhi`,
  `Papers.arxiv_2206_08195.chuaField`, `Papers.arxiv_2206_08195.chuaOuterB1`,
  `Papers.arxiv_2206_08195.chuaLeftODE`, `Papers.arxiv_2206_08195.chuaMiddleODE`,
  `chuaRightODE`: the piecewise-linear Chua circuit and its three affine quadratic-ODE pieces.

## Source correspondence

- Section 1: `QuadraticODE`, `lorenzODE`,
  `tanExplosionODE`.
- Section 4: `populationExplosionODE`,
  `gotthansPetrzelaGenField`, `gotthansPetrzelaODE`, `HasVerticalAsymptoteAt`.
- Section 5: `ChuaParams`, `chuaPhi`, `chuaField`,
  `chuaLeftODE`, `chuaMiddleODE`, `chuaRightODE`.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2206_08195

/-! ### 1. General Quadratic Autonomous ODEs on `EuclideanSpace ℝ (Fin n)` -/

/-- Autonomous dynamical system with quadratic nonlinearities `X' = B₀ + B₁ X + φ(X)` on
`EuclideanSpace ℝ (Fin n)`, where `φ_p(X) = ⟪Q_p X, X⟫_ℝ`. -/
@[ext]
structure QuadraticODE (n : ℕ) where
  /-- Constant forcing vector `B₀ ∈ ℝⁿ`. -/
  b0 : EuclideanSpace ℝ (Fin n)
  /-- Linear coefficient matrix `B₁ ∈ ℝ^{n × n}`. -/
  b1 : Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic form matrices `Q_p ∈ ℝ^{n × n}` for `p : Fin n`. -/
  q : Fin n → Matrix (Fin n) (Fin n) ℝ

section QuadraticAPI

variable {n : ℕ}

/-- Quadratic nonlinearity `φ(X)` with components `φ_p(X) = ⟪Q_p X, X⟫_ℝ`. -/
def QuadraticODE.phi (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun p : Fin n ↦ ⟪(S.q p).toEuclideanLin x, x⟫_ℝ)

/-- Defining formula for `QuadraticODE.phi`. -/
theorem QuadraticODE.phi_def (S : QuadraticODE n) :
    S.phi = fun x ↦ WithLp.toLp 2 (fun p : Fin n ↦ ⟪(S.q p).toEuclideanLin x, x⟫_ℝ) :=
  rfl

/-- Coordinate evaluation of `QuadraticODE.phi`. -/
@[simp]
theorem QuadraticODE.phi_apply_coord (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n))
    (p : Fin n) :
    S.phi x p = ⟪(S.q p).toEuclideanLin x, x⟫_ℝ :=
  rfl

/-- Explicit double-sum coordinate expansion of `QuadraticODE.phi`. -/
theorem QuadraticODE.phi_coord (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) (p : Fin n) :
    S.phi x p = ∑ i : Fin n, (∑ j : Fin n, S.q p i j * x j) * x i := by
  rw [S.phi_apply_coord, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply', conj_trivial, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    Matrix.toEuclideanCLM_apply_apply, mul_comm]

/-- Right-hand side `B₀ + B₁ X + φ(X)` of the quadratic ODE. -/
def QuadraticODE.eval (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  S.b0 + S.b1.toEuclideanLin x + S.phi x

/-- Defining formula for `QuadraticODE.eval`. -/
theorem QuadraticODE.eval_def (S : QuadraticODE n) :
    S.eval = fun x ↦ S.b0 + S.b1.toEuclideanLin x + S.phi x :=
  rfl

/-- Evaluation formula for `QuadraticODE.eval`. -/
theorem QuadraticODE.eval_eq (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) :
    S.eval x = S.b0 + S.b1.toEuclideanLin x + S.phi x :=
  rfl

/-- Coordinate evaluation of `QuadraticODE.eval`. -/
theorem QuadraticODE.eval_coord (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) (p : Fin n) :
    S.eval x p = S.b0 p + (∑ j : Fin n, S.b1 p j * x j) + ⟪(S.q p).toEuclideanLin x, x⟫_ℝ := by
  rw [QuadraticODE.eval_eq]
  simp only [PiLp.add_apply, S.phi_apply_coord]
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]

/-- Explicit coordinate expansion of `QuadraticODE.eval` as finite sums. -/
theorem QuadraticODE.eval_coord_sum (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n))
    (p : Fin n) :
    S.eval x p =
      S.b0 p + (∑ j : Fin n, S.b1 p j * x j) +
        ∑ i : Fin n, (∑ j : Fin n, S.q p i j * x j) * x i := by
  rw [S.eval_coord, ← S.phi_apply_coord, S.phi_coord]

/-- Combined quadratic bound `μ = n * max_p ‖Q_p‖` measured in the Euclidean operator norm. -/
def QuadraticODE.mu (S : QuadraticODE n) : ℝ :=
  (n : ℝ) * ((Finset.univ.sup fun p : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖₊ : ℝ≥0))

/-- Defining formula for `QuadraticODE.mu`. -/
theorem QuadraticODE.mu_def (S : QuadraticODE n) :
    S.mu =
      (n : ℝ) *
        ((Finset.univ.sup fun p : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖₊ : ℝ≥0)) :=
  rfl

/-- Nonnegativity of `QuadraticODE.mu`. -/
theorem QuadraticODE.mu_nonneg (S : QuadraticODE n) : 0 ≤ S.mu := by
  rw [QuadraticODE.mu_def]
  positivity

/-- Componentwise operator-norm bound against `QuadraticODE.mu`. -/
theorem QuadraticODE.nat_mul_norm_q_le_mu (S : QuadraticODE n) (p : Fin n) :
    (n : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖ ≤ S.mu := by
  rw [QuadraticODE.mu_def]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun q : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q q)‖₊)
      (Finset.mem_univ p))

/-- Bilinear Cauchy–Schwarz bound for a single matrix quadratic form `⟪Q x, y⟫_ℝ`. -/
theorem norm_inner_toEuclideanLin_le (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |⟪M.toEuclideanLin x, y⟫_ℝ| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖ * ‖y‖ := by
  calc
    |⟪M.toEuclideanLin x, y⟫_ℝ|
        ≤ ‖M.toEuclideanLin x‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ * ‖y‖ := by
        rw [Matrix.toEuclideanCLM_apply]
    _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg y)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖ * ‖y‖ := rfl

/-- Coordinatewise bound `|φ_p(X)| ≤ ‖Q_p‖ * ‖X‖²`. -/
theorem QuadraticODE.abs_phi_coord_le (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n))
    (p : Fin n) :
    |S.phi x p| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖ * ‖x‖ ^ 2 := by
  rw [S.phi_apply_coord, sq, ← mul_assoc]
  exact norm_inner_toEuclideanLin_le (S.q p) x x

/-- Norm bound `‖φ(X)‖ ≤ μ ‖X‖²`. -/
theorem QuadraticODE.norm_phi_le (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖S.phi x‖ ≤ S.mu * ‖x‖ ^ 2 := by
  have hcoord : ∀ p : Fin n, ‖S.phi x p‖ ≤
      ((Finset.univ.sup fun q : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q q)‖₊ : ℝ≥0) : ℝ) *
        ‖x‖ ^ 2 := by
    intro p
    rw [Real.norm_eq_abs]
    refine (S.abs_phi_coord_le x p).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun q : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q q)‖₊)
        (Finset.mem_univ p))
  have hsum : ‖S.phi x‖ ≤ ∑ p : Fin n, ‖S.phi x p‖ := by
    have hsq : ‖S.phi x‖ ^ 2 ≤ (∑ p : Fin n, ‖S.phi x p‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ ↦ norm_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (Finset.sum_nonneg fun p _ ↦ norm_nonneg _) hsq
  refine hsum.trans ?_
  calc
    ∑ p : Fin n, ‖S.phi x p‖
        ≤ ∑ _p : Fin n,
            ((Finset.univ.sup fun q : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q q)‖₊ : ℝ≥0) :
              ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun p _ ↦ hcoord p
    _ = S.mu * ‖x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, QuadraticODE.mu_def, mul_assoc]

/-- Quadratic growth bound `‖eval X‖ ≤ ‖B₀‖ + ‖B₁‖ * ‖X‖ + μ * ‖X‖²`. -/
theorem QuadraticODE.norm_eval_le (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖S.eval x‖ ≤ ‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ * ‖x‖ + S.mu * ‖x‖ ^ 2 := by
  rw [S.eval_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (S.norm_phi_le x))
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
  exact ContinuousLinearMap.le_opNorm _ x

/-- Simplified quadratic growth bound `‖eval X‖ ≤ (‖B₀‖ + ‖B₁‖ + μ) * (1 + ‖X‖²)`. -/
theorem QuadraticODE.norm_eval_le_one_add_sq (S : QuadraticODE n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖S.eval x‖ ≤ (‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu) * (1 + ‖x‖ ^ 2) := by
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have h2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
  have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
  have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
  have hmu : 0 ≤ S.mu := S.mu_nonneg
  calc
    ‖S.eval x‖
        ≤ ‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ * ‖x‖ + S.mu * ‖x‖ ^ 2 :=
          S.norm_eval_le x
    _ ≤ ‖S.b0‖ * (1 + ‖x‖ ^ 2) + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ * (1 + ‖x‖ ^ 2) +
          S.mu * (1 + ‖x‖ ^ 2) := by
        gcongr
        exact le_mul_of_one_le_right hb0 h1
    _ = (‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu) * (1 + ‖x‖ ^ 2) := by ring

/-- Real-analyticity of each quadratic component `x ↦ ⟪Q_p x, x⟫_ℝ`. -/
theorem QuadraticODE.analyticAt_phi_coord (S : QuadraticODE n) (p : Fin n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    AnalyticAt ℝ (fun x ↦ S.phi x p) x₀ := by
  have hcoord : ∀ j : Fin n, AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) x₀ := by
    intro j
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
    exact proj.analyticAt x₀
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ S.phi x p) =
      fun x ↦ ∑ i : Fin n, (∑ j : Fin n, S.q p i j * x j) * x i := by
    ext x
    exact S.phi_coord x p
  rw [hfun]
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
  refine (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_).mul (hcoord i)
  exact analyticAt_const.mul (hcoord j)

/-- Real-analyticity of `S.eval` at every point `x₀ : EuclideanSpace ℝ (Fin n)`. -/
theorem QuadraticODE.analyticAt_eval (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    AnalyticAt ℝ S.eval x₀ := by
  let toLpCLM : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  have hphi_an : AnalyticAt ℝ S.phi x₀ := by
    have hcomp : AnalyticAt ℝ (fun x ↦ fun p : Fin n ↦ S.phi x p) x₀ :=
      analyticAt_pi_iff.mpr fun p ↦ S.analyticAt_phi_coord p x₀
    exact (toLpCLM.analyticAt _).comp hcomp
  have hlin_an : AnalyticAt ℝ (fun x ↦ S.b1.toEuclideanLin x) x₀ := by
    have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ S.b1.toEuclideanLin x) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1 := by
      ext x p
      rw [Matrix.toEuclideanCLM_apply]
    rw [h]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1).analyticAt x₀
  have hsum : AnalyticAt ℝ (fun x ↦ S.b0 + S.b1.toEuclideanLin x + S.phi x) x₀ :=
    (analyticAt_const.add hlin_an).add hphi_an
  simpa only [QuadraticODE.eval_def] using hsum

/-- Smoothness (`ContDiff ℝ ⊤`) of `S.eval`. -/
theorem QuadraticODE.contDiff_eval (S : QuadraticODE n) : ContDiff ℝ (⊤ : ℕ∞) S.eval :=
  AnalyticOnNhd.contDiff fun x _ ↦ S.analyticAt_eval x

/-- `C¹` regularity of `S.eval` on `Set.univ`. -/
theorem QuadraticODE.contDiffOn_eval_univ (S : QuadraticODE n) :
    ContDiffOn ℝ 1 S.eval univ :=
  (S.contDiff_eval.of_le (by simp)).contDiffOn

/-- Reflected quadratic ODE modeling `y = -x`, with `b₀ ↦ -b₀`, `b₁ ↦ b₁`, and `Q_p ↦ -Q_p`. -/
def QuadraticODE.reflect (S : QuadraticODE n) : QuadraticODE n where
  b0 := -S.b0
  b1 := S.b1
  q p := -S.q p

/-- Constant forcing term of `S.reflect`. -/
@[simp]
theorem QuadraticODE.reflect_b0 (S : QuadraticODE n) : S.reflect.b0 = -S.b0 := rfl

/-- Linear matrix of `S.reflect`. -/
@[simp]
theorem QuadraticODE.reflect_b1 (S : QuadraticODE n) : S.reflect.b1 = S.b1 := rfl

/-- Quadratic form matrix of `S.reflect`. -/
@[simp]
theorem QuadraticODE.reflect_q (S : QuadraticODE n) (p : Fin n) : S.reflect.q p = -S.q p := rfl

/-- Vector field negation identity `(S.reflect).eval (-x) = -(S.eval x)`. -/
@[simp]
theorem QuadraticODE.eval_reflect_neg (S : QuadraticODE n) (x : EuclideanSpace ℝ (Fin n)) :
    S.reflect.eval (-x) = -(S.eval x) := by
  ext p
  rw [PiLp.neg_apply, QuadraticODE.eval_coord, QuadraticODE.eval_coord, QuadraticODE.reflect_b0,
    QuadraticODE.reflect_b1, QuadraticODE.reflect_q, PiLp.neg_apply]
  have hlin : (∑ j : Fin n, S.b1 p j * (-x) j) = -(∑ j : Fin n, S.b1 p j * x j) := by
    simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hquad : ⟪(-S.q p).toEuclideanLin (-x), -x⟫_ℝ = -⟪(S.q p).toEuclideanLin x, x⟫_ℝ := by
    simp [map_neg]
  rw [hlin, hquad]
  ring

end QuadraticAPI


/-! ### 2. Solution and Vertical Asymptote Predicates -/

section Solutions

variable {n : ℕ}

/-- `X` solves `S` on `s ⊆ ℝ` in the sense of `HasDerivWithinAt`. -/
def IsQuadraticODESolOn (S : QuadraticODE n) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt X (S.eval (X t)) s t

/-- Defining formula for `IsQuadraticODESolOn`. -/
theorem isQuadraticODESolOn_def (S : QuadraticODE n) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) :
    IsQuadraticODESolOn S X s = (∀ t ∈ s, HasDerivWithinAt X (S.eval (X t)) s t) :=
  rfl

/-- Characterization of `IsQuadraticODESolOn`. -/
@[simp]
theorem isQuadraticODESolOn_iff (S : QuadraticODE n) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) :
    IsQuadraticODESolOn S X s ↔ ∀ t ∈ s, HasDerivWithinAt X (S.eval (X t)) s t :=
  Iff.rfl

/-- `X` solves `S` with two-sided derivatives at every `t ∈ s`. -/
def IsQuadraticODESolAt (S : QuadraticODE n) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt X (S.eval (X t)) t

/-- Defining formula for `IsQuadraticODESolAt`. -/
theorem isQuadraticODESolAt_def (S : QuadraticODE n) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) :
    IsQuadraticODESolAt S X s = (∀ t ∈ s, HasDerivAt X (S.eval (X t)) t) :=
  rfl

/-- Characterization of `IsQuadraticODESolAt`. -/
@[simp]
theorem isQuadraticODESolAt_iff (S : QuadraticODE n) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) :
    IsQuadraticODESolAt S X s ↔ ∀ t ∈ s, HasDerivAt X (S.eval (X t)) t :=
  Iff.rfl

/-- Projection of a vector derivative `HasDerivWithinAt X v s t` onto coordinate `p`. -/
theorem hasDerivWithinAt_coord {X : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt X v s t) (p : Fin n) :
    HasDerivWithinAt (fun r ↦ X r p) (v p) s t := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  exact proj.hasFDerivAt.comp_hasDerivWithinAt t h

/-- Projection of a two-sided vector derivative `HasDerivAt X v t` onto coordinate `p`. -/
theorem hasDerivAt_coord {X : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (h : HasDerivAt X v t) (p : Fin n) :
    HasDerivAt (fun r ↦ X r p) (v p) t := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  exact proj.hasFDerivAt.comp_hasDerivAt t h

/-- Scalar function `f : ℝ → ℝ` has a vertical asymptote at `tAs > 0` (`f(t) → ±∞` as
`t → tAs⁻`). -/
def HasVerticalAsymptoteAt (f : ℝ → ℝ) (tAs : ℝ) : Prop :=
  0 < tAs ∧ ContinuousOn f (Ico 0 tAs) ∧
    (Tendsto f (𝓝[<] tAs) atTop ∨ Tendsto f (𝓝[<] tAs) atBot)

/-- Defining formula for `HasVerticalAsymptoteAt`. -/
theorem hasVerticalAsymptoteAt_def (f : ℝ → ℝ) (tAs : ℝ) :
    HasVerticalAsymptoteAt f tAs =
      (0 < tAs ∧ ContinuousOn f (Ico 0 tAs) ∧
        (Tendsto f (𝓝[<] tAs) atTop ∨ Tendsto f (𝓝[<] tAs) atBot)) :=
  rfl

/-- Characterization of `HasVerticalAsymptoteAt`. -/
@[simp]
theorem hasVerticalAsymptoteAt_iff (f : ℝ → ℝ) (tAs : ℝ) :
    HasVerticalAsymptoteAt f tAs ↔
      0 < tAs ∧ ContinuousOn f (Ico 0 tAs) ∧
        (Tendsto f (𝓝[<] tAs) atTop ∨ Tendsto f (𝓝[<] tAs) atBot) :=
  Iff.rfl

/-- `f : ℝ → ℝ` admits a finite-time vertical asymptote at some `tAs > 0`. -/
def HasFiniteBlowUpTime (f : ℝ → ℝ) : Prop :=
  ∃ tAs : ℝ, HasVerticalAsymptoteAt f tAs

/-- Defining formula for `HasFiniteBlowUpTime`. -/
theorem hasFiniteBlowUpTime_def (f : ℝ → ℝ) :
    HasFiniteBlowUpTime f = (∃ tAs : ℝ, HasVerticalAsymptoteAt f tAs) :=
  rfl

/-- Characterization of `HasFiniteBlowUpTime`. -/
@[simp]
theorem hasFiniteBlowUpTime_iff (f : ℝ → ℝ) :
    HasFiniteBlowUpTime f ↔ ∃ tAs : ℝ, HasVerticalAsymptoteAt f tAs :=
  Iff.rfl

end Solutions

/-! ### 3. Concrete Dynamical Systems from the Paper -/

section ConcreteSystems

/-- Helper constructing a vector in `EuclideanSpace ℝ (Fin 1)` from one coordinate. -/
def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

/-- Defining formula for `vec1`. -/
theorem vec1_def : vec1 = fun x : ℝ ↦ WithLp.toLp 2 ![x] := rfl

/-- Coordinate evaluation of `vec1`. -/
@[simp]
theorem vec1_zero (x : ℝ) : vec1 x 0 = x := rfl

/-- Norm of `vec1 x` equals `|x|`. -/
@[simp]
theorem norm_vec1 (x : ℝ) : ‖vec1 x‖ = |x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [vec1_zero, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Helper constructing a vector in `EuclideanSpace ℝ (Fin 3)` from three coordinates. -/
def vec3 (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₁, x₂, x₃]

/-- Defining formula for `vec3`. -/
theorem vec3_def : vec3 = fun x₁ x₂ x₃ : ℝ ↦ WithLp.toLp 2 ![x₁, x₂, x₃] := rfl

/-- Coordinate `0` of `vec3`. -/
@[simp]
theorem vec3_zero (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 0 = x₁ := rfl

/-- Coordinate `1` of `vec3`. -/
@[simp]
theorem vec3_one (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 1 = x₂ := rfl

/-- Coordinate `2` of `vec3`. -/
@[simp]
theorem vec3_two (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 2 = x₃ := rfl

/-- Squared Euclidean norm of `vec3 x₁ x₂ x₃`. -/
@[simp]
theorem norm_sq_vec3 (x₁ x₂ x₃ : ℝ) : ‖vec3 x₁ x₂ x₃‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs]

/-- Extensionality for `vec3` applied to coordinates of `x : EuclideanSpace ℝ (Fin 3)`. -/
theorem vec3_eta (x : EuclideanSpace ℝ (Fin 3)) : vec3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

private lemma vec3_ext (a b : EuclideanSpace ℝ (Fin 3))
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The Lorenz dynamical system in quadratic matrix form:
`x₁' = σ (x₂ - x₁)`, `x₂' = r x₁ - x₂ - x₁ x₃`, `x₃' = x₁ x₂ - b x₃`. -/
def lorenzODE (σ r b : ℝ) : QuadraticODE 3 where
  b0 := 0
  b1 := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -σ
    | 0, 1 => σ
    | 1, 0 => r
    | 1, 1 => -1
    | 2, 2 => -b
    | _, _ => 0
  q p :=
    match p with
    | 0 => 0
    | 1 => Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then -1 else 0
    | 2 => Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Constant forcing term of `lorenzODE` is zero. -/
@[simp]
theorem lorenzODE_b0 (σ r b : ℝ) : (lorenzODE σ r b).b0 = 0 := rfl

/-- Coordinate `0` of `lorenzODE` vector field: `σ * (x₂ - x₁)`. -/
@[simp]
theorem lorenzODE_eval_zero (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzODE σ r b).eval x 0 = σ * (x 1 - x 0) := by
  rw [QuadraticODE.eval_coord_sum]
  simp [lorenzODE, Fin.sum_univ_three]
  ring

/-- Coordinate `1` of `lorenzODE` vector field: `r * x₁ - x₂ - x₁ * x₃`. -/
@[simp]
theorem lorenzODE_eval_one (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzODE σ r b).eval x 1 = r * x 0 - x 1 - x 0 * x 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [lorenzODE, Fin.sum_univ_three]
  ring

/-- Coordinate `2` of `lorenzODE` vector field: `x₁ * x₂ - b * x₃`. -/
@[simp]
theorem lorenzODE_eval_two (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzODE σ r b).eval x 2 = x 0 * x 1 - b * x 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [lorenzODE, Fin.sum_univ_three]
  ring

/-- The origin is always an equilibrium of `lorenzODE`. -/
theorem lorenzODE_eval_origin (σ r b : ℝ) : (lorenzODE σ r b).eval 0 = 0 := by
  refine vec3_ext _ _ ?_ ?_ ?_ <;> simp

/-- Equivariance of `lorenzODE` under the involution `(x₁, x₂, x₃) ↦ (-x₁, -x₂, x₃)`. -/
theorem lorenzODE_eval_symm (σ r b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (lorenzODE σ r b).eval (vec3 (-x 0) (-x 1) (x 2)) =
      vec3 (-((lorenzODE σ r b).eval x 0)) (-((lorenzODE σ r b).eval x 1))
        ((lorenzODE σ r b).eval x 2) := by
  refine vec3_ext _ _ ?_ ?_ ?_ <;> simp <;> ring

/-- Symmetric nontrivial equilibria `(±√(b(r - 1)), ±√(b(r - 1)), r - 1)` of `lorenzODE`
when `b * (r - 1) ≥ 0`. -/
theorem lorenzODE_eval_symmEquilibria (σ r b s : ℝ) (hs : s ^ 2 = b * (r - 1)) :
    (lorenzODE σ r b).eval (vec3 s s (r - 1)) = 0 := by
  refine vec3_ext _ _ ?_ ?_ ?_
  · simp
  · simp; ring
  · simp [← sq, hs]

/-- Divergence trace of the linear part `B₁` of `lorenzODE` equals `-(σ + 1 + b)`. -/
theorem lorenzODE_b1_trace (σ r b : ℝ) :
    Matrix.trace (lorenzODE σ r b).b1 = -(σ + 1 + b) := by
  simp [lorenzODE, Matrix.trace, Fin.sum_univ_three]
  ring

/-- Scalar tangent explosion equation `x₁' = 1 + x₁²`. -/
def tanExplosionODE : QuadraticODE 1 where
  b0 := vec1 1
  b1 := 0
  q _ := Matrix.of fun _ _ : Fin 1 ↦ 1

/-- Coordinate evaluation of `tanExplosionODE`: `1 + x₁²`. -/
@[simp]
theorem tanExplosionODE_eval_zero (x : EuclideanSpace ℝ (Fin 1)) :
    tanExplosionODE.eval x 0 = 1 + (x 0) ^ 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [tanExplosionODE, sq]

/-- Constant forcing term of `tanExplosionODE`. -/
@[simp]
theorem tanExplosionODE_b0 : tanExplosionODE.b0 = vec1 1 := rfl

/-- Linear matrix of `tanExplosionODE` is zero. -/
@[simp]
theorem tanExplosionODE_b1 : tanExplosionODE.b1 = 0 := rfl

/-- Quadratic form entry of `tanExplosionODE`. -/
@[simp]
theorem tanExplosionODE_q_apply (p i j : Fin 1) : tanExplosionODE.q p i j = 1 := rfl

/-- Scalar population explosion model `x₁' = k x₁²`. -/
def populationExplosionODE (k : ℝ) : QuadraticODE 1 where
  b0 := 0
  b1 := 0
  q _ := Matrix.of fun _ _ : Fin 1 ↦ k

/-- Constant forcing term of `populationExplosionODE k` is zero. -/
@[simp]
theorem populationExplosionODE_b0 (k : ℝ) : (populationExplosionODE k).b0 = 0 := rfl

/-- Linear matrix of `populationExplosionODE k` is zero. -/
@[simp]
theorem populationExplosionODE_b1 (k : ℝ) : (populationExplosionODE k).b1 = 0 := rfl

/-- Quadratic form entry of `populationExplosionODE k`. -/
@[simp]
theorem populationExplosionODE_q_apply (k : ℝ) (p i j : Fin 1) :
    (populationExplosionODE k).q p i j = k :=
  rfl

/-- Coordinate evaluation of `populationExplosionODE k`: `k * x₁²`. -/
@[simp]
theorem populationExplosionODE_eval_zero (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (populationExplosionODE k).eval x 0 = k * (x 0) ^ 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [populationExplosionODE, sq, mul_assoc]

/-- General 3D Gotthans–Petržela vector field with circular equilibrium locus `x₁² + x₂² = r²`,
`x₃ = 0`. -/
def gotthansPetrzelaGenField (a r : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (a * x 2) (x 2 * f₁ (x 0) (x 1) (x 2))
    ((x 0) ^ 2 + (x 1) ^ 2 - r ^ 2 + x 2 * f₂ (x 0) (x 1) (x 2))

/-- Defining formula for `gotthansPetrzelaGenField`. -/
theorem gotthansPetrzelaGenField_def (a r : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) :
    gotthansPetrzelaGenField a r f₁ f₂ = fun x ↦
      vec3 (a * x 2) (x 2 * f₁ (x 0) (x 1) (x 2))
        ((x 0) ^ 2 + (x 1) ^ 2 - r ^ 2 + x 2 * f₂ (x 0) (x 1) (x 2)) :=
  rfl

/-- Evaluation formula for `gotthansPetrzelaGenField`. -/
@[simp]
theorem gotthansPetrzelaGenField_apply (a r : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gotthansPetrzelaGenField a r f₁ f₂ x =
      vec3 (a * x 2) (x 2 * f₁ (x 0) (x 1) (x 2))
        ((x 0) ^ 2 + (x 1) ^ 2 - r ^ 2 + x 2 * f₂ (x 0) (x 1) (x 2)) :=
  rfl

/-- When `a ≠ 0`, equilibria of `gotthansPetrzelaGenField` lie exactly on the circle
`x₁² + x₂² = r²` in the plane `x₃ = 0`. -/
theorem gotthansPetrzelaGenField_eq_zero_iff {a r : ℝ} (ha : a ≠ 0) (f₁ f₂ : ℝ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gotthansPetrzelaGenField a r f₁ f₂ x = 0 ↔ x 2 = 0 ∧ (x 0) ^ 2 + (x 1) ^ 2 = r ^ 2 := by
  constructor
  · intro h
    have h0 : a * x 2 = 0 := by simpa using congrArg (fun v ↦ v 0) h
    have hx2 : x 2 = 0 := (mul_eq_zero.mp h0).resolve_left ha
    have h2 : (x 0) ^ 2 + (x 1) ^ 2 - r ^ 2 + x 2 * f₂ (x 0) (x 1) (x 2) = 0 := by
      simpa using congrArg (fun v ↦ v 2) h
    rw [hx2, zero_mul, add_zero, sub_eq_zero] at h2
    exact ⟨hx2, h2⟩
  · rintro ⟨hx2, hcirc⟩
    refine vec3_ext _ _ ?_ ?_ ?_ <;> simp [hx2, hcirc]

/-- Quadratic Gotthans–Petržela system:
`x₁' = a x₃`, `x₂' = b x₁ x₃`, `x₃' = x₁² + x₂² + α x₃²`. -/
def gotthansPetrzelaODE (a b α : ℝ) : QuadraticODE 3 where
  b0 := 0
  b1 := Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then a else 0
  q p :=
    match p with
    | 0 => 0
    | 1 => Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then b else 0
    | 2 => Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 1
        | 1, 1 => 1
        | 2, 2 => α
        | _, _ => 0

/-- Constant forcing term of `gotthansPetrzelaODE` is zero. -/
@[simp]
theorem gotthansPetrzelaODE_b0 (a b α : ℝ) : (gotthansPetrzelaODE a b α).b0 = 0 := rfl

/-- Linear matrix entries of `gotthansPetrzelaODE`. -/
@[simp]
theorem gotthansPetrzelaODE_b1_apply (a b α : ℝ) (i j : Fin 3) :
    (gotthansPetrzelaODE a b α).b1 i j = if i = 0 ∧ j = 2 then a else 0 :=
  rfl

/-- Zeroth quadratic matrix of `gotthansPetrzelaODE` is zero. -/
@[simp]
theorem gotthansPetrzelaODE_q_zero (a b α : ℝ) : (gotthansPetrzelaODE a b α).q 0 = 0 := rfl

/-- First quadratic matrix entries of `gotthansPetrzelaODE`. -/
@[simp]
theorem gotthansPetrzelaODE_q_one_apply (a b α : ℝ) (i j : Fin 3) :
    (gotthansPetrzelaODE a b α).q 1 i j = if i = 0 ∧ j = 2 then b else 0 :=
  rfl

/-- Second quadratic matrix entries of `gotthansPetrzelaODE`. -/
@[simp]
theorem gotthansPetrzelaODE_q_two_apply (a b α : ℝ) (i j : Fin 3) :
    (gotthansPetrzelaODE a b α).q 2 i j =
      match i, j with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 2 => α
      | _, _ => 0 :=
  rfl

/-- Coordinate `0` of `gotthansPetrzelaODE`: `a * x₃`. -/
@[simp]
theorem gotthansPetrzelaODE_eval_zero (a b α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (gotthansPetrzelaODE a b α).eval x 0 = a * x 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [gotthansPetrzelaODE]

/-- Coordinate `1` of `gotthansPetrzelaODE`: `b * x₁ * x₃`. -/
@[simp]
theorem gotthansPetrzelaODE_eval_one (a b α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (gotthansPetrzelaODE a b α).eval x 1 = b * x 0 * x 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [gotthansPetrzelaODE, Fin.sum_univ_three]
  ring

/-- Coordinate `2` of `gotthansPetrzelaODE`: `x₁² + x₂² + α * x₃²`. -/
@[simp]
theorem gotthansPetrzelaODE_eval_two (a b α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (gotthansPetrzelaODE a b α).eval x 2 = (x 0) ^ 2 + (x 1) ^ 2 + α * (x 2) ^ 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [gotthansPetrzelaODE, Fin.sum_univ_three]
  ring

/-- For `a ≠ 0` and any `b, α`, `(0, 0, 0)` is the unique equilibrium of `gotthansPetrzelaODE`. -/
theorem gotthansPetrzelaODE_eval_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b α : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (gotthansPetrzelaODE a b α).eval x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : a * x 2 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simpa using hc
    have hx2 : x 2 = 0 := (mul_eq_zero.mp h0).resolve_left ha
    have h2 : (x 0) ^ 2 + (x 1) ^ 2 + α * (x 2) ^ 2 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simpa using hc
    rw [hx2] at h2
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 0 := by linarith
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    refine vec3_ext _ _ ?_ ?_ ?_ <;> simp [hx0, hx1, hx2]
  · rintro rfl
    refine vec3_ext _ _ ?_ ?_ ?_ <;> simp

/-- For `0 < α` and any `a, b : ℝ`, `(0, 0, 0)` is the unique equilibrium of
`gotthansPetrzelaODE a b α`. -/
theorem gotthansPetrzelaODE_eval_eq_zero_iff_of_pos (a b : ℝ) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (gotthansPetrzelaODE a b α).eval x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : (x 0) ^ 2 + (x 1) ^ 2 + α * (x 2) ^ 2 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simpa using hc
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [hx0, hx1] at h2
    have hax2 : α * (x 2) ^ 2 = 0 := by simpa using h2
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hax2).resolve_left hα.ne')
    refine vec3_ext _ _ ?_ ?_ ?_ <;> simp [hx0, hx1, hx2]
  · rintro rfl
    refine vec3_ext _ _ ?_ ?_ ?_ <;> simp

/-- Parameters `(ρ, θ, χ, m₀, m₁)` of the Chua circuit. -/
@[ext]
structure ChuaParams where
  /-- Dimensionless conductance parameter `ρ`. -/
  ρ : ℝ
  /-- Dimensionless parameter `θ`. -/
  θ : ℝ
  /-- Dimensionless damping parameter `χ`. -/
  χ : ℝ
  /-- Inner slope parameter `m₀`. -/
  m₀ : ℝ
  /-- Outer slope parameter `m₁`. -/
  m₁ : ℝ

/-- Piecewise-linear Chua diode characteristic `φ(x₁) = ½ (m₀ - m₁)(|x₁ + 1| - |x₁ - 1|)`. -/
def chuaPhi (p : ChuaParams) (x₁ : ℝ) : ℝ :=
  ((p.m₀ - p.m₁) / 2) * (|x₁ + 1| - |x₁ - 1|)

/-- Defining formula for `chuaPhi`. -/
theorem chuaPhi_def (p : ChuaParams) :
    chuaPhi p = fun x₁ ↦ ((p.m₀ - p.m₁) / 2) * (|x₁ + 1| - |x₁ - 1|) :=
  rfl

/-- Evaluation formula for `chuaPhi`. -/
@[simp]
theorem chuaPhi_apply (p : ChuaParams) (x₁ : ℝ) :
    chuaPhi p x₁ = ((p.m₀ - p.m₁) / 2) * (|x₁ + 1| - |x₁ - 1|) :=
  rfl

/-- On the left region `x₁ ≤ -1`, `chuaPhi p x₁ = -(p.m₀ - p.m₁)`. -/
theorem chuaPhi_of_le_neg_one (p : ChuaParams) {x₁ : ℝ} (hx : x₁ ≤ -1) :
    chuaPhi p x₁ = -(p.m₀ - p.m₁) := by
  rw [chuaPhi_apply, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- On the middle strip `-1 ≤ x₁ ≤ 1`, `chuaPhi p x₁ = (p.m₀ - p.m₁) * x₁`. -/
theorem chuaPhi_of_mem_Icc (p : ChuaParams) {x₁ : ℝ} (hlo : -1 ≤ x₁) (hhi : x₁ ≤ 1) :
    chuaPhi p x₁ = (p.m₀ - p.m₁) * x₁ := by
  rw [chuaPhi_apply, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- On the right region `1 ≤ x₁`, `chuaPhi p x₁ = p.m₀ - p.m₁`. -/
theorem chuaPhi_of_one_le (p : ChuaParams) {x₁ : ℝ} (hx : 1 ≤ x₁) :
    chuaPhi p x₁ = p.m₀ - p.m₁ := by
  rw [chuaPhi_apply, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- Full piecewise-smooth Chua vector field. -/
def chuaField (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (p.ρ * (x 1 - (p.m₁ + 1) * x 0) - p.ρ * chuaPhi p (x 0))
    (x 0 - x 1 + x 2)
    (-(p.θ * x 1 + p.χ * x 2))

/-- Defining formula for `chuaField`. -/
theorem chuaField_def (p : ChuaParams) :
    chuaField p = fun x ↦
      vec3 (p.ρ * (x 1 - (p.m₁ + 1) * x 0) - p.ρ * chuaPhi p (x 0))
        (x 0 - x 1 + x 2) (-(p.θ * x 1 + p.χ * x 2)) :=
  rfl

/-- Evaluation formula for `chuaField`. -/
@[simp]
theorem chuaField_apply (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    chuaField p x =
      vec3 (p.ρ * (x 1 - (p.m₁ + 1) * x 0) - p.ρ * chuaPhi p (x 0))
        (x 0 - x 1 + x 2) (-(p.θ * x 1 + p.χ * x 2)) :=
  rfl

/-- Shared linear matrix `B₁` for the outer Chua regions `x₁ ≤ -1` and `x₁ ≥ 1`. -/
def chuaOuterB1 (p : ChuaParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -(p.ρ * (p.m₁ + 1))
    | 0, 1 => p.ρ
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => 1
    | 2, 1 => -p.θ
    | 2, 2 => -p.χ
    | _, _ => 0

/-- Defining formula for `chuaOuterB1`. -/
theorem chuaOuterB1_def (p : ChuaParams) :
    chuaOuterB1 p = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => -(p.ρ * (p.m₁ + 1))
      | 0, 1 => p.ρ
      | 1, 0 => 1
      | 1, 1 => -1
      | 1, 2 => 1
      | 2, 1 => -p.θ
      | 2, 2 => -p.χ
      | _, _ => 0 :=
  rfl

/-- Affine quadratic-ODE model of the Chua system on the left region `x₁ ≤ -1`. -/
def chuaLeftODE (p : ChuaParams) : QuadraticODE 3 where
  b0 := vec3 (p.ρ * (p.m₀ - p.m₁)) 0 0
  b1 := chuaOuterB1 p
  q _ := 0

/-- Affine quadratic-ODE model of the Chua system on the middle region `-1 ≤ x₁ ≤ 1`. -/
def chuaMiddleODE (p : ChuaParams) : QuadraticODE 3 where
  b0 := 0
  b1 := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -(p.ρ * (p.m₀ + 1))
    | 0, 1 => p.ρ
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => 1
    | 2, 1 => -p.θ
    | 2, 2 => -p.χ
    | _, _ => 0
  q _ := 0

/-- Affine quadratic-ODE model of the Chua system on the right region `1 ≤ x₁`. -/
def chuaRightODE (p : ChuaParams) : QuadraticODE 3 where
  b0 := vec3 (-(p.ρ * (p.m₀ - p.m₁))) 0 0
  b1 := chuaOuterB1 p
  q _ := 0

/-- Constant forcing term of `chuaLeftODE`. -/
@[simp]
theorem chuaLeftODE_b0 (p : ChuaParams) :
    (chuaLeftODE p).b0 = vec3 (p.ρ * (p.m₀ - p.m₁)) 0 0 :=
  rfl

/-- Linear matrix of `chuaLeftODE`. -/
@[simp]
theorem chuaLeftODE_b1 (p : ChuaParams) : (chuaLeftODE p).b1 = chuaOuterB1 p := rfl

/-- Quadratic form matrices of `chuaLeftODE` are zero. -/
@[simp]
theorem chuaLeftODE_q (p : ChuaParams) (k : Fin 3) : (chuaLeftODE p).q k = 0 := rfl

/-- Constant forcing term of `chuaMiddleODE` is zero. -/
@[simp]
theorem chuaMiddleODE_b0 (p : ChuaParams) : (chuaMiddleODE p).b0 = 0 := rfl

/-- Linear matrix entries of `chuaMiddleODE`. -/
@[simp]
theorem chuaMiddleODE_b1_apply (p : ChuaParams) (i j : Fin 3) :
    (chuaMiddleODE p).b1 i j =
      match i, j with
      | 0, 0 => -(p.ρ * (p.m₀ + 1))
      | 0, 1 => p.ρ
      | 1, 0 => 1
      | 1, 1 => -1
      | 1, 2 => 1
      | 2, 1 => -p.θ
      | 2, 2 => -p.χ
      | _, _ => 0 :=
  rfl

/-- Quadratic form matrices of `chuaMiddleODE` are zero. -/
@[simp]
theorem chuaMiddleODE_q (p : ChuaParams) (k : Fin 3) : (chuaMiddleODE p).q k = 0 := rfl

/-- Constant forcing term of `chuaRightODE`. -/
@[simp]
theorem chuaRightODE_b0 (p : ChuaParams) :
    (chuaRightODE p).b0 = vec3 (-(p.ρ * (p.m₀ - p.m₁))) 0 0 :=
  rfl

/-- Linear matrix of `chuaRightODE`. -/
@[simp]
theorem chuaRightODE_b1 (p : ChuaParams) : (chuaRightODE p).b1 = chuaOuterB1 p := rfl

/-- Quadratic form matrices of `chuaRightODE` are zero. -/
@[simp]
theorem chuaRightODE_q (p : ChuaParams) (k : Fin 3) : (chuaRightODE p).q k = 0 := rfl

private lemma chuaOuterB1_coord_zero (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, chuaOuterB1 p 0 j * x j = -(p.ρ * (p.m₁ + 1)) * x 0 + p.ρ * x 1 := by
  simp [chuaOuterB1, Fin.sum_univ_three]

private lemma chuaOuterB1_coord_one (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, chuaOuterB1 p 1 j * x j = x 0 - x 1 + x 2 := by
  simp [chuaOuterB1, Fin.sum_univ_three]
  ring

private lemma chuaOuterB1_coord_two (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, chuaOuterB1 p 2 j * x j = -(p.θ * x 1 + p.χ * x 2) := by
  simp [chuaOuterB1, Fin.sum_univ_three]
  ring

/-- Evaluation of `chuaLeftODE` in coordinates. -/
@[simp]
theorem chuaLeftODE_eval (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    (chuaLeftODE p).eval x =
      vec3 (p.ρ * (x 1 - (p.m₁ + 1) * x 0) + p.ρ * (p.m₀ - p.m₁))
        (x 0 - x 1 + x 2) (-(p.θ * x 1 + p.χ * x 2)) := by
  refine vec3_ext _ _ ?_ ?_ ?_
  · rw [QuadraticODE.eval_coord_sum]
    simp only [chuaLeftODE, vec3_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [chuaOuterB1_coord_zero]
    ring
  · rw [QuadraticODE.eval_coord_sum]
    simp only [chuaLeftODE, vec3_one, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    exact chuaOuterB1_coord_one p x
  · rw [QuadraticODE.eval_coord_sum]
    simp only [chuaLeftODE, vec3_two, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    exact chuaOuterB1_coord_two p x

/-- Evaluation of `chuaMiddleODE` in coordinates. -/
@[simp]
theorem chuaMiddleODE_eval (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    (chuaMiddleODE p).eval x =
      vec3 (p.ρ * (x 1 - (p.m₀ + 1) * x 0)) (x 0 - x 1 + x 2) (-(p.θ * x 1 + p.χ * x 2)) := by
  refine vec3_ext _ _ ?_ ?_ ?_ <;>
    (rw [QuadraticODE.eval_coord_sum]; simp [chuaMiddleODE, Fin.sum_univ_three]; ring)

/-- Evaluation of `chuaRightODE` in coordinates. -/
@[simp]
theorem chuaRightODE_eval (p : ChuaParams) (x : EuclideanSpace ℝ (Fin 3)) :
    (chuaRightODE p).eval x =
      vec3 (p.ρ * (x 1 - (p.m₁ + 1) * x 0) - p.ρ * (p.m₀ - p.m₁))
        (x 0 - x 1 + x 2) (-(p.θ * x 1 + p.χ * x 2)) := by
  refine vec3_ext _ _ ?_ ?_ ?_
  · rw [QuadraticODE.eval_coord_sum]
    simp only [chuaRightODE, vec3_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [chuaOuterB1_coord_zero]
    ring
  · rw [QuadraticODE.eval_coord_sum]
    simp only [chuaRightODE, vec3_one, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    exact chuaOuterB1_coord_one p x
  · rw [QuadraticODE.eval_coord_sum]
    simp only [chuaRightODE, vec3_two, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    exact chuaOuterB1_coord_two p x

/-- On the left region `x 0 ≤ -1`, `chuaField` coincides with `chuaLeftODE`. -/
theorem chuaField_eq_left (p : ChuaParams) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 ≤ -1) :
    chuaField p x = (chuaLeftODE p).eval x := by
  rw [chuaField_apply, chuaLeftODE_eval, chuaPhi_of_le_neg_one p hx]
  refine vec3_ext _ _ ?_ rfl rfl
  simp
  ring

/-- On the middle region `-1 ≤ x 0 ≤ 1`, `chuaField` coincides with `chuaMiddleODE`. -/
theorem chuaField_eq_middle (p : ChuaParams) {x : EuclideanSpace ℝ (Fin 3)}
    (hlo : -1 ≤ x 0) (hhi : x 0 ≤ 1) :
    chuaField p x = (chuaMiddleODE p).eval x := by
  rw [chuaField_apply, chuaMiddleODE_eval, chuaPhi_of_mem_Icc p hlo hhi]
  refine vec3_ext _ _ ?_ rfl rfl
  simp
  ring

/-- On the right region `1 ≤ x 0`, `chuaField` coincides with `chuaRightODE`. -/
theorem chuaField_eq_right (p : ChuaParams) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ x 0) :
    chuaField p x = (chuaRightODE p).eval x := by
  rw [chuaField_apply, chuaRightODE_eval, chuaPhi_of_one_le p hx]

end ConcreteSystems

end Papers.arxiv_2206_08195

end
