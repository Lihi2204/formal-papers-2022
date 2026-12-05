module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Adrien Taylor, Aymeric
   Dieuleveut, "Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method
   with Polyak step-sizes", arXiv:2210.06367 (v1), https://arxiv.org/abs/2210.06367. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Polynomial.AlgebraMap
import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Adaptive Heavy-Ball with Polyak Step-Sizes

Core definitions and basic calculus/algebraic API for convex quadratic minimization, first-order
iterate spans, stepwise-degree-bounded residual polynomial sequences, general $Q$-weighted
minimization procedures, and the adaptive Heavy-ball recurrences from
`main.tex` (`arXiv:2210.06367v1`).

## Main declarations

- `Papers.arxiv_2210_06367.quadMinObj`: convex quadratic objective
  $f(x) = \frac{1}{2}\langle x - x_\star, H(x - x_\star)\rangle + f_\star$.
- `Papers.arxiv_2210_06367.quadMinGrad`: gradient map $\nabla f(x) = H(x - x_\star)$.
- `Papers.arxiv_2210_06367.firstOrderSubspace`,
  `Papers.arxiv_2210_06367.IsFirstOrderIterateSeq`: first-order gradient span condition.
- `Papers.arxiv_2210_06367.IsStepwiseResidualPolySeq`: residual polynomial sequence with
  stepwise degree growth $\deg P_{t+1} \le 1 + \max_{i \le t} \deg P_i$ and $P_t(0) = 1$.
- `Papers.arxiv_2210_06367.qWeightedSqError`, `Papers.arxiv_2210_06367.IsQMinIterateSeq`:
  $Q$-weighted error $\langle x - x_\star, Q(H)(x - x_\star)\rangle$ and $Q$-minimization
  recursion.
- `Papers.arxiv_2210_06367.qHeavyBallSeq`: general $Q$-adaptive Heavy-ball sequence.
- `Papers.arxiv_2210_06367.polyakHeavyBallSeq`: Polyak-step adaptive Heavy-ball algorithm.

## Source correspondence

- Eq. (1), Section 1 (`main.tex` lines 122–125).
- Eqs. (3)–(4) & Algorithm 1, Section 1 (lines 156–195).
- Eqs. (5)–(6), Section 2.1
  (lines 261–267).
- Eq. (7) ( / ) & Eq. (13), Section 3 (lines 334–356).

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

open scoped InnerProductSpace Matrix

section QuadraticObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, H.toEuclideanLin v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : H j i = H i j := by
    have := congr_fun (congr_fun hH i) j
    simpa using this
  rw [hij]
  ring

/-- Convex quadratic objective
$f(x) = \frac{1}{2}\langle x - x_\star, H(x - x_\star)\rangle + f_\star$
on Euclidean space. -/
noncomputable def quadMinObj (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ + fStar

/-- Gradient vector field $\nabla f(x) = H(x - x_\star)$ of the quadratic objective. -/
noncomputable def quadMinGrad (H : Matrix ι ι ℝ) (xStar x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  H.toEuclideanLin (x - xStar)

/-- Definitional expansion of `quadMinObj`. -/
theorem quadMinObj_def (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadMinObj H xStar fStar x =
      (1 / 2 : ℝ) * ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ + fStar := by rfl

/-- Definitional expansion of `quadMinGrad`. -/
theorem quadMinGrad_def (H : Matrix ι ι ℝ) (xStar x : EuclideanSpace ℝ ι) :
    quadMinGrad H xStar x = H.toEuclideanLin (x - xStar) := by rfl

/-- Evaluation of `quadMinObj` at `xStar` equals `fStar`. -/
@[simp] theorem quadMinObj_self (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) :
    quadMinObj H xStar fStar xStar = fStar := by
  simp [quadMinObj_def]

/-- Evaluation of `quadMinGrad` at `xStar` equals `0`. -/
@[simp] theorem quadMinGrad_self (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    quadMinGrad H xStar xStar = 0 := by
  simp [quadMinGrad_def]

/-- Excess objective value
$f(x) - f_\star = \frac{1}{2}\langle x - x_\star, H(x - x_\star)\rangle$. -/
theorem quadMinObj_sub_fStar_eq (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadMinObj H xStar fStar x - fStar =
      (1 / 2 : ℝ) * ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ := by
  simp [quadMinObj_def]

/-- Twice the excess objective value equals $\langle x - x_\star, H(x - x_\star)\rangle$. -/
theorem two_mul_quadMinObj_sub_fStar (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) (fStar : ℝ)
    (x : EuclideanSpace ℝ ι) :
    2 * (quadMinObj H xStar fStar x - fStar) =
      ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ := by
  rw [quadMinObj_sub_fStar_eq]; ring

/-- For positive semi-definite $H$, `fStar` is a global lower bound of `quadMinObj`. -/
theorem quadMinObj_ge_fStar {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    fStar ≤ quadMinObj H xStar fStar x := by
  have hnonneg : 0 ≤ ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ := by
    have hdot := Matrix.PosSemidef.re_dotProduct_nonneg hH (WithLp.ofLp (x - xStar))
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot
  rw [quadMinObj_def]; linarith

/-- Equivalence between the centered quadratic form and the expanded linear-plus-quadratic form
$\frac{1}{2}\langle x, H x\rangle + \langle h, x\rangle + c$ with $h = -H x_\star$. -/
theorem quadMinObj_eq_linear_form {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    quadMinObj H xStar fStar x =
      (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪-(H.toEuclideanLin xStar), x⟫_ℝ +
        (fStar + (1 / 2 : ℝ) * ⟪xStar, H.toEuclideanLin xStar⟫_ℝ) := by
  have hsymm : ⟪xStar, H.toEuclideanLin x⟫_ℝ = ⟪x, H.toEuclideanLin xStar⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hH, real_inner_comm]
  rw [quadMinObj_def, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm,
    inner_neg_left, real_inner_comm (H.toEuclideanLin xStar) x]
  ring

/-- Fréchet gradient of `quadMinObj` for Hermitian (symmetric) $H$. -/
theorem hasGradientAt_quadMinObj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadMinObj H xStar fStar) (quadMinGrad H xStar x) x := by
  have hobj : quadMinObj H xStar fStar =
      fun y ↦ Optimization.quadObj H (H.toEuclideanLin xStar) y +
        (fStar + (1 / 2 : ℝ) * ⟪xStar, H.toEuclideanLin xStar⟫_ℝ) := by
    ext y
    rw [quadMinObj_eq_linear_form hH, Optimization.quadObj_def, inner_neg_left]
    ring
  rw [hobj, quadMinGrad_def, map_sub]
  exact (Optimization.hasGradientAt_quadObj hH (H.toEuclideanLin xStar) x).add_const _

/-- Exact formula `gradient (quadMinObj H xStar fStar) x = quadMinGrad H xStar x`. -/
theorem gradient_quadMinObj {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    gradient (quadMinObj H xStar fStar) x = quadMinGrad H xStar x :=
  (hasGradientAt_quadMinObj hH xStar fStar x).gradient

/-- Inner product of two gradients $\langle \nabla f(x), \nabla f(y)\rangle =
\langle x - x_\star, H^2(y - x_\star)\rangle$ for symmetric $H$. -/
theorem inner_quadMinGrad_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (xStar x y : EuclideanSpace ℝ ι) :
    ⟪quadMinGrad H xStar x, quadMinGrad H xStar y⟫_ℝ =
      ⟪x - xStar, (H ^ 2).toEuclideanLin (y - xStar)⟫_ℝ := by
  rw [quadMinGrad_def, quadMinGrad_def, ← inner_toEuclideanLin_symm hH]
  congr 1
  ext i
  simp [sq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Squared gradient norm $\|\nabla f(x)\|^2 = \langle x - x_\star, H^2(x - x_\star)\rangle$. -/
theorem norm_sq_quadMinGrad_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (xStar x : EuclideanSpace ℝ ι) :
    ‖quadMinGrad H xStar x‖ ^ 2 = ⟪x - xStar, (H ^ 2).toEuclideanLin (x - xStar)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_quadMinGrad_eq hH]

end QuadraticObjective

section FirstOrderAndPolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subspace $\mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_{t-1})\}$ spanned by the
first $t$ gradients. -/
noncomputable def firstOrderSubspace (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (Set.range fun i : Fin t ↦ quadMinGrad H xStar (x i))

/-- Definitional expansion of `firstOrderSubspace`. -/
theorem firstOrderSubspace_def (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    firstOrderSubspace H xStar x t =
      Submodule.span ℝ (Set.range fun i : Fin t ↦ quadMinGrad H xStar (x i)) := by rfl

/-- At `t = 0`, `firstOrderSubspace` is `⊥`. -/
@[simp] theorem firstOrderSubspace_zero (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) :
    firstOrderSubspace H xStar x 0 = ⊥ := by
  simp [firstOrderSubspace_def]

/-- For every `i < t`,
$\nabla f(x_i) \in \mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_{t-1})\}$. -/
theorem quadMinGrad_mem_firstOrderSubspace (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) {i t : ℕ} (hi : i < t) :
    quadMinGrad H xStar (x i) ∈ firstOrderSubspace H xStar x t :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Monotonicity of `firstOrderSubspace` in `t`. -/
theorem firstOrderSubspace_mono (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) {s t : ℕ} (hst : s ≤ t) :
    firstOrderSubspace H xStar x s ≤ firstOrderSubspace H xStar x t := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.1, lt_of_lt_of_le i.2 hst⟩, rfl⟩

/-- Predicate stating that $(x_t)_{t \in \mathbb{N}}$ is a first-order iterate sequence:
$x_t \in x_0 + \mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_{t-1})\}$
for all $t \in \mathbb{N}$. -/
def IsFirstOrderIterateSeq (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, x t - x 0 ∈ firstOrderSubspace H xStar x t

/-- Definitional expansion of `IsFirstOrderIterateSeq`. -/
theorem isFirstOrderIterateSeq_def (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) :
    IsFirstOrderIterateSeq H xStar x ↔ ∀ t : ℕ, x t - x 0 ∈ firstOrderSubspace H xStar x t :=
  Iff.rfl

/-- Sequence of residual polynomials $(P_t)_{t \in \mathbb{N}}$ with $\deg P_0 = 0$,
$\deg P_{t+1} \le 1 + \max_{i \le t} \deg P_i$, and $P_t(0) = 1$. -/
def IsStepwiseResidualPolySeq (P : ℕ → ℝ[X]) : Prop :=
  (P 0).natDegree = 0 ∧
    (∀ t : ℕ, (P (t + 1)).natDegree ≤ 1 + (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree)) ∧
    (∀ t : ℕ, (P t).eval 0 = 1)

/-- Definitional expansion of `IsStepwiseResidualPolySeq`. -/
theorem isStepwiseResidualPolySeq_def (P : ℕ → ℝ[X]) :
    IsStepwiseResidualPolySeq P ↔
      (P 0).natDegree = 0 ∧
        (∀ t : ℕ, (P (t + 1)).natDegree ≤
          1 + (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree)) ∧
        (∀ t : ℕ, (P t).eval 0 = 1) :=
  Iff.rfl

/-- Every polynomial $P_t$ in a `IsStepwiseResidualPolySeq` has degree at most $t$. -/
theorem IsStepwiseResidualPolySeq.natDegree_le {P : ℕ → ℝ[X]}
    (hP : IsStepwiseResidualPolySeq P) : ∀ t : ℕ, (P t).natDegree ≤ t := by
  have hsup : ∀ t : ℕ, (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree) ≤ t := by
    intro t
    induction t with
    | zero => simp [hP.1]
    | succ t ih =>
      rw [Finset.range_add_one, Finset.sup_insert, sup_le_iff]
      refine ⟨?_, ih.trans (Nat.le_succ t)⟩
      calc (P (t + 1)).natDegree
          ≤ 1 + (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree) := hP.2.1 t
        _ ≤ 1 + t := Nat.add_le_add_left ih 1
        _ = t + 1 := Nat.add_comm 1 t
  intro t
  cases t with
  | zero => simp [hP.1]
  | succ t =>
    calc (P (t + 1)).natDegree
        ≤ 1 + (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree) := hP.2.1 t
      _ ≤ 1 + t := Nat.add_le_add_left (hsup t) 1
      _ = t + 1 := Nat.add_comm 1 t

end FirstOrderAndPolynomials

section QMinimizationAndHeavyBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- $Q$-weighted quadratic error $\langle x - x_\star, Q(H)(x - x_\star)\rangle$. -/
noncomputable def qWeightedSqError (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x - xStar, (Polynomial.aeval H.toEuclideanLin Q) (x - xStar)⟫_ℝ

/-- Definitional expansion of `qWeightedSqError`. -/
theorem qWeightedSqError_def (H : Matrix ι ι ℝ) (Q : ℝ[X]) (xStar x : EuclideanSpace ℝ ι) :
    qWeightedSqError H Q xStar x =
      ⟪x - xStar, (Polynomial.aeval H.toEuclideanLin Q) (x - xStar)⟫_ℝ := by rfl

/-- For $Q = 1$, `qWeightedSqError` is the squared Euclidean distance $\|x - x_\star\|^2$. -/
@[simp] theorem qWeightedSqError_one (H : Matrix ι ι ℝ) (xStar x : EuclideanSpace ℝ ι) :
    qWeightedSqError H 1 xStar x = ‖x - xStar‖ ^ 2 := by
  simp [qWeightedSqError_def]

/-- For $Q = X$, `qWeightedSqError` equals
$\langle x - x_\star, H(x - x_\star)\rangle = 2(f(x) - f_\star)$. -/
@[simp] theorem qWeightedSqError_X (H : Matrix ι ι ℝ) (xStar x : EuclideanSpace ℝ ι) :
    qWeightedSqError H X xStar x = ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ := by
  simp [qWeightedSqError_def]

/-- Recursion ( / ): for every
$t \in \mathbb{N}$, $x_{t+1}$ minimizes $\langle x - x_\star, Q(H)(x - x_\star)\rangle$ over
$x_0 + \mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_t)\}$. -/
def IsQMinIterateSeq (H : Matrix ι ι ℝ) (Q : ℝ[X]) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ,
    x (t + 1) - x 0 ∈ firstOrderSubspace H xStar x (t + 1) ∧
      ∀ y : EuclideanSpace ℝ ι, y - x 0 ∈ firstOrderSubspace H xStar x (t + 1) →
        qWeightedSqError H Q xStar (x (t + 1)) ≤ qWeightedSqError H Q xStar y

/-- Definitional expansion of `IsQMinIterateSeq`. -/
theorem isQMinIterateSeq_def (H : Matrix ι ι ℝ) (Q : ℝ[X]) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) :
    IsQMinIterateSeq H Q xStar x ↔
      ∀ t : ℕ,
        x (t + 1) - x 0 ∈ firstOrderSubspace H xStar x (t + 1) ∧
          ∀ y : EuclideanSpace ℝ ι, y - x 0 ∈ firstOrderSubspace H xStar x (t + 1) →
            qWeightedSqError H Q xStar (x (t + 1)) ≤ qWeightedSqError H Q xStar y :=
  Iff.rfl

/-- Adaptive step-size parameter $h_t$ in Eq. for general $Q$. -/
noncomputable def qHeavyBallStepSize (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x - xStar, (Polynomial.aeval H.toEuclideanLin (X * Q)) (x - xStar)⟫_ℝ /
    ⟪x - xStar, (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q)) (x - xStar)⟫_ℝ

/-- Definitional expansion of `qHeavyBallStepSize`. -/
theorem qHeavyBallStepSize_def (H : Matrix ι ι ℝ) (Q : ℝ[X]) (xStar x : EuclideanSpace ℝ ι) :
    qHeavyBallStepSize H Q xStar x =
      ⟪x - xStar, (Polynomial.aeval H.toEuclideanLin (X * Q)) (x - xStar)⟫_ℝ /
        ⟪x - xStar, (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q)) (x - xStar)⟫_ℝ := by rfl

/-- Auxiliary parameter $b_t$ in Eq. for general $Q$. -/
noncomputable def qHeavyBallBeta (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar xPrev xCurr : EuclideanSpace ℝ ι) : ℝ :=
  ⟪xCurr - xStar, (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q)) (xPrev - xStar)⟫_ℝ /
    ⟪xPrev - xStar, (Polynomial.aeval H.toEuclideanLin (X * Q)) (xPrev - xStar)⟫_ℝ

/-- Definitional expansion of `qHeavyBallBeta`. -/
theorem qHeavyBallBeta_def (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar xPrev xCurr : EuclideanSpace ℝ ι) :
    qHeavyBallBeta H Q xStar xPrev xCurr =
      ⟪xCurr - xStar, (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q)) (xPrev - xStar)⟫_ℝ /
        ⟪xPrev - xStar, (Polynomial.aeval H.toEuclideanLin (X * Q)) (xPrev - xStar)⟫_ℝ := by rfl

/-- Adaptive momentum coefficient $m_t = \frac{-b_t h_t}{1 + b_t h_t}$ in
Eq. for general $Q$. -/
noncomputable def qHeavyBallMomentum (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar xPrev xCurr : EuclideanSpace ℝ ι) : ℝ :=
  -(qHeavyBallBeta H Q xStar xPrev xCurr * qHeavyBallStepSize H Q xStar xCurr) /
    (1 + qHeavyBallBeta H Q xStar xPrev xCurr * qHeavyBallStepSize H Q xStar xCurr)

/-- Definitional expansion of `qHeavyBallMomentum`. -/
theorem qHeavyBallMomentum_def (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar xPrev xCurr : EuclideanSpace ℝ ι) :
    qHeavyBallMomentum H Q xStar xPrev xCurr =
      -(qHeavyBallBeta H Q xStar xPrev xCurr * qHeavyBallStepSize H Q xStar xCurr) /
        (1 + qHeavyBallBeta H Q xStar xPrev xCurr * qHeavyBallStepSize H Q xStar xCurr) := by rfl

/-- State-pair trajectory $(x_t, x_{t-1})_{t \in \mathbb{N}}$ of the general $Q$-adaptive
Heavy-ball method, initialized at $(x_0, x_0)$ with $m_0 = 0$. -/
noncomputable def qHeavyBallPair (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₀, x₀)
  | t + 1 =>
    let p := qHeavyBallPair H Q xStar x₀ t
    let h := qHeavyBallStepSize H Q xStar p.1
    let m := if t = 0 then 0 else qHeavyBallMomentum H Q xStar p.2 p.1
    (p.1 - ((1 + m) * h) • quadMinGrad H xStar p.1 + m • (p.1 - p.2), p.1)

/-- Iterate sequence $(x_t)_{t \in \mathbb{N}}$ of the general $Q$-adaptive Heavy-ball method. -/
noncomputable def qHeavyBallSeq (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  (qHeavyBallPair H Q xStar x₀ t).1

/-- Definitional expansion of `qHeavyBallSeq`. -/
theorem qHeavyBallSeq_def (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    qHeavyBallSeq H Q xStar x₀ t = (qHeavyBallPair H Q xStar x₀ t).1 := by rfl

/-- Initial pair `qHeavyBallPair H Q xStar x₀ 0 = (x₀, x₀)`. -/
@[simp] theorem qHeavyBallPair_zero (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) :
    qHeavyBallPair H Q xStar x₀ 0 = (x₀, x₀) := by rfl

/-- Step equation for `qHeavyBallPair H Q xStar x₀ (t + 1)`. -/
theorem qHeavyBallPair_succ (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    qHeavyBallPair H Q xStar x₀ (t + 1) =
      let p := qHeavyBallPair H Q xStar x₀ t
      let h := qHeavyBallStepSize H Q xStar p.1
      let m := if t = 0 then 0 else qHeavyBallMomentum H Q xStar p.2 p.1
      (p.1 - ((1 + m) * h) • quadMinGrad H xStar p.1 + m • (p.1 - p.2), p.1) := by rfl

/-- Initial value `qHeavyBallSeq H Q xStar x₀ 0 = x₀`. -/
@[simp] theorem qHeavyBallSeq_zero (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) :
    qHeavyBallSeq H Q xStar x₀ 0 = x₀ := by rfl

/-- Previous iterate `(qHeavyBallPair H Q xStar x₀ (t + 1)).2 = qHeavyBallSeq H Q xStar x₀ t`. -/
@[simp] theorem qHeavyBallPair_snd_succ (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    (qHeavyBallPair H Q xStar x₀ (t + 1)).2 = qHeavyBallSeq H Q xStar x₀ t := by rfl

/-- First step `qHeavyBallSeq H Q xStar x₀ 1 = x₀ - h_0 • ∇f(x₀)`. -/
theorem qHeavyBallSeq_one (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) :
    qHeavyBallSeq H Q xStar x₀ 1 =
      x₀ - qHeavyBallStepSize H Q xStar x₀ • quadMinGrad H xStar x₀ := by
  simp [qHeavyBallSeq, qHeavyBallPair]

/-- Recurrence relation for `qHeavyBallSeq H Q xStar x₀ (t + 2)` (`t ≥ 1`). -/
theorem qHeavyBallSeq_succ_succ (H : Matrix ι ι ℝ) (Q : ℝ[X])
    (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    let xCurr := qHeavyBallSeq H Q xStar x₀ (t + 1)
    let xPrev := qHeavyBallSeq H Q xStar x₀ t
    let h := qHeavyBallStepSize H Q xStar xCurr
    let m := qHeavyBallMomentum H Q xStar xPrev xCurr
    qHeavyBallSeq H Q xStar x₀ (t + 2) =
      xCurr - ((1 + m) * h) • quadMinGrad H xStar xCurr + m • (xCurr - xPrev) := by
  simp [qHeavyBallSeq, qHeavyBallPair]

/-- Polyak-type step-size $h_t = \frac{2(f(x_t) - f_\star)}{\|\nabla f(x_t)\|^2}$ in
Eq. and Algorithm 1. -/
noncomputable def polyakHeavyBallStepSize (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  2 * (quadMinObj H xStar fStar x - fStar) / ‖quadMinGrad H xStar x‖ ^ 2

/-- Definitional expansion of `polyakHeavyBallStepSize`. -/
theorem polyakHeavyBallStepSize_def (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    polyakHeavyBallStepSize H xStar fStar x =
      2 * (quadMinObj H xStar fStar x - fStar) / ‖quadMinGrad H xStar x‖ ^ 2 := by rfl

/-- Adaptive Polyak-step Heavy-ball momentum coefficient $m_t$ in
Eq. and Algorithm 1. -/
noncomputable def polyakHeavyBallMomentum (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (xPrev xCurr : EuclideanSpace ℝ ι) : ℝ :=
  (-(quadMinObj H xStar fStar xCurr - fStar) *
      ⟪quadMinGrad H xStar xCurr, quadMinGrad H xStar xPrev⟫_ℝ) /
    ((quadMinObj H xStar fStar xPrev - fStar) * ‖quadMinGrad H xStar xCurr‖ ^ 2 +
      (quadMinObj H xStar fStar xCurr - fStar) *
        ⟪quadMinGrad H xStar xCurr, quadMinGrad H xStar xPrev⟫_ℝ)

/-- Definitional expansion of `polyakHeavyBallMomentum`. -/
theorem polyakHeavyBallMomentum_def (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (xPrev xCurr : EuclideanSpace ℝ ι) :
    polyakHeavyBallMomentum H xStar fStar xPrev xCurr =
      (-(quadMinObj H xStar fStar xCurr - fStar) *
          ⟪quadMinGrad H xStar xCurr, quadMinGrad H xStar xPrev⟫_ℝ) /
        ((quadMinObj H xStar fStar xPrev - fStar) * ‖quadMinGrad H xStar xCurr‖ ^ 2 +
          (quadMinObj H xStar fStar xCurr - fStar) *
            ⟪quadMinGrad H xStar xCurr, quadMinGrad H xStar xPrev⟫_ℝ) := by rfl

/-- State-pair trajectory $(x_t, x_{t-1})_{t \in \mathbb{N}}$ of Algorithm 1. -/
noncomputable def polyakHeavyBallPair (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₀, x₀)
  | t + 1 =>
    let p := polyakHeavyBallPair H xStar fStar x₀ t
    let h := polyakHeavyBallStepSize H xStar fStar p.1
    let m := if t = 0 then 0 else polyakHeavyBallMomentum H xStar fStar p.2 p.1
    (p.1 - ((1 + m) * h) • quadMinGrad H xStar p.1 + m • (p.1 - p.2), p.1)

/-- Iterate sequence $(x_t)_{t \in \mathbb{N}}$ generated by Algorithm 1. -/
noncomputable def polyakHeavyBallSeq (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  (polyakHeavyBallPair H xStar fStar x₀ t).1

/-- Definitional expansion of `polyakHeavyBallSeq`. -/
theorem polyakHeavyBallSeq_def (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    polyakHeavyBallSeq H xStar fStar x₀ t = (polyakHeavyBallPair H xStar fStar x₀ t).1 := by rfl

/-- Initial pair `polyakHeavyBallPair H xStar fStar x₀ 0 = (x₀, x₀)`. -/
@[simp] theorem polyakHeavyBallPair_zero (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    polyakHeavyBallPair H xStar fStar x₀ 0 = (x₀, x₀) := by rfl

/-- Step equation for `polyakHeavyBallPair H xStar fStar x₀ (t + 1)`. -/
theorem polyakHeavyBallPair_succ (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    polyakHeavyBallPair H xStar fStar x₀ (t + 1) =
      let p := polyakHeavyBallPair H xStar fStar x₀ t
      let h := polyakHeavyBallStepSize H xStar fStar p.1
      let m := if t = 0 then 0 else polyakHeavyBallMomentum H xStar fStar p.2 p.1
      (p.1 - ((1 + m) * h) • quadMinGrad H xStar p.1 + m • (p.1 - p.2), p.1) := by rfl

/-- Initial value `polyakHeavyBallSeq H xStar fStar x₀ 0 = x₀`. -/
@[simp] theorem polyakHeavyBallSeq_zero (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    polyakHeavyBallSeq H xStar fStar x₀ 0 = x₀ := by rfl

/-- First step of Algorithm 1: $x_1 = x_0 - h_0 \nabla f(x_0)$. -/
theorem polyakHeavyBallSeq_one (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    polyakHeavyBallSeq H xStar fStar x₀ 1 =
      x₀ - polyakHeavyBallStepSize H xStar fStar x₀ • quadMinGrad H xStar x₀ := by
  simp [polyakHeavyBallSeq, polyakHeavyBallPair]

/-- Recurrence step of Algorithm 1 for $t + 2$ (`t ≥ 1`). -/
theorem polyakHeavyBallSeq_succ_succ (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    let xCurr := polyakHeavyBallSeq H xStar fStar x₀ (t + 1)
    let xPrev := polyakHeavyBallSeq H xStar fStar x₀ t
    let h := polyakHeavyBallStepSize H xStar fStar xCurr
    let m := polyakHeavyBallMomentum H xStar fStar xPrev xCurr
    polyakHeavyBallSeq H xStar fStar x₀ (t + 2) =
      xCurr - ((1 + m) * h) • quadMinGrad H xStar xCurr + m • (xCurr - xPrev) := by
  simp [polyakHeavyBallSeq, polyakHeavyBallPair]

end QMinimizationAndHeavyBall

end Papers.arxiv_2210_06367
