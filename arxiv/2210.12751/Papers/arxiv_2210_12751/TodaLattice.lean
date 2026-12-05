module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Ivan, "A general method for
   stability controllability in the theory of fractional-order differential systems",
   arXiv:2210.12751, https://arxiv.org/abs/2210.12751. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12751.GeneralMethod
public import PaperLib.Analysis.FractionalCalculus.CaputoExistence

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The 2-Dimensional Fractional-Order Toda Lattice with One Linear Control

Formalizes Section 3 of Gheorghe Ivan, "A general method for stability controllability in the
theory of fractional-order differential systems" (`arXiv:2210.12751`, `main.tex` L159--280):

- The $n$-dimensional classical and fractional Toda lattice `(3.1)`--`(3.2)` (`todaNDimField`,
  `IsClassicalTodaSol`, `IsFractionalTodaSol`) on $\mathbb{R}^{2n-1}$.
- The controlled 2-dimensional fractional Toda lattice `(3.3)`--`(3.4)` and `(3.6)`
  (`toda2DField`) and its link to `todaNDimField 2`.
- Matrix representation `(3.5)` (`todaMatrixA`, `todaMatrixB`): refutation of the literal
  quadratic second term `x^3 B x`, repaired affine-matrix identity `x^1 A x + B x`, and
  concrete counterexamples to the proof inequalities `(b)` and `(d)` (`main.tex` L224, L230).
- **Proposition 3.1** (`main.tex` L212--234): $C^\infty$ smoothness, local and global existence
  and uniqueness of strong Caputo solutions on $[0, \infty)$ for all $k \in \mathbb{R}$,
  $q \in (0, 1)$, and $x_0 \in \mathbb{R}^3$ via a weighted quadratic Lyapunov a priori bound.
- **Proposition 3.2** (`main.tex` L240--249): complete determination of the equilibrium family
  $E = \{e_m = (0, m, 0) : m \in \mathbb{R}\}$ for $k \neq 0$.
- **Proposition 3.3** (`main.tex` L257--279): exact Jacobian `J(e_m, k) = diag(-m, 0, -k)`,
  characteristic polynomial $-\lambda(\lambda+m)(\lambda+k)$, repaired instability for
  $m < 0 \lor k < 0$, positive Lyapunov stability for $m \ge 0$ and $k > 0$, and refutation of
  the literal claim that every $e_m$ is unstable.

## Main declarations

- `Papers.arxiv_2210_12751.todaNDimField`, `Papers.arxiv_2210_12751.toda2DField`.
- `Papers.arxiv_2210_12751.toda2DField_eq_matrix_form_repaired`,
  `Papers.arxiv_2210_12751.toda2D_matrixForm_literal_refuted`,
  `Papers.arxiv_2210_12751.prop_3_1_proof_bound_b_refuted`,
  `Papers.arxiv_2210_12751.prop_3_1_proof_bound_d_refuted`.
- `Papers.arxiv_2210_12751.prop_3_1_local_existsUnique`,
  `Papers.arxiv_2210_12751.prop_3_1_global_existsUnique`.
- `Papers.arxiv_2210_12751.todaEquilibrium`, `Papers.arxiv_2210_12751.prop_3_2`.
- `Papers.arxiv_2210_12751.prop_3_3_repaired_unstable`,
  `Papers.arxiv_2210_12751.prop_3_3_nonneg_lyapunovStable`,
  `Papers.arxiv_2210_12751.prop_3_3_literal_refuted`,
  `Papers.arxiv_2210_12751.toda2D_nonvacuity`.

## Source correspondence

* `main.tex` Section 3 (L159--280):
  - Eq. `(3.1)`--`(3.2)` (L161--176): `todaXCoord`, `todaYCoord`, `todaNDimField`,
    `IsClassicalTodaSol`, `IsFractionalTodaSol`.
  - Eq. `(3.3)`--`(3.4)` and `(3.6)` (L177--192, L236--239): `toda2DField`,
    `toda2DField_eq_todaNDimField_add`.
  - Eq. `(3.5)` (L193--211): `todaMatrixA`, `todaMatrixB`, `toda2DField_eq_matrix_form_repaired`,
    `toda2D_matrixForm_literal_refuted`.
  - Proposition 3.1 (L212--234): `prop_3_1_proof_bound_b_refuted`,
    `prop_3_1_proof_bound_d_refuted`, `prop_3_1_local_existsUnique`,
    `prop_3_1_global_existsUnique`.
  - Proposition 3.2 (L240--249): `todaEquilibrium`, `isEquilibrium_toda2DField_equilibrium`,
    `prop_3_2`.
  - Proposition 3.3 (L257--279): `toda2DJacobian`, `jacobianAt_toda2DField_equilibrium`,
    `det_sub_smul_one_toda2DField_equilibrium`, `charpoly_toda2DField_equilibrium`,
    `prop_3_3_repaired_unstable`, `prop_3_3_nonneg_lyapunovStable`,
    `prop_3_3_literal_refuted`.

## Formalization Notes

See `README.md#formalization-notes` for details on the literal `(3.5)` matrix term
$x^3 B x$, the missing $\|A\|$ factors in Proposition 3.1's proof bounds `(b)` and `(d)`, and
the false instability claim for $e_m$ when $m \ge 0$ and $k > 0$ in Proposition 3.3.
-/

public section

namespace Papers.arxiv_2210_12751

open Filter Matrix MeasureTheory Set
open scoped ContDiff NNReal Real Topology

section NDimToda

/-- Boundary-extended $x$-coordinate $x^k$ ($0 \le k \le n$) for a state vector
`z : EuclideanSpace ℝ (Fin (2 * n - 1))`, satisfying $x^0 = x^n = 0$. -/
def todaXCoord (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) (k : ℕ) : ℝ :=
  if _ : 0 < k then
    if _ : k < n then z ⟨k - 1, by omega⟩ else 0
  else 0

/-- Definitional unfolding of `todaXCoord`. -/
lemma todaXCoord_def (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) (k : ℕ) :
    todaXCoord n z k = if _ : 0 < k then if _ : k < n then z ⟨k - 1, by omega⟩ else 0 else 0 :=
  by rfl

@[simp] theorem todaXCoord_zero (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) :
    todaXCoord n z 0 = 0 := by
  simp [todaXCoord_def]

@[simp] theorem todaXCoord_self (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) :
    todaXCoord n z n = 0 := by
  simp [todaXCoord_def]

/-- The $y^j$-coordinate ($1 \le j \le n$) for a state vector
`z : EuclideanSpace ℝ (Fin (2 * n - 1))`. -/
def todaYCoord (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) (j : ℕ) : ℝ :=
  if _ : 0 < j then
    if _ : j ≤ n then z ⟨(n - 1) + (j - 1), by omega⟩ else 0
  else 0

/-- Definitional unfolding of `todaYCoord`. -/
lemma todaYCoord_def (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) (j : ℕ) :
    todaYCoord n z j =
      if _ : 0 < j then if _ : j ≤ n then z ⟨(n - 1) + (j - 1), by omega⟩ else 0 else 0 :=
  by rfl

/-- Vector field on $\mathbb{R}^{2n-1}$ for the $n$-dimensional Toda lattice, storing
$x^1, \dots, x^{n-1}$ at indices `0 .. n - 2` and $y^1, \dots, y^n$ at indices
`n - 1 .. 2 * n - 2`. -/
def todaNDimField (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) :
    EuclideanSpace ℝ (Fin (2 * n - 1)) :=
  WithLp.toLp 2 fun idx ↦
    if _ : idx.1 < n - 1 then
      let i := idx.1 + 1
      todaXCoord n z i * (todaYCoord n z (i + 1) - todaYCoord n z i)
    else
      let j := idx.1 - (n - 1) + 1
      2 * (todaXCoord n z j ^ 2 - todaXCoord n z (j - 1) ^ 2)

/-- Definitional unfolding of `todaNDimField`. -/
lemma todaNDimField_def (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n - 1))) :
    todaNDimField n z = WithLp.toLp 2 fun idx ↦
      if _ : idx.1 < n - 1 then
        let i := idx.1 + 1
        todaXCoord n z i * (todaYCoord n z (i + 1) - todaYCoord n z i)
      else
        let j := idx.1 - (n - 1) + 1
        2 * (todaXCoord n z j ^ 2 - todaXCoord n z (j - 1) ^ 2) := by rfl

/-- Classical $n$-dimensional Toda lattice trajectory $\dot{z} = F(z)$. -/
def IsClassicalTodaSol (n : ℕ) (z : ℝ → EuclideanSpace ℝ (Fin (2 * n - 1))) : Prop :=
  ∀ t : ℝ, HasDerivAt z (todaNDimField n (z t)) t

/-- Fractional $n$-dimensional Toda lattice trajectory ${}^C D_{0^+}^q z = F(z)$. -/
def IsFractionalTodaSol (q : ℝ) (n : ℕ) (z : ℝ → EuclideanSpace ℝ (Fin (2 * n - 1))) : Prop :=
  ODE.IsCaputoGlobalSol q (todaNDimField n) z

/-- Definitional unfolding of `IsClassicalTodaSol`. -/
lemma isClassicalTodaSol_def (n : ℕ) (z : ℝ → EuclideanSpace ℝ (Fin (2 * n - 1))) :
    IsClassicalTodaSol n z = (∀ t : ℝ, HasDerivAt z (todaNDimField n (z t)) t) := by rfl

/-- Definitional unfolding of `IsFractionalTodaSol`. -/
lemma isFractionalTodaSol_def (q : ℝ) (n : ℕ) (z : ℝ → EuclideanSpace ℝ (Fin (2 * n - 1))) :
    IsFractionalTodaSol q n z = ODE.IsCaputoGlobalSol q (todaNDimField n) z := by rfl

/-- $x^i$-coordinate formula ($1 \le i < n$) for the $n$-dimensional Toda vector field. -/
theorem todaNDimField_x_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n - 1)))
    {i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    todaNDimField n z ⟨i - 1, by omega⟩ =
      todaXCoord n z i * (todaYCoord n z (i + 1) - todaYCoord n z i) := by
  rw [todaNDimField_def]
  have hlt : i - 1 < n - 1 := by omega
  simp [hlt, show i - 1 + 1 = i by omega]

/-- $y^j$-coordinate formula ($1 \le j \le n$) for the $n$-dimensional Toda vector field. -/
theorem todaNDimField_y_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n - 1)))
    {j : ℕ} (hj0 : 0 < j) (hjn : j ≤ n) :
    todaNDimField n z ⟨(n - 1) + (j - 1), by omega⟩ =
      2 * (todaXCoord n z j ^ 2 - todaXCoord n z (j - 1) ^ 2) := by
  rw [todaNDimField_def]
  have hge : ¬ ((n - 1) + (j - 1) < n - 1) := by omega
  simp [hge, Nat.sub_add_cancel hj0]

end NDimToda

section Toda2DDefinition

/-- Vector field `f` of the 2-dimensional fractional-order Toda lattice with one linear control
parameter $k$, in coordinates $x = (x^1, y^1, y^2) = (x^1, x^2, x^3)$. -/
def toda2DField (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 * (-x 1 + x 2), 2 * x 0 ^ 2, -2 * x 0 ^ 2 - k * x 2]

/-- Definitional unfolding of `toda2DField`. -/
lemma toda2DField_def (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DField k x =
      WithLp.toLp 2 ![x 0 * (-x 1 + x 2), 2 * x 0 ^ 2, -2 * x 0 ^ 2 - k * x 2] := by rfl

@[simp] theorem toda2DField_apply_zero (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DField k x 0 = x 0 * (-x 1 + x 2) := by
  rw [toda2DField_def]; rfl

@[simp] theorem toda2DField_apply_one (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DField k x 1 = 2 * x 0 ^ 2 := by
  rw [toda2DField_def]; rfl

@[simp] theorem toda2DField_apply_two (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DField k x 2 = -2 * x 0 ^ 2 - k * x 2 := by
  rw [toda2DField_def]; rfl

/-- The controlled 2D Toda vector field equals `todaNDimField 2` perturbed by the single
linear control `-k * x 2` along the third coordinate axis. -/
theorem toda2DField_eq_todaNDimField_add (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DField k x = todaNDimField 2 x + WithLp.toLp 2 ![0, 0, -k * x 2] := by
  ext i
  fin_cases i
  · have h0 : todaNDimField 2 x 0 = x 0 * (-x 1 + x 2) := by
      have hx := todaNDimField_x_apply (n := 2) x zero_lt_one (by decide)
      rw [todaXCoord_def, todaYCoord_def, todaYCoord_def] at hx
      simp only [Nat.zero_lt_succ, dite_true, Nat.one_lt_ofNat, Nat.reduceAdd, Nat.le_refl,
        eq_true (by decide : (1 : ℕ) ≤ 2)] at hx
      change todaNDimField 2 x 0 = x 0 * (x 2 - x 1) at hx
      rw [hx]; ring
    simp [h0]
  · simp [todaNDimField_def, todaXCoord_def]
  · simp [todaNDimField_def, todaXCoord_def]; ring

/-- Quadratic coefficient matrix $A$ in the matrix form of the controlled 2D Toda lattice. -/
def todaMatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 1], ![2, 0, 0], ![-2, 0, 0]]

/-- Linear control matrix $B$ in the matrix form of the controlled 2D Toda lattice. -/
def todaMatrixB (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, -k]]

/-- Definitional unfolding of `todaMatrixA`. -/
lemma todaMatrixA_def :
    todaMatrixA = Matrix.of ![![0, -1, 1], ![2, 0, 0], ![-2, 0, 0]] := by rfl

/-- Definitional unfolding of `todaMatrixB`. -/
lemma todaMatrixB_def (k : ℝ) :
    todaMatrixB k = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, -k]] := by rfl

/-- Repaired affine-matrix representation of the controlled 2D Toda vector field:
$f(x) = x^1 A x + B x$. -/
theorem toda2DField_eq_matrix_form_repaired (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DField k x = x 0 • todaMatrixA.toEuclideanLin x + (todaMatrixB k).toEuclideanLin x := by
  ext i
  fin_cases i
  · simp [todaMatrixA_def, todaMatrixB_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]
  · simp [todaMatrixA_def, todaMatrixB_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [todaMatrixA_def, todaMatrixB_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring

/-- **Refutation of the quadratic matrix representation $x^1 A x + x^3 B x$**: for every
nonzero $k \ne 0$, $x^1 A x + x^3 B x$ produces $-k (x^3)^2$ rather than $-k x^3$ in row 3, so
it disagrees with `toda2DField k` (witnessed at $x = (0, 0, 2)$). -/
theorem toda2D_matrixForm_literal_refuted {k : ℝ} (hk : k ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin 3),
      x 0 • todaMatrixA.toEuclideanLin x + x 2 • (todaMatrixB k).toEuclideanLin x ≠
        toda2DField k x := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 2]
  refine ⟨x, fun h ↦ ?_⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp [x, todaMatrixA_def, todaMatrixB_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.vecHead, Matrix.vecTail] at h2
  exact hk (by linarith)

end Toda2DDefinition

section RegularityAndExistence

private lemma toEuclideanLin_norm_sq_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin v‖ ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs : (∑ j : Fin n, M i j * v j) ^ 2 ≤ (∑ j : Fin n, M i j ^ 2) * ∑ j : Fin n, v j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hcs

private lemma toEuclideanLin_opNorm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖M.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn]
    exact toEuclideanLin_norm_sq_le M v
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Counterexample to the matrix-quadratic bound**
$\|x^1 A x - y^1 A y\| \le (\|A\| + |y^1|) \|x - y\|$: fails at $x = (100, 0, 0)$,
$y = (99, 0, 0)$, both for $\|A\| = \sqrt{10}$ (Frobenius norm) and for the Euclidean operator
norm $\|A\|_{\mathrm{op}}$. -/
theorem prop_3_1_proof_bound_b_refuted :
    ∃ x y : EuclideanSpace ℝ (Fin 3),
      (Real.sqrt 10 + |y 0|) * ‖x - y‖ <
        ‖x 0 • todaMatrixA.toEuclideanLin x - y 0 • todaMatrixA.toEuclideanLin y‖ ∧
      (‖todaMatrixA.toEuclideanLin.toContinuousLinearMap‖ + |y 0|) * ‖x - y‖ <
        ‖x 0 • todaMatrixA.toEuclideanLin x - y 0 • todaMatrixA.toEuclideanLin y‖ := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![99, 0, 0]
  have hxy : ‖x - y‖ = 1 := by
    have hnsq : ‖x - y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [x, y]; norm_num
    nlinarith [norm_nonneg (x - y)]
  have hy0 : |y 0| = 99 := by simp [y]
  have hgsq : 398 ^ 2 ≤
      ‖x 0 • todaMatrixA.toEuclideanLin x - y 0 • todaMatrixA.toEuclideanLin y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [x, y, todaMatrixA_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecHead]
    norm_num
  have hg_gt : 398 ≤
      ‖x 0 • todaMatrixA.toEuclideanLin x - y 0 • todaMatrixA.toEuclideanLin y‖ := by
    have hnn :=
      norm_nonneg (x 0 • todaMatrixA.toEuclideanLin x - y 0 • todaMatrixA.toEuclideanLin y)
    nlinarith [hnn]
  have hsqrt : Real.sqrt 10 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hop : ‖todaMatrixA.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt 10 := by
    refine (toEuclideanLin_opNorm_le todaMatrixA).trans_eq ?_
    congr 1
    simp [todaMatrixA_def, Fin.sum_univ_three]
    norm_num
  refine ⟨x, y, ?_, ?_⟩
  · rw [hxy, hy0, mul_one]; linarith
  · rw [hxy, hy0, mul_one]; linarith

/-- **Counterexample to the box Lipschitz bound $\sqrt{10} + |k| + 2(\|x_0\| + \delta)$**: for any
$k \in \mathbb{R}$, on the box $D$ around $x_0 = (|k| + 1000, 0, 0)$ with $\delta = 1$,
$L = \sqrt{10} + |k| + 2(\|x_0\| + \delta)$ underestimates the true Lipschitz ratio of
`toda2DField k`. -/
theorem prop_3_1_proof_bound_d_refuted (k : ℝ) :
    ∃ (x₀ x y : EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ ∧
      (∀ i, x i ∈ Icc (x₀ i - δ) (x₀ i + δ)) ∧
      (∀ i, y i ∈ Icc (x₀ i - δ) (x₀ i + δ)) ∧
      (Real.sqrt 10 + |k| + 2 * (‖x₀‖ + δ)) * ‖x - y‖ <
        ‖toda2DField k x - toda2DField k y‖ := by
  let R : ℝ := |k| + 1000
  have hR : 1000 ≤ R := by linarith [abs_nonneg k]
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R - 1, 0, 0]
  have hx0_norm : ‖x₀‖ = R := by
    have hnsq : ‖x₀‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [x₀]
    nlinarith [norm_nonneg x₀]
  have hxy_norm : ‖x₀ - y‖ = 1 := by
    have hnsq : ‖x₀ - y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [x₀, y]
    nlinarith [norm_nonneg (x₀ - y)]
  have hfsq : ‖toda2DField k x₀ - toda2DField k y‖ ^ 2 = 8 * (2 * R - 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [x₀, y]
    ring
  have hf_ge : 5 * R ≤ ‖toda2DField k x₀ - toda2DField k y‖ := by
    have hsq : (5 * R) ^ 2 ≤ ‖toda2DField k x₀ - toda2DField k y‖ ^ 2 := by
      rw [hfsq]
      nlinarith [hR]
    nlinarith [norm_nonneg (toda2DField k x₀ - toda2DField k y)]
  have hsqrt : Real.sqrt 10 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨x₀, x₀, y, 1, zero_lt_one, fun i ↦ by fin_cases i <;> simp [x₀],
    fun i ↦ by fin_cases i <;> simp [x₀, y]; linarith, ?_⟩
  rw [hxy_norm, hx0_norm, mul_one]
  linarith [abs_nonneg k]

/-- Explicit Jacobian matrix `J(x, k)` of the 2-dimensional controlled Toda vector field. -/
def toda2DJacobian (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-x 1 + x 2, -x 0, x 0], ![4 * x 0, 0, 0], ![-4 * x 0, 0, -k]]

/-- Definitional unfolding of `toda2DJacobian`. -/
lemma toda2DJacobian_def (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toda2DJacobian k x =
      Matrix.of ![![-x 1 + x 2, -x 0, x 0], ![4 * x 0, 0, 0], ![-4 * x 0, 0, -k]] := by rfl

/-- Explicit Fréchet derivative of `toda2DField k` at every point `x`. -/
theorem toda2DField_hasFDerivAt (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (toda2DField k) (toda2DJacobian k x).toEuclideanLin.toContinuousLinearMap x := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hp : ∀ i z, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) (p i) z := fun i z ↦
    (p i).hasFDerivAt
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0 * (-w 1 + w 2))
      ((-x 1 + x 2) • p 0 + (-x 0) • p 1 + x 0 • p 2) x := by
    have hlin := ((hp 1 x).neg).add (hp 2 x)
    have hmul := (hp 0 x).mul hlin
    convert hmul using 1
    ext v; simp [p]; ring
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ 2 * w 0 ^ 2)
      ((4 * x 0) • p 0) x := by
    have hpow := ((hp 0 x).pow 2).const_mul 2
    convert hpow using 1
    ext v; simp [p]; ring
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * w 0 ^ 2 - k * w 2)
      ((-4 * x 0) • p 0 + (-k) • p 2) x := by
    have hpow := ((hp 0 x).pow 2).const_mul (-2 : ℝ)
    have hk2 := (hp 2 x).const_mul k
    convert hpow.sub hk2 using 1
    ext v; simp [p]; ring
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasFDerivAt (fun w i ↦ toda2DField k w i)
      (ContinuousLinearMap.pi
        ![(-x 1 + x 2) • p 0 + (-x 0) • p 1 + x 0 • p 2,
          (4 * x 0) • p 0,
          (-4 * x 0) • p 0 + (-k) • p 2]) x := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hcomp := (e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x hpi
  have heq : toda2DField k = fun w ↦ e (fun i ↦ toda2DField k w i) := by
    ext w i; simp [e]
  rw [heq]
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [e, p, toda2DJacobian_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]; ring

/-- Exact Jacobian identity `jacobianAt (toda2DField k) x = toda2DJacobian k x`. -/
theorem jacobianAt_toda2DField (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianAt (toda2DField k) x = toda2DJacobian k x :=
  jacobianAt_eq_of_hasFDerivAt (toda2DField_hasFDerivAt k x)

/-- Smoothness ($C^\infty$) of the controlled 2-dimensional Toda vector field `toda2DField k`. -/
theorem toda2DField_contDiff (k : ℝ) : ContDiff ℝ ∞ (toda2DField k) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ toda2DField k x 0 := by
    change ContDiff ℝ ∞ fun x ↦ p 0 x * (-p 1 x + p 2 x)
    exact (p 0).contDiff.mul (((p 1).contDiff.neg).add (p 2).contDiff)
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ toda2DField k x 1 := by
    change ContDiff ℝ ∞ fun x ↦ 2 * p 0 x ^ 2
    exact contDiff_const.mul ((p 0).contDiff.pow 2)
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ toda2DField k x 2 := by
    change ContDiff ℝ ∞ fun x ↦ -2 * p 0 x ^ 2 - k * p 2 x
    exact (contDiff_const.mul ((p 0).contDiff.pow 2)).sub (contDiff_const.mul (p 2).contDiff)
  have hcoord :
      ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ toda2DField k x i := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hpi : ContDiff ℝ ∞ (fun x i ↦ toda2DField k x i) := contDiff_pi.mpr hcoord
  have heq : toda2DField k =
      fun x ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i ↦ toda2DField k x i) := by
    ext x i; simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using h

/-- `toda2DField k` is Lipschitz on every closed ball `closedBall 0 R`. -/
theorem toda2DField_lipschitzOn_closedBall (k R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (toda2DField k) (Metric.closedBall 0 R) := by
  let C : ℝ := 10 * max R 0 + |k| + 1
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (toda2DField_hasFDerivAt k z).hasFDerivWithinAt) (fun z hz ↦ ?_) hy hx
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hzR : ‖z‖ ≤ max R 0 := hz.trans (le_max_left R 0)
  have hz0 : |z 0| ≤ max R 0 := (abs_coord_le_norm z 0).trans hzR
  have hz1 : |z 1| ≤ max R 0 := (abs_coord_le_norm z 1).trans hzR
  have hz2 : |z 2| ≤ max R 0 := (abs_coord_le_norm z 2).trans hzR
  refine (toEuclideanLin_opNorm_le (toda2DJacobian k z)).trans ?_
  change Real.sqrt _ ≤ C
  rw [Real.sqrt_le_left hC]
  simp only [toda2DJacobian_def, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (-z 1 + z 2) ^ 2 ≤ (2 * max R 0) ^ 2 := by
    have hab : |-z 1 + z 2| ≤ 2 * max R 0 := (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    nlinarith [sq_abs (-z 1 + z 2), abs_nonneg (-z 1 + z 2), le_max_right R 0]
  have h2 : (-z 0) ^ 2 + z 0 ^ 2 ≤ 2 * (max R 0) ^ 2 := by
    nlinarith [sq_abs (z 0), abs_nonneg (z 0), le_max_right R 0]
  have h3 : (4 * z 0) ^ 2 + (-4 * z 0) ^ 2 ≤ 32 * (max R 0) ^ 2 := by
    nlinarith [sq_abs (z 0), abs_nonneg (z 0), le_max_right R 0]
  have h4 : (-k) ^ 2 ≤ |k| ^ 2 := by rw [neg_sq, sq_abs]
  nlinarith [le_max_right R 0, abs_nonneg k]

/-- The derivative `x ↦ (toda2DJacobian k x).toEuclideanLin.toContinuousLinearMap` is Lipschitz
on every closed ball `closedBall 0 R`. -/
theorem toda2DJacobian_lipschitzOn_closedBall (k R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun x ↦ (toda2DJacobian k x).toEuclideanLin.toContinuousLinearMap)
      (Metric.closedBall 0 R) := by
  refine ⟨⟨10, by norm_num⟩, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have hsub : (toda2DJacobian k x).toEuclideanLin - (toda2DJacobian k y).toEuclideanLin =
      (toda2DJacobian k x - toda2DJacobian k y).toEuclideanLin := by
    ext v i; simp
  rw [hsub]
  refine (toEuclideanLin_opNorm_le _).trans ?_
  change Real.sqrt _ ≤ (10 : ℝ) * ‖x - y‖
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Matrix.sub_apply, toda2DJacobian_def, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 : (x 0 - y 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have ha : |x 0 - y 0| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 0
    nlinarith [sq_abs (x 0 - y 0), abs_nonneg (x 0 - y 0), norm_nonneg (x - y)]
  have h1 : (x 1 - y 1) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have ha : |x 1 - y 1| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 1
    nlinarith [sq_abs (x 1 - y 1), abs_nonneg (x 1 - y 1), norm_nonneg (x - y)]
  have h2 : (x 2 - y 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have ha : |x 2 - y 2| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 2
    nlinarith [sq_abs (x 2 - y 2), abs_nonneg (x 2 - y 2), norm_nonneg (x - y)]
  have hdiff : ((-x 1 + x 2) - (-y 1 + y 2)) ^ 2 ≤ 2 * (x 1 - y 1) ^ 2 + 2 * (x 2 - y 2) ^ 2 := by
    nlinarith [sq_nonneg ((x 1 - y 1) + (x 2 - y 2))]
  nlinarith [norm_nonneg (x - y)]

private lemma mittagLefflerOne_monotoneOn_nonneg {q : ℝ} (hq0 : 0 < q) :
    MonotoneOn (Real.mittagLefflerOne q) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ fun x hx ↦ ?_
  · exact (Real.contDiff_mittagLefflerOne hq0).continuous.continuousOn
  · exact (Real.contDiff_mittagLefflerOne hq0).differentiable (by simp) |>.differentiableOn
  · rw [interior_Ici] at hx
    have hd := Real.hasDerivAt_mittagLeffler hq0 1 x
    change HasDerivAt (Real.mittagLefflerOne q) _ x at hd
    rw [hd.deriv]
    exact (Real.prabhakar_pos hq0 (by linarith) zero_lt_two hx.le).le

/-- Coordinatewise weighted inner product along `w = ![2, 1, 1]` for `toda2DField k`:
$\sum_i w_i x_i f_i(x) = -k (x^3)^2$. -/
theorem toda2D_weighted_inner_eq (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, (![2, 1, 1] : Fin 3 → ℝ) i * x i * toda2DField k x i = -k * x 2 ^ 2 := by
  rw [Fin.sum_univ_three]
  simp [toda2DField_apply_zero, toda2DField_apply_one, toda2DField_apply_two]
  ring

/-- **Local existence and uniqueness for the controlled 2D Toda IVP**: for every $q \in (0, 1)$,
$k \in \mathbb{R}$, $x_0 \in \mathbb{R}^3$, and radius $r > 0$, there exists $T > 0$ such that the
initial value problem for `toda2DField k` has a unique local strong Caputo solution on $[0, T]$
starting at $x_0$ and remaining in $\overline{B}(x_0, r)$. -/
theorem prop_3_1_local_existsUnique {q : ℝ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    ∃ T > 0, ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoLocalSol q (toda2DField k) T y ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall x₀ r) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoLocalSol q (toda2DField k) T z → z 0 = x₀ →
        (∀ t ∈ Icc 0 T, z t ∈ Metric.closedBall x₀ r) → EqOn z y (Icc 0 T) := by
  let R : ℝ := ‖x₀‖ + r
  obtain ⟨K, hK⟩ := toda2DField_lipschitzOn_closedBall k R
  obtain ⟨L, hL⟩ := toda2DJacobian_lipschitzOn_closedBall k R
  have hsub : Metric.closedBall x₀ r ⊆ Metric.closedBall 0 R := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact ((congrArg norm (sub_add_cancel x x₀).symm).le.trans (norm_add_le _ _)).trans
      (by dsimp only [R]; linarith)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (toda2DField_contDiff k).continuous.continuousOn
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := r * Real.Gamma (q + 1) / M
  have hc : 0 < c := by positivity
  let T : ℝ := c ^ (1 / q)
  have hT : 0 < T := Real.rpow_pos_of_pos hc _
  have hMT : M * T ^ q / Real.Gamma (q + 1) ≤ r := by
    have hTq : T ^ q = c := by
      dsimp only [T]
      rw [← Real.rpow_mul hc.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    rw [hTq]
    dsimp only [c]
    field_simp [hM.ne', hG.ne']
    exact le_rfl
  refine ⟨T, hT, ODE.existsUnique_isCaputoLocalSol_of_hasFDerivAt hq0 hq1 hr hM hT
    (fun x _ ↦ toda2DField_hasFDerivAt k x) (fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _))
    (hK.mono hsub) (hL.mono hsub) hMT⟩

/-- **Global existence and uniqueness for the controlled 2D Toda IVP**: for every $q \in (0, 1)$,
$k \in \mathbb{R}$, and initial datum $x_0 \in \mathbb{R}^3$, the initial value problem for
`toda2DField k` has a unique global strong Caputo solution on $[0, \infty)$ with $y(0) = x_0$. -/
theorem prop_3_1_global_existsUnique {q : ℝ} (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoGlobalSol q (toda2DField k) y ∧ y 0 = x₀ ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoGlobalSol q (toda2DField k) z → z 0 = x₀ → EqOn z y (Ici 0) := by
  let w : Fin 3 → ℝ := ![2, 1, 1]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  let W₀ : ℝ := ∑ i : Fin 3, w i * x₀ i ^ 2
  have hW₀ : 0 ≤ W₀ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  let B : ℝ → ℝ := fun T ↦
    Real.sqrt (W₀ * Real.mittagLefflerOne q (2 * |k| * max T 0 ^ q))
  have hB_mono : Monotone B := by
    intro T₁ T₂ hT
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hW₀)
    have ha₁ : 0 ≤ 2 * |k| * max T₁ 0 ^ q := by positivity
    have ha₂ : 0 ≤ 2 * |k| * max T₂ 0 ^ q := by positivity
    refine (mittagLefflerOne_monotoneOn_nonneg hq0) ha₁ ha₂ ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max hT le_rfl) hq0.le) (by positivity)
  refine ODE.existsUnique_isCaputoGlobalSol_of_apriori_bound hq0 hq1
    (toda2DField_hasFDerivAt k) (toda2DField_lipschitzOn_closedBall k)
    (toda2DJacobian_lipschitzOn_closedBall k) x₀ B hB_mono fun T hT y hy hy0 t ht ↦ ?_
  have hweighted := hy.weighted_sq_le_mul_mittagLeffler hw (abs_nonneg k) le_rfl hq0 hq1
    (fun s _ ↦ by
      rw [toda2D_weighted_inner_eq]
      have h1 : -k * y s 2 ^ 2 ≤ |k| * y s 2 ^ 2 := by
        nlinarith [neg_le_abs k, sq_nonneg (y s 2)]
      have h2 : |k| * y s 2 ^ 2 ≤ |k| * ∑ i : Fin 3, w i * y s i ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
        rw [Fin.sum_univ_three]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
        nlinarith [sq_nonneg (y s 0), sq_nonneg (y s 1)]
      linarith) ht
  have hnorm_le : ‖y t‖ ^ 2 ≤ ∑ i : Fin 3, w i * y t i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    nlinarith [sq_nonneg (y t 0)]
  have hml : Real.mittagLefflerOne q (2 * |k| * t ^ q) ≤
      Real.mittagLefflerOne q (2 * |k| * max T 0 ^ q) := by
    have hpow_nonneg : 0 ≤ t ^ q := Real.rpow_nonneg ht.1 q
    refine (mittagLefflerOne_monotoneOn_nonneg hq0) (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ?_ hq0.le) (by positivity)
    exact ht.2.trans (le_max_left T 0)
  have hW_eq : ∑ i : Fin 3, w i * y 0 i ^ 2 = W₀ := by simp [W₀, hy0]
  have hsq : ‖y t‖ ^ 2 ≤ B T ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hW₀ (Real.mittagLefflerOne_pos hq0 (by positivity)).le)]
    calc ‖y t‖ ^ 2 ≤ ∑ i : Fin 3, w i * y t i ^ 2 := hnorm_le
      _ ≤ (W₀ + 2 * 0 * t ^ q / Real.Gamma (q + 1)) *
            Real.mittagLefflerOne q (2 * |k| * t ^ q) := hW_eq ▸ hweighted
      _ = W₀ * Real.mittagLefflerOne q (2 * |k| * t ^ q) := by ring
      _ ≤ W₀ * Real.mittagLefflerOne q (2 * |k| * max T 0 ^ q) :=
            mul_le_mul_of_nonneg_left hml hW₀
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

end RegularityAndExistence

section EquilibriaAndStability

/-- Equilibrium point $e_m = (0, m, 0) \in \mathbb{R}^3$. -/
def todaEquilibrium (m : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, m, 0]

/-- Definitional unfolding of `todaEquilibrium`. -/
lemma todaEquilibrium_def (m : ℝ) :
    todaEquilibrium m = WithLp.toLp 2 ![0, m, 0] := by rfl

@[simp] theorem todaEquilibrium_apply_zero (m : ℝ) : todaEquilibrium m 0 = 0 := by
  rw [todaEquilibrium_def]; rfl

@[simp] theorem todaEquilibrium_apply_one (m : ℝ) : todaEquilibrium m 1 = m := by
  rw [todaEquilibrium_def]; rfl

@[simp] theorem todaEquilibrium_apply_two (m : ℝ) : todaEquilibrium m 2 = 0 := by
  rw [todaEquilibrium_def]; rfl

/-- Every $e_m = (0, m, 0)$ is an equilibrium of `toda2DField k` for all $k \in \mathbb{R}$. -/
theorem isEquilibrium_toda2DField_equilibrium (k m : ℝ) :
    IsEquilibrium (toda2DField k) (todaEquilibrium m) := by
  rw [isEquilibrium_euclidean_iff]
  intro i; fin_cases i <;> simp

/-- **Equilibrium set characterization**: for every $k \neq 0$, the equilibrium set of
`toda2DField k` is exactly $E = \{e_m = (0, m, 0) : m \in \mathbb{R}\}$. -/
theorem prop_3_2 {k : ℝ} (hk : k ≠ 0) :
    {x : EuclideanSpace ℝ (Fin 3) | IsEquilibrium (toda2DField k) x} =
      Set.range todaEquilibrium := by
  ext x
  simp only [mem_ofPred_eq, mem_range]
  constructor
  · intro hx
    rw [isEquilibrium_euclidean_iff] at hx
    have h1 := hx 1
    have h2 := hx 2
    simp only [toda2DField_apply_one, toda2DField_apply_two] at h1 h2
    have hx0 : x 0 = 0 := by
      have hsq : x 0 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hx2 : x 2 = 0 := by
      rw [hx0] at h2
      have hmul : k * x 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hk
    refine ⟨x 1, ?_⟩
    ext i; fin_cases i <;> simp [hx0, hx2]
  · rintro ⟨m, rfl⟩
    exact isEquilibrium_toda2DField_equilibrium k m

/-- Exact Jacobian matrix $J(e_m, k) = \mathrm{diag}(-m, 0, -k)$ at $e_m$. -/
theorem jacobianAt_toda2DField_equilibrium (k m : ℝ) :
    jacobianAt (toda2DField k) (todaEquilibrium m) = Matrix.diagonal ![-m, 0, -k] := by
  rw [jacobianAt_toda2DField]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toda2DJacobian_def]

/-- Exact determinant $\det(J(e_m, k) - \lambda I) = -\lambda(\lambda + m)(\lambda + k)$. -/
theorem det_sub_smul_one_toda2DField_equilibrium {R : Type*} [CommRing R] [Algebra ℝ R]
    (k m : ℝ) (lam : R) :
    ((jacobianAt (toda2DField k) (todaEquilibrium m)).map (algebraMap ℝ R) -
      lam • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      -lam * (lam + algebraMap ℝ R m) * (lam + algebraMap ℝ R k) := by
  rw [jacobianAt_toda2DField_equilibrium, Matrix.det_fin_three]
  simp
  ring

/-- Characteristic polynomial of $J(e_m, k)$ over $\mathbb{R}$. -/
theorem charpoly_toda2DField_equilibrium (k m : ℝ) :
    (jacobianAt (toda2DField k) (todaEquilibrium m)).charpoly =
      (Polynomial.X + Polynomial.C m) * Polynomial.X * (Polynomial.X + Polynomial.C k) := by
  rw [jacobianAt_toda2DField_equilibrium, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp [sub_neg_eq_add, sub_zero]

/-- **Unstable equilibrium regime**: if $m < 0$ or $k < 0$, then $J(e_m, k)$ has a strictly
positive real eigenvalue ($-m > 0$ or $-k > 0$), so $e_m$ is unstable for every $q \in (0, 1)$. -/
theorem prop_3_3_repaired_unstable {q k m : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hneg : m < 0 ∨ k < 0) :
    ¬ ODE.IsCaputoLyapunovStable q (toda2DField k) (todaEquilibrium m) := by
  refine cor_2_2_i_repaired hq0 hq1 (toda2DField_contDiff k)
    (isEquilibrium_toda2DField_equilibrium k m) ?_
  rw [charpoly_toda2DField_equilibrium]
  rcases hneg with hm | hk
  · refine ⟨-m, neg_pos.mpr hm, ?_⟩
    simp
  · refine ⟨-k, neg_pos.mpr hk, ?_⟩
    simp

/-- **Positive Lyapunov stability of $e_m$ for $m \ge 0$ and $k > 0$**: using the global
weighted Lyapunov functional $V(x) = 2 (x^1)^2 + (x^2 - m)^2 + (x^3)^2$, we have
$\sum_i w_i (x^i - e_m^i) f_i(x) = -2 m (x^1)^2 - k (x^3)^2 \le 0$, so $e_m$ is Lyapunov
stable for every $q \in (0, 1)$. -/
theorem prop_3_3_nonneg_lyapunovStable {q k m : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : 0 ≤ m) (hk : 0 < k) :
    ODE.IsCaputoLyapunovStable q (toda2DField k) (todaEquilibrium m) := by
  let w : Fin 3 → ℝ := ![2, 1, 1]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  refine ODE.isCaputoLyapunovStable_of_weighted_sq_lyapunov hw hq0 hq1
    (isEquilibrium_iff.mp (isEquilibrium_toda2DField_equilibrium k m)) zero_lt_one fun x _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
    todaEquilibrium_apply_zero, todaEquilibrium_apply_one, todaEquilibrium_apply_two, sub_zero,
    toda2DField_apply_zero, toda2DField_apply_one, toda2DField_apply_two]
  have hid : 2 * x 0 * (x 0 * (-x 1 + x 2)) + (x 1 - m) * (2 * x 0 ^ 2) +
      x 2 * (-2 * x 0 ^ 2 - k * x 2) = -2 * m * x 0 ^ 2 - k * x 2 ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]

/-- **Counterexample to universal instability along $E$**: for every $k > 0$ and every
$q \in (0, 1)$, the equilibrium $e_0$ (and every $e_m$ with $m \ge 0$) is Lyapunov stable. -/
theorem prop_3_3_literal_refuted {q k : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk : 0 < k) :
    ∃ m : ℝ, IsEquilibrium (toda2DField k) (todaEquilibrium m) ∧
      ODE.IsCaputoLyapunovStable q (toda2DField k) (todaEquilibrium m) :=
  ⟨0, isEquilibrium_toda2DField_equilibrium k 0,
    prop_3_3_nonneg_lyapunovStable hq0 hq1 le_rfl hk⟩

/-- Joint non-vacuity of the 2D controlled Toda stability and global-existence theorems at
`k = 1`: `(0, -1, 0)` is unstable, `(0, 1, 0)` is Lyapunov stable, and every initial state
has a unique global solution on `[0, ∞)`. -/
theorem toda2D_nonvacuity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (todaEquilibrium (-1) ∈ {x | IsEquilibrium (toda2DField 1) x}) ∧
      ¬ ODE.IsCaputoLyapunovStable q (toda2DField 1) (todaEquilibrium (-1)) ∧
      ODE.IsCaputoLyapunovStable q (toda2DField 1) (todaEquilibrium 1) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 3), ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoGlobalSol q (toda2DField 1) y ∧ y 0 = x₀) := by
  refine ⟨?_, prop_3_3_repaired_unstable hq0 hq1 (Or.inl (by norm_num)),
    prop_3_3_nonneg_lyapunovStable hq0 hq1 zero_le_one zero_lt_one, fun x₀ ↦ ?_⟩
  · rw [prop_3_2 one_ne_zero]; exact ⟨-1, rfl⟩
  · obtain ⟨y, hy, hy0, _⟩ := prop_3_1_global_existsUnique 1 x₀ hq0 hq1
    exact ⟨y, hy, hy0⟩

end EquilibriaAndStability

end Papers.arxiv_2210_12751
