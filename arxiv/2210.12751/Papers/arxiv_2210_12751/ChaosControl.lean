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

public import Papers.arxiv_2210_12751.TodaLattice

/-!
# Chaos Control of the 2-Dimensional Fractional-Order Toda Lattice

Formalizes Section 4 of Gheorghe Ivan, "A general method for stability controllability in the
theory of fractional-order differential systems" (`arXiv:2210.12751`, `main.tex` L281--361):

- The controlled 2-dimensional fractional Toda lattice `(4.1)`--`(4.4)` (`controlledToda2DField`)
  obtained from `controlledSystem` (`(2.6)`) with feedback gains `(c₁, c₂, 0)` around
  $e_m = (0, m, 0)$.
- Common equilibrium `e_m`, $C^\infty$ smoothness, exact Jacobian matrix
  `controlledToda2DJacobian`, and characteristic polynomial
  $-(\lambda + m - c_1)(\lambda - c_2)(\lambda + k)$ (`main.tex` L324--346).
- **Proposition 4.1** (`main.tex` L330--351):
  - `1.(i)`: local asymptotic stability (and trajectory convergence) for $k > 0, c_2 < 0, m > c_1$.
  - `1.(ii)` repaired: instability for $k > 0, c_2 < 0, m < c_1$.
  - Endpoint boundary `m = c₁`: positive Lyapunov stability via the weighted quadratic functional
    $V(x) = 2(x^1)^2 + (x^2 - c_1)^2 + (x^3)^2$, refuting the literal `m ∈ (-∞, c₁]` endpoint
    claim of Proposition 4.1.1(ii) (`main.tex` L334, L349) even under
    $k, c_1, c_2 \in \mathbb{R}^*$.
  - `1.(iii)` and `2.`: instability for $k > 0, c_2 > 0$ and for $k < 0$.
- **Example 4.1** (`main.tex` L352--358): stabilization at $(0.4, -0.02, -0.3)$ and instability
  at $(1, 0.02, -0.3)$ and $(-0.25, -0.02, -0.3)$ around $e_0 = (0, 0, 0)$.

## Main declarations

- `Papers.arxiv_2210_12751.todaControlParams`,
  `Papers.arxiv_2210_12751.controlledToda2DField`,
  `Papers.arxiv_2210_12751.controlledToda2DJacobian`.
- `Papers.arxiv_2210_12751.prop_4_1_1_i`, `Papers.arxiv_2210_12751.prop_4_1_1_i_tendsto`,
  `Papers.arxiv_2210_12751.prop_4_1_1_ii_repaired`,
  `Papers.arxiv_2210_12751.prop_4_1_1_ii_boundary_stable`,
  `Papers.arxiv_2210_12751.prop_4_1_1_ii_literal_refuted`,
  `Papers.arxiv_2210_12751.prop_4_1_1_iii`, `Papers.arxiv_2210_12751.prop_4_1_2`.
- `Papers.arxiv_2210_12751.ex_4_1_1`, `Papers.arxiv_2210_12751.ex_4_1_2`,
  `Papers.arxiv_2210_12751.ex_4_1_3`, `Papers.arxiv_2210_12751.chaosControl_nonvacuity`.

## Source correspondence

* `main.tex` Section 4 (L281--361):
  - Eq. `(4.1)`--`(4.4)` (L285--320): `todaControlParams`, `controlledToda2DField`,
    `isEquilibrium_controlledToda2DField`.
  - Jacobian & characteristic polynomial (L322--346): `controlledToda2DJacobian`,
    `jacobianAt_controlledToda2DField`, `jacobianAt_controlledToda2DField_equilibrium`,
    `det_sub_smul_one_controlledToda2DField_equilibrium`,
    `charpoly_controlledToda2DField_equilibrium`.
  - Proposition 4.1 (L330--351): `prop_4_1_1_i`, `prop_4_1_1_i_tendsto`,
    `prop_4_1_1_ii_repaired`, `prop_4_1_1_ii_boundary_stable`,
    `prop_4_1_1_ii_literal_refuted`, `prop_4_1_1_iii`, `prop_4_1_2`.
  - Example 4.1 (L352--358): `ex_4_1_1`, `ex_4_1_2`, `ex_4_1_3`, `chaosControl_nonvacuity`.
-/

public section

namespace Papers.arxiv_2210_12751

open Filter Matrix MeasureTheory Set
open scoped ContDiff Real Topology

section ControlledToda2D

/-- Linear state-feedback control gain vector `(c₁, c₂, 0)`. -/
def todaControlParams (c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c₁, c₂, 0]

/-- Definitional unfolding of `todaControlParams`. -/
lemma todaControlParams_def (c₁ c₂ : ℝ) :
    todaControlParams c₁ c₂ = WithLp.toLp 2 ![c₁, c₂, 0] := by rfl

@[simp] theorem todaControlParams_apply_zero (c₁ c₂ : ℝ) :
    todaControlParams c₁ c₂ 0 = c₁ := by
  rw [todaControlParams_def]; rfl

@[simp] theorem todaControlParams_apply_one (c₁ c₂ : ℝ) :
    todaControlParams c₁ c₂ 1 = c₂ := by
  rw [todaControlParams_def]; rfl

@[simp] theorem todaControlParams_apply_two (c₁ c₂ : ℝ) :
    todaControlParams c₁ c₂ 2 = 0 := by
  rw [todaControlParams_def]; rfl

/-- Controlled 2-dimensional fractional Toda lattice vector field around the equilibrium
$e_m = (0, m, 0)$ with linear feedback gains `(c₁, c₂, 0)`. -/
def controlledToda2DField (k c₁ c₂ m : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  controlledSystem (toda2DField k) (todaControlParams c₁ c₂) (todaEquilibrium m)

/-- Definitional unfolding of `controlledToda2DField`. -/
lemma controlledToda2DField_def (k c₁ c₂ m : ℝ) :
    controlledToda2DField k c₁ c₂ m =
      controlledSystem (toda2DField k) (todaControlParams c₁ c₂) (todaEquilibrium m) := by rfl

@[simp] theorem controlledToda2DField_apply_zero (k c₁ c₂ m : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    controlledToda2DField k c₁ c₂ m x 0 = x 0 * (-x 1 + x 2) + c₁ * x 0 := by
  simp [controlledToda2DField_def]

@[simp] theorem controlledToda2DField_apply_one (k c₁ c₂ m : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    controlledToda2DField k c₁ c₂ m x 1 = 2 * x 0 ^ 2 + c₂ * (x 1 - m) := by
  simp [controlledToda2DField_def]

@[simp] theorem controlledToda2DField_apply_two (k c₁ c₂ m : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    controlledToda2DField k c₁ c₂ m x 2 = -2 * x 0 ^ 2 - k * x 2 := by
  simp [controlledToda2DField_def]

/-- `e_m` remains an equilibrium of the feedback-controlled 2D Toda vector field. -/
theorem isEquilibrium_controlledToda2DField (k c₁ c₂ m : ℝ) :
    IsEquilibrium (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m) :=
  isEquilibrium_controlledSystem (todaControlParams c₁ c₂) (todaEquilibrium m)
    (isEquilibrium_toda2DField_equilibrium k m)

/-- Smoothness ($C^\infty$) of the feedback-controlled 2-dimensional Toda vector field. -/
theorem contDiff_controlledToda2DField (k c₁ c₂ m : ℝ) :
    ContDiff ℝ ∞ (controlledToda2DField k c₁ c₂ m) :=
  contDiff_controlledSystem (todaControlParams c₁ c₂) (todaEquilibrium m)
    (toda2DField_contDiff k)

/-- Explicit Jacobian matrix `J(x, k, c₁, c₂)` of the feedback-controlled 2D Toda vector field. -/
def controlledToda2DJacobian (k c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-x 1 + x 2 + c₁, -x 0, x 0], ![4 * x 0, c₂, 0], ![-4 * x 0, 0, -k]]

/-- Definitional unfolding of `controlledToda2DJacobian`. -/
lemma controlledToda2DJacobian_def (k c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlledToda2DJacobian k c₁ c₂ x =
      Matrix.of ![![-x 1 + x 2 + c₁, -x 0, x 0], ![4 * x 0, c₂, 0], ![-4 * x 0, 0, -k]] := by
  rfl

/-- Exact Jacobian of the controlled 2D Toda vector field at every state $x \in \mathbb{R}^3$. -/
theorem jacobianAt_controlledToda2DField (k c₁ c₂ m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianAt (controlledToda2DField k c₁ c₂ m) x = controlledToda2DJacobian k c₁ c₂ x := by
  rw [controlledToda2DField_def, jacobianAt_controlledSystem _ _ _
      ((toda2DField_hasFDerivAt k x).differentiableAt), jacobianAt_toda2DField]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toda2DJacobian_def, controlledToda2DJacobian_def]

/-- Exact Jacobian of the controlled 2D Toda vector field at $e_m = (0, m, 0)$:
$J(e_m, k, c_1, c_2) = \mathrm{diag}(-m + c_1, c_2, -k)$. -/
theorem jacobianAt_controlledToda2DField_equilibrium (k c₁ c₂ m : ℝ) :
    jacobianAt (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m) =
      Matrix.diagonal ![-m + c₁, c₂, -k] := by
  rw [jacobianAt_controlledToda2DField]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [controlledToda2DJacobian_def]

/-- Exact determinant formula
$\det(J(e_m, k, c_1, c_2) - \lambda I) = -(\lambda + m - c_1)(\lambda - c_2)(\lambda + k)$. -/
theorem det_sub_smul_one_controlledToda2DField_equilibrium {R : Type*} [CommRing R] [Algebra ℝ R]
    (k c₁ c₂ m : ℝ) (lam : R) :
    ((jacobianAt (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m)).map (algebraMap ℝ R) -
      lam • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      -(lam + algebraMap ℝ R m - algebraMap ℝ R c₁) *
        (lam - algebraMap ℝ R c₂) * (lam + algebraMap ℝ R k) := by
  rw [jacobianAt_controlledToda2DField_equilibrium, Matrix.det_fin_three]
  simp
  ring

/-- Characteristic polynomial of $J(e_m, k, c_1, c_2)$ over $\mathbb{R}$, with roots
$\lambda_1 = c_1 - m$, $\lambda_2 = c_2$, $\lambda_3 = -k$. -/
theorem charpoly_controlledToda2DField_equilibrium (k c₁ c₂ m : ℝ) :
    (jacobianAt (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m)).charpoly =
      (Polynomial.X - Polynomial.C (c₁ - m)) *
        (Polynomial.X - Polynomial.C c₂) * (Polynomial.X - Polynomial.C (-k)) := by
  rw [jacobianAt_controlledToda2DField_equilibrium, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show -m + c₁ = c₁ - m by ring, mul_assoc]

end ControlledToda2D

section Proposition4_1

/-- **Asymptotic stabilization of $e_m$**: for $k > 0$, $c_2 < 0$, and $c_1 < m$, the
equilibrium $e_m$ of `controlledToda2DField k c₁ c₂ m` is locally asymptotically stable for
every $q \in (0, 1)$. -/
theorem prop_4_1_1_i {q k c₁ c₂ m : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hk : 0 < k) (hc2 : c₂ < 0) (hm : c₁ < m) :
    ODE.IsCaputoLocallyAsymptoticallyStable q (controlledToda2DField k c₁ c₂ m)
      (todaEquilibrium m) := by
  refine cor_2_2_ii hq0 hq1 (contDiff_controlledToda2DField k c₁ c₂ m)
    (isEquilibrium_controlledToda2DField k c₁ c₂ m) fun z hz ↦ ?_
  rw [charpoly_controlledToda2DField_equilibrium] at hz
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with (h | h) | h
  · exact ⟨c₁ - m, sub_neg.mpr hm, by simpa using h⟩
  · exact ⟨c₂, hc2, by simpa using h⟩
  · exact ⟨-k, neg_neg_of_pos hk, by simpa using h⟩

/-- Trajectory convergence companion for the stabilized controlled 2D Toda lattice: under
$k > 0, c_2 < 0, c_1 < m$, global Caputo trajectories starting sufficiently close to $e_m$
satisfy $\lim_{t \to \infty} \|y(t) - e_m\| = 0$. -/
theorem prop_4_1_1_i_tendsto {q k c₁ c₂ m : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hk : 0 < k) (hc2 : c₂ < 0) (hm : c₁ < m) :
    ∃ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoGlobalSol q (controlledToda2DField k c₁ c₂ m) y →
      ‖y 0 - todaEquilibrium m‖ < δ →
      Tendsto (fun t ↦ ‖y t - todaEquilibrium m‖) atTop (𝓝 0) := by
  have hstab := prop_4_1_1_i hq0 hq1 hk hc2 hm
  rw [ODE.isCaputoLocallyAsymptoticallyStable_iff] at hstab
  obtain ⟨_, δ, hδ, hattr⟩ := hstab
  refine ⟨δ, hδ, fun y hy h0 ↦ ?_⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (Filter.Tendsto.sub_const (hattr y hy h0) (todaEquilibrium m) |> fun ht ↦ by simpa using ht)

/-- **Instability of $e_m$ on the open interval $m < c_1$**: for $m < c_1$, the Jacobian has
positive eigenvalue $\lambda_1 = c_1 - m > 0$, so $e_m$ is unstable for every $q \in (0, 1)$. -/
theorem prop_4_1_1_ii_repaired {q k c₁ c₂ m : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : m < c₁) :
    ¬ ODE.IsCaputoLyapunovStable q (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m) := by
  refine cor_2_2_i_repaired hq0 hq1 (contDiff_controlledToda2DField k c₁ c₂ m)
    (isEquilibrium_controlledToda2DField k c₁ c₂ m) ?_
  rw [charpoly_controlledToda2DField_equilibrium]
  refine ⟨c₁ - m, sub_pos.mpr hm, ?_⟩
  simp

/-- **Positive Lyapunov stability at the boundary $m = c_1$**: when $k > 0$, $c_2 < 0$, and
$m = c_1$, the weighted Lyapunov functional $V(x) = 2(x^1)^2 + (x^2 - c_1)^2 + (x^3)^2$ gives
$\sum_i w_i (x^i - e_{c_1}^i) F_i(x) = c_2 (x^2 - c_1)^2 - k (x^3)^2 \le 0$, so $e_{c_1}$ is
Lyapunov stable for every $q \in (0, 1)$. -/
theorem prop_4_1_1_ii_boundary_stable {q k c₁ c₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hk : 0 < k) (hc2 : c₂ < 0) :
    ODE.IsCaputoLyapunovStable q (controlledToda2DField k c₁ c₂ c₁) (todaEquilibrium c₁) := by
  let w : Fin 3 → ℝ := ![2, 1, 1]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  refine ODE.isCaputoLyapunovStable_of_weighted_sq_lyapunov hw hq0 hq1
    (isEquilibrium_iff.mp (isEquilibrium_controlledToda2DField k c₁ c₂ c₁)) zero_lt_one
    fun x _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
    todaEquilibrium_apply_zero, todaEquilibrium_apply_one, todaEquilibrium_apply_two, sub_zero,
    controlledToda2DField_apply_zero, controlledToda2DField_apply_one,
    controlledToda2DField_apply_two]
  have hid : 2 * x 0 * (x 0 * (-x 1 + x 2) + c₁ * x 0) +
      (x 1 - c₁) * (2 * x 0 ^ 2 + c₂ * (x 1 - c₁)) +
      x 2 * (-2 * x 0 ^ 2 - k * x 2) = c₂ * (x 1 - c₁) ^ 2 - k * x 2 ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (x 1 - c₁), sq_nonneg (x 2)]

/-- **Counterexample to instability at the closed endpoint $m = c_1$**: there exist nonzero
parameters $k, c_1, c_2 \in \mathbb{R}^*$ with $k > 0$ and $c_2 < 0$, and $m \le c_1$ (namely
$k = 1, c_1 = 1, c_2 = -1, m = 1$), such that $e_m$ is Lyapunov stable for all $q \in (0, 1)$. -/
theorem prop_4_1_1_ii_literal_refuted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ k c₁ c₂ m : ℝ, k ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ 0 < k ∧ c₂ < 0 ∧ m ≤ c₁ ∧
      ODE.IsCaputoLyapunovStable q (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m) :=
  ⟨1, 1, -1, 1, one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero, zero_lt_one, by norm_num,
    le_rfl, prop_4_1_1_ii_boundary_stable hq0 hq1 zero_lt_one (by norm_num)⟩

/-- **Instability for $c_2 > 0$**: if $c_2 > 0$, then $e_m$ is unstable for every $m \in \mathbb{R}$
and every $q \in (0, 1)$ since $\lambda_2 = c_2 > 0$. -/
theorem prop_4_1_1_iii {q k c₁ c₂ m : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc2 : 0 < c₂) :
    ¬ ODE.IsCaputoLyapunovStable q (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m) := by
  refine cor_2_2_i_repaired hq0 hq1 (contDiff_controlledToda2DField k c₁ c₂ m)
    (isEquilibrium_controlledToda2DField k c₁ c₂ m) ?_
  rw [charpoly_controlledToda2DField_equilibrium]
  refine ⟨c₂, hc2, ?_⟩
  simp

/-- **Instability for $k < 0$**: if $k < 0$, then $e_m$ is unstable for all control gains
$c_1, c_2 \in \mathbb{R}$, all $m \in \mathbb{R}$, and all $q \in (0, 1)$ since
$\lambda_3 = -k > 0$. -/
theorem prop_4_1_2 {q k c₁ c₂ m : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk : k < 0) :
    ¬ ODE.IsCaputoLyapunovStable q (controlledToda2DField k c₁ c₂ m) (todaEquilibrium m) := by
  refine cor_2_2_i_repaired hq0 hq1 (contDiff_controlledToda2DField k c₁ c₂ m)
    (isEquilibrium_controlledToda2DField k c₁ c₂ m) ?_
  rw [charpoly_controlledToda2DField_equilibrium]
  refine ⟨-k, neg_pos.mpr hk, ?_⟩
  simp

end Proposition4_1

section Example4_1

/-- Stabilization example at `(k, c₁, c₂) = (0.4, -0.02, -0.3)`: the origin $e_0 = (0, 0, 0)$
is locally asymptotically stable for all $q \in (0, 1)$. -/
theorem ex_4_1_1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoLocallyAsymptoticallyStable q
      (controlledToda2DField (0.4) (-0.02) (-0.3) 0) (todaEquilibrium 0) :=
  prop_4_1_1_i hq0 hq1 (by norm_num) (by norm_num) (by norm_num)

/-- Instability example at `(k, c₁, c₂) = (1, 0.02, -0.3)`: the origin $e_0 = (0, 0, 0)$ is
unstable for all $q \in (0, 1)$. -/
theorem ex_4_1_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ODE.IsCaputoLyapunovStable q
      (controlledToda2DField 1 (0.02) (-0.3) 0) (todaEquilibrium 0) :=
  prop_4_1_1_ii_repaired hq0 hq1 (by norm_num)

/-- Instability example at `(k, c₁, c₂) = (-0.25, -0.02, -0.3)`: the origin $e_0 = (0, 0, 0)$
is unstable for all $q \in (0, 1)$. -/
theorem ex_4_1_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ODE.IsCaputoLyapunovStable q
      (controlledToda2DField (-0.25) (-0.02) (-0.3) 0) (todaEquilibrium 0) :=
  prop_4_1_2 hq0 hq1 (by norm_num)

/-- Joint non-vacuity of feedback stabilization: at $e_{-1} = (0, -1, 0)$ with $k = 1$, the
uncontrolled Toda system `toda2DField 1` is unstable, while the controlled system
`controlledToda2DField 1 (-2) (-1) (-1)` with nonzero gains $c_1 = -2, c_2 = -1$ makes $e_{-1}$
locally asymptotically stable for every $q \in (0, 1)$. -/
theorem chaosControl_nonvacuity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsEquilibrium (toda2DField 1) (todaEquilibrium (-1)) ∧
      ¬ ODE.IsCaputoLyapunovStable q (toda2DField 1) (todaEquilibrium (-1)) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q
        (controlledToda2DField 1 (-2) (-1) (-1)) (todaEquilibrium (-1)) :=
  ⟨isEquilibrium_toda2DField_equilibrium 1 (-1),
    prop_3_3_repaired_unstable hq0 hq1 (Or.inl (by norm_num)),
    prop_4_1_1_i hq0 hq1 zero_lt_one (by norm_num) (by norm_num)⟩

end Example4_1

end Papers.arxiv_2210_12751
