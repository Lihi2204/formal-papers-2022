module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamics analysis of the
   fractional-order Lagrange system", arXiv:2211.11459, https://arxiv.org/abs/2211.11459.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous
public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra
public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for the Fractional-Order Lagrange System

Core vector fields, matrix representations, equilibrium families, Jacobian matrices (verified as
exact Fréchet derivatives), canonical Matignon spectral stability criteria, canonical dynamical
Caputo stability predicates, and feedback-controlled systems for the fractional-order Lagrange
system studied in Mihai Ivan, *Dynamics analysis of the fractional-order Lagrange system*,
`arXiv:2211.11459` (2022).

## Main declarations

- `Papers.arxiv_2211_11459.vec3`: constructor for points in `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2211_11459.lagrangeField`,
  `Papers.arxiv_2211_11459.lagrangeMatA`, `Papers.arxiv_2211_11459.lagrangeMatB`,
  `Papers.arxiv_2211_11459.lagrangeField_eq_matrix_form`: nonlinear vector field
  $f(x) = (x^2 x^3, x^1 x^3, x^1 x^2)^T$ and its matrix representation $x^1 A x + x^3 B x$.
- `Papers.arxiv_2211_11459.eqPt0`, `Papers.arxiv_2211_11459.eqPt1`,
  `Papers.arxiv_2211_11459.eqPt2`, `Papers.arxiv_2211_11459.eqPt3`,
  `Papers.arxiv_2211_11459.equilibriumE1`, `Papers.arxiv_2211_11459.equilibriumE2`,
  `Papers.arxiv_2211_11459.equilibriumE3`, `Papers.arxiv_2211_11459.equilibriumSet`:
  equilibrium points and families $E_1, E_2, E_3 \subset \mathbb{R}^3$.
- `Papers.arxiv_2211_11459.lagrangeJacobian`,
  `Papers.arxiv_2211_11459.hasFDerivAt_lagrangeField`: Jacobian matrix $J(x)$ of the uncontrolled
  Lagrange system and proof that it is the exact Fréchet derivative of `lagrangeField`.
- `Papers.arxiv_2211_11459.IsMatignonSpectrallyStable` (transparent abbreviation for canonical
  `Matrix.IsMatignonStable`), `Papers.arxiv_2211_11459.IsMatignonSpectrallyUnstable`:
  Matignon angular sector criteria $|\arg(\lambda)| > q \pi / 2$ and $|\arg(\lambda)| < q \pi / 2$.
- `Papers.arxiv_2211_11459.IsCaputoLyapunovStable` (transparent abbreviation for canonical
  `ODE.IsCaputoLyapunovStable`),
  `Papers.arxiv_2211_11459.IsCaputoLocallyAsymptoticallyStable` (transparent abbreviation for
  canonical `ODE.IsCaputoLocallyAsymptoticallyStable`): genuine dynamical Lyapunov and local
  asymptotic stability predicates for autonomous Caputo systems.
- `Papers.arxiv_2211_11459.linearFeedbackControl`,
  `Papers.arxiv_2211_11459.controlledLagrangeField`,
  `Papers.arxiv_2211_11459.shiftedControlledLagrangeField`,
  `Papers.arxiv_2211_11459.controlledJacobian`,
  `Papers.arxiv_2211_11459.hasFDerivAt_controlledLagrangeField`,
  `Papers.arxiv_2211_11459.hasFDerivAt_shiftedControlledLagrangeField`: feedback-controlled
  Lagrange vector field `(3.3)`, its equilibrium-preserving shifted-feedback repair, and their
  shared exact Jacobian matrix $J(x, c_1, c_2)$.

## Source correspondence

* `MI-stability_fractional-order-Lagrange_system-2022.tex`:
  - Equation `(1.1)` / `(2.1)` / `(2.2)`: `lagrangeField`, `lagrangeMatA`, `lagrangeMatB`,
    `lagrangeField_eq_matrix_form`.
  - Section 2 (`E_1, E_2, E_3`, `J(x)`, Proposition 2.3): `eqPt0`, `eqPt1`, `eqPt2`, `eqPt3`,
    `equilibriumE1`, `equilibriumE2`, `equilibriumE3`, `equilibriumSet`, `lagrangeJacobian`,
    `IsMatignonSpectrallyStable`, `IsMatignonSpectrallyUnstable`,
    `IsCaputoLyapunovStable`, `IsCaputoLocallyAsymptoticallyStable`.
  - Section 3 (Equations `(3.1)`–`(3.3)`, `J(x, c_1, c_2)`): `linearFeedbackControl`,
    `controlledLagrangeField`, `shiftedControlledLagrangeField`, `controlledJacobian`.

## Formalization notes

See `Papers/arxiv_2211_11459/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for documentation of source discrepancies and refuted claims in `arXiv:2211.11459v1`.
-/

public section

namespace Papers.arxiv_2211_11459

open Filter Matrix Polynomial Set Topology

/-! ### Coordinates on $\mathbb{R}^3$ -/

/-- Construct an element of `EuclideanSpace ℝ (Fin 3)` from its three Cartesian coordinates
$(x^1, x^2, x^3)$. -/
@[expose] noncomputable def vec3 (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x₁, x₂, x₃]

/-- Definitional unfolding of `vec3`. -/
lemma vec3_def (x₁ x₂ x₃ : ℝ) :
    vec3 x₁ x₂ x₃ = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x₁, x₂, x₃] := rfl

@[simp] lemma vec3_zero (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 0 = x₁ := rfl

@[simp] lemma vec3_one (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 1 = x₂ := rfl

@[simp] lemma vec3_two (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 2 = x₃ := rfl

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 3)` by their three coordinates. -/
theorem euclidean3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i <;> assumption

/-- Reconstruction of any vector in `EuclideanSpace ℝ (Fin 3)` from its coordinates. -/
@[simp] theorem vec3_eta (x : EuclideanSpace ℝ (Fin 3)) : vec3 (x 0) (x 1) (x 2) = x :=
  euclidean3_ext rfl rfl rfl

@[simp] lemma vec3_zero_zero_zero : vec3 0 0 0 = 0 :=
  euclidean3_ext rfl rfl rfl

@[simp] lemma vec3_add (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    vec3 x₁ x₂ x₃ + vec3 y₁ y₂ y₃ = vec3 (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) :=
  euclidean3_ext rfl rfl rfl

@[simp] lemma vec3_sub (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    vec3 x₁ x₂ x₃ - vec3 y₁ y₂ y₃ = vec3 (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) :=
  euclidean3_ext rfl rfl rfl

@[simp] lemma vec3_smul (c x₁ x₂ x₃ : ℝ) :
    c • vec3 x₁ x₂ x₃ = vec3 (c * x₁) (c * x₂) (c * x₃) :=
  euclidean3_ext rfl rfl rfl

/-- Squared Euclidean norm of a vector in `EuclideanSpace ℝ (Fin 3)` in coordinates. -/
theorem norm_sq_euclidean3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-- Real inner product on `EuclideanSpace ℝ (Fin 3)` in coordinates. -/
theorem real_inner_euclidean3 (x y : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

/-! ### Uncontrolled Lagrange Vector Field and Matrix Representation -/

/-- Nonlinear vector field $f(x) = (x^2 x^3, x^1 x^3, x^1 x^2)^T$ of the Lagrange system
`(1.1)` / `(2.1)`. -/
@[expose] noncomputable def lagrangeField (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (x 1 * x 2) (x 0 * x 2) (x 0 * x 1)

/-- Definitional unfolding of `lagrangeField`. -/
lemma lagrangeField_def (x : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x = vec3 (x 1 * x 2) (x 0 * x 2) (x 0 * x 1) := rfl

@[simp] lemma lagrangeField_zero (x : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x 0 = x 1 * x 2 := rfl

@[simp] lemma lagrangeField_one (x : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x 1 = x 0 * x 2 := rfl

@[simp] lemma lagrangeField_two (x : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x 2 = x 0 * x 1 := rfl

/-- Matrix $A$ in the matrix representation `(2.2)` of the Lagrange system. -/
@[expose] def lagrangeMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 2 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `lagrangeMatA`. -/
lemma lagrangeMatA_def :
    lagrangeMatA = Matrix.of fun i j : Fin 3 ↦ if i = 2 ∧ j = 1 then (1 : ℝ) else 0 := rfl

/-- Matrix $B$ in the matrix representation `(2.2)` of the Lagrange system. -/
@[expose] def lagrangeMatB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Definitional unfolding of `lagrangeMatB`. -/
lemma lagrangeMatB_def :
    lagrangeMatB =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0 := rfl

/-- Matrix representation `(2.2)`: $f(x) = x^1 A x + x^3 B x$. -/
theorem lagrangeField_eq_matrix_form (x : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x =
      (x 0) • (Matrix.toEuclideanLin lagrangeMatA x) +
        (x 2) • (Matrix.toEuclideanLin lagrangeMatB x) := by
  apply euclidean3_ext
  · simp [lagrangeMatA, lagrangeMatB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]; ring
  · simp [lagrangeMatA, lagrangeMatB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]; ring
  · simp [lagrangeMatA, lagrangeMatB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-! ### Equilibrium Points and Families -/

/-- Origin equilibrium $e_0 = (0, 0, 0)^T$. -/
@[expose] noncomputable def eqPt0 : EuclideanSpace ℝ (Fin 3) := vec3 0 0 0

/-- First equilibrium family point $e_1^m = (m, 0, 0)^T$. -/
@[expose] noncomputable def eqPt1 (m : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 m 0 0

/-- Second equilibrium family point $e_2^m = (0, m, 0)^T$. -/
@[expose] noncomputable def eqPt2 (m : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 0 m 0

/-- Third equilibrium family point $e_3^m = (0, 0, m)^T$. -/
@[expose] noncomputable def eqPt3 (m : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 0 0 m

lemma eqPt0_def : eqPt0 = vec3 0 0 0 := rfl
lemma eqPt1_def (m : ℝ) : eqPt1 m = vec3 m 0 0 := rfl
lemma eqPt2_def (m : ℝ) : eqPt2 m = vec3 0 m 0 := rfl
lemma eqPt3_def (m : ℝ) : eqPt3 m = vec3 0 0 m := rfl

@[simp] lemma sub_eqPt0 (x : EuclideanSpace ℝ (Fin 3)) : x - eqPt0 = x := by
  rw [eqPt0_def, vec3_zero_zero_zero, sub_zero]

@[simp] lemma eqPt0_zero : eqPt0 0 = 0 := rfl
@[simp] lemma eqPt0_one : eqPt0 1 = 0 := rfl
@[simp] lemma eqPt0_two : eqPt0 2 = 0 := rfl

@[simp] lemma eqPt1_zero (m : ℝ) : eqPt1 m 0 = m := rfl
@[simp] lemma eqPt1_one (m : ℝ) : eqPt1 m 1 = 0 := rfl
@[simp] lemma eqPt1_two (m : ℝ) : eqPt1 m 2 = 0 := rfl

@[simp] lemma eqPt2_zero (m : ℝ) : eqPt2 m 0 = 0 := rfl
@[simp] lemma eqPt2_one (m : ℝ) : eqPt2 m 1 = m := rfl
@[simp] lemma eqPt2_two (m : ℝ) : eqPt2 m 2 = 0 := rfl

@[simp] lemma eqPt3_zero (m : ℝ) : eqPt3 m 0 = 0 := rfl
@[simp] lemma eqPt3_one (m : ℝ) : eqPt3 m 1 = 0 := rfl
@[simp] lemma eqPt3_two (m : ℝ) : eqPt3 m 2 = m := rfl

@[simp] lemma eqPt1_zero_eq : eqPt1 0 = eqPt0 := rfl

@[simp] lemma eqPt2_zero_eq : eqPt2 0 = eqPt0 := rfl

@[simp] lemma eqPt3_zero_eq : eqPt3 0 = eqPt0 := rfl

/-- First equilibrium line $E_1 = \{ (m, 0, 0)^T \mid m \in \mathbb{R} \}$. -/
@[expose] noncomputable def equilibriumE1 : Set (EuclideanSpace ℝ (Fin 3)) := Set.range eqPt1

/-- Second equilibrium line $E_2 = \{ (0, m, 0)^T \mid m \in \mathbb{R} \}$. -/
@[expose] noncomputable def equilibriumE2 : Set (EuclideanSpace ℝ (Fin 3)) := Set.range eqPt2

/-- Third equilibrium line $E_3 = \{ (0, 0, m)^T \mid m \in \mathbb{R} \}$. -/
@[expose] noncomputable def equilibriumE3 : Set (EuclideanSpace ℝ (Fin 3)) := Set.range eqPt3

/-- Union $E_1 \cup E_2 \cup E_3$ of the three equilibrium families of the Lagrange system. -/
@[expose] noncomputable def equilibriumSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  equilibriumE1 ∪ equilibriumE2 ∪ equilibriumE3

/-! ### Jacobian Matrices, Matignon Spectral Criteria, and Dynamical Caputo Stability -/

/-- Jacobian matrix $J(x)$ of the uncontrolled Lagrange vector field at $x \in \mathbb{R}^3$. -/
@[expose] def lagrangeJacobian (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then x 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then x 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then x 0
    else 0

/-- Canonical Matignon spectral stability condition (Proposition 2.3): transparent abbreviation for
`Matrix.IsMatignonStable q M`, i.e., every complex eigenvalue $\lambda$ of $M$ satisfies
$|\arg(\lambda)| > q \pi / 2$. -/
abbrev IsMatignonSpectrallyStable (q : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M.IsMatignonStable q

/-- Definitional characterization of `IsMatignonSpectrallyStable`. -/
lemma isMatignonSpectrallyStable_iff (q : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsMatignonSpectrallyStable q M ↔
      ∀ lam : ℂ, Polynomial.aeval lam (M.charpoly) = 0 → q * Real.pi / 2 < |Complex.arg lam| := by
  change Matrix.IsMatignonStable q M ↔ _
  rw [Matrix.isMatignonStable_iff]
  simp only [mul_comm Real.pi q]

/-- Matignon spectral instability condition (Proposition 2.3): there exists a complex eigenvalue
$\lambda$ of $M$ with $|\arg(\lambda)| < q \pi / 2$. -/
@[expose] def IsMatignonSpectrallyUnstable (q : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ lam : ℂ, Polynomial.aeval lam (M.charpoly) = 0 ∧ |Complex.arg lam| < q * Real.pi / 2

/-- Definitional unfolding of `IsMatignonSpectrallyUnstable`. -/
lemma isMatignonSpectrallyUnstable_def (q : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsMatignonSpectrallyUnstable q M =
      (∃ lam : ℂ, Polynomial.aeval lam (M.charpoly) = 0 ∧ |Complex.arg lam| < q * Real.pi / 2) :=
  rfl

/-- For $q \in (0, 1)$, if every complex eigenvalue of $M$ is a strictly negative real number,
then $M$ satisfies `M.IsMatignonStable q`. -/
theorem isMatignonSpectrallyStable_of_all_roots_neg_real {q : ℝ} (hq : q < 1)
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hroots : ∀ lam : ℂ, Polynomial.aeval lam (M.charpoly) = 0 → ∃ r : ℝ, r < 0 ∧ lam = (r : ℂ)) :
    M.IsMatignonStable q := by
  rw [Matrix.isMatignonStable_iff]
  intro lam hlam
  obtain ⟨r, hr, rfl⟩ := hroots lam hlam
  have harg : Complex.arg (r : ℂ) = Real.pi :=
    Complex.arg_eq_pi_iff.mpr ⟨by simpa using hr, by simp⟩
  rw [harg, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- For $q > 0$, if $M$ has a nonnegative real eigenvalue $r \ge 0$, then $M$ satisfies
`IsMatignonSpectrallyUnstable q M` (since $|\arg(r)| = 0 < q \pi / 2$). -/
theorem isMatignonSpectrallyUnstable_of_exists_nonneg_real_root {q : ℝ} (hq : 0 < q)
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hroot : ∃ r : ℝ, 0 ≤ r ∧ Polynomial.aeval (r : ℂ) (M.charpoly) = 0) :
    IsMatignonSpectrallyUnstable q M := by
  obtain ⟨r, hr, hpoly⟩ := hroot
  refine ⟨(r : ℂ), hpoly, ?_⟩
  have harg : Complex.arg (r : ℂ) = 0 :=
    Complex.arg_eq_zero_iff.mpr ⟨by simpa using hr, by simp⟩
  rw [harg, abs_zero]
  positivity

/-- Genuine dynamical Lyapunov stability of an equilibrium $x_e$ for the autonomous Caputo
fractional differential system $D_0^q x(t) = f(x(t))$: transparent abbreviation for
`ODE.IsCaputoLyapunovStable q f xe`. -/
abbrev IsCaputoLyapunovStable (q : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (xe : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ODE.IsCaputoLyapunovStable q f xe

/-- Definitional unfolding of `IsCaputoLyapunovStable`. -/
lemma isCaputoLyapunovStable_iff {q : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {xe : EuclideanSpace ℝ (Fin 3)} :
    IsCaputoLyapunovStable q f xe ↔
      f xe = 0 ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoLocalSol q f T y → ‖y 0 - xe‖ < δ →
        ∀ t ∈ Icc (0 : ℝ) T, ‖y t - xe‖ < ε :=
  ODE.isCaputoLyapunovStable_iff

/-- Genuine dynamical local asymptotic stability of an equilibrium $x_e$ for the autonomous Caputo
fractional differential system $D_0^q x(t) = f(x(t))$ (`Proposition 2.3`, Section 3 line 253):
transparent abbreviation for `ODE.IsCaputoLocallyAsymptoticallyStable q f xe`. -/
abbrev IsCaputoLocallyAsymptoticallyStable (q : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (xe : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ODE.IsCaputoLocallyAsymptoticallyStable q f xe

/-- Definitional unfolding of `IsCaputoLocallyAsymptoticallyStable`. -/
lemma isCaputoLocallyAsymptoticallyStable_iff {q : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {xe : EuclideanSpace ℝ (Fin 3)} :
    IsCaputoLocallyAsymptoticallyStable q f xe ↔
      IsCaputoLyapunovStable q f xe ∧
      ∃ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoGlobalSol q f y → ‖y 0 - xe‖ < δ →
        Tendsto y atTop (𝓝 xe) :=
  ODE.isCaputoLocallyAsymptoticallyStable_iff

/-! ### Feedback-Controlled Fractional-Order Lagrange System -/

/-- Linear state-feedback control `(3.2)` $u(x) = (c_1 x^1, c_2 x^2, c_2 x^3)^T$. -/
@[expose] noncomputable def linearFeedbackControl (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (c₁ * x 0) (c₂ * x 1) (c₂ * x 2)

/-- Feedback-controlled Lagrange vector field `(3.3)` with controls
$u = (c_1 x^1, c_2 x^2, c_2 x^3)^T$. -/
@[expose] noncomputable def controlledLagrangeField (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (x 1 * x 2 + c₁ * x 0) (x 0 * x 2 + c₂ * x 1) (x 0 * x 1 + c₂ * x 2)

/-- Definitional unfolding of `controlledLagrangeField`. -/
lemma controlledLagrangeField_def (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeField c₁ c₂ x =
      vec3 (x 1 * x 2 + c₁ * x 0) (x 0 * x 2 + c₂ * x 1) (x 0 * x 1 + c₂ * x 2) := rfl

@[simp] lemma controlledLagrangeField_zero (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeField c₁ c₂ x 0 = x 1 * x 2 + c₁ * x 0 := rfl

@[simp] lemma controlledLagrangeField_one (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeField c₁ c₂ x 1 = x 0 * x 2 + c₂ * x 1 := rfl

@[simp] lemma controlledLagrangeField_two (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeField c₁ c₂ x 2 = x 0 * x 1 + c₂ * x 2 := rfl

/-- Equation `(3.1)`–`(3.3)`: `controlledLagrangeField c₁ c₂ x` equals `lagrangeField x` plus
the linear feedback control `linearFeedbackControl c₁ c₂ x`. -/
theorem controlledLagrangeField_eq_add_control (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeField c₁ c₂ x = lagrangeField x + linearFeedbackControl c₁ c₂ x := by
  apply euclidean3_ext <;> simp [linearFeedbackControl]

/-- At zero feedback gains $c_1 = c_2 = 0$, `controlledLagrangeField` reduces to
`lagrangeField`. -/
@[simp] theorem controlledLagrangeField_zero_gains :
    controlledLagrangeField 0 0 = lagrangeField := by
  ext x i
  fin_cases i <;> simp [controlledLagrangeField, lagrangeField]

/-- Equilibrium-preserving shifted feedback-controlled Lagrange vector field around $x_e$:
$F^{\mathrm{shift}}_{c_1, c_2, x_e}(x) = f(x) + \mathrm{diag}(c_1, c_2, c_2)(x - x_e)$.
This repairs `(3.3)` so that any uncontrolled equilibrium $x_e \in E_1 \cup E_2 \cup E_3$
remains a genuine equilibrium with the exact same Jacobian $J(x_e, c_1, c_2)$. -/
@[expose] noncomputable def shiftedControlledLagrangeField (c₁ c₂ : ℝ)
    (xe x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (x 1 * x 2 + c₁ * (x 0 - xe 0))
    (x 0 * x 2 + c₂ * (x 1 - xe 1))
    (x 0 * x 1 + c₂ * (x 2 - xe 2))

/-- Definitional unfolding of `shiftedControlledLagrangeField`. -/
lemma shiftedControlledLagrangeField_def (c₁ c₂ : ℝ) (xe x : EuclideanSpace ℝ (Fin 3)) :
    shiftedControlledLagrangeField c₁ c₂ xe x =
      vec3 (x 1 * x 2 + c₁ * (x 0 - xe 0))
        (x 0 * x 2 + c₂ * (x 1 - xe 1))
        (x 0 * x 1 + c₂ * (x 2 - xe 2)) := rfl

@[simp] lemma shiftedControlledLagrangeField_zero (c₁ c₂ : ℝ)
    (xe x : EuclideanSpace ℝ (Fin 3)) :
    shiftedControlledLagrangeField c₁ c₂ xe x 0 = x 1 * x 2 + c₁ * (x 0 - xe 0) := rfl

@[simp] lemma shiftedControlledLagrangeField_one (c₁ c₂ : ℝ)
    (xe x : EuclideanSpace ℝ (Fin 3)) :
    shiftedControlledLagrangeField c₁ c₂ xe x 1 = x 0 * x 2 + c₂ * (x 1 - xe 1) := rfl

@[simp] lemma shiftedControlledLagrangeField_two (c₁ c₂ : ℝ)
    (xe x : EuclideanSpace ℝ (Fin 3)) :
    shiftedControlledLagrangeField c₁ c₂ xe x 2 = x 0 * x 1 + c₂ * (x 2 - xe 2) := rfl

/-- At the origin $x_e = e_0$, `shiftedControlledLagrangeField` equals
`controlledLagrangeField`. -/
@[simp] theorem shiftedControlledLagrangeField_eqPt0 (c₁ c₂ : ℝ) :
    shiftedControlledLagrangeField c₁ c₂ eqPt0 = controlledLagrangeField c₁ c₂ := by
  ext x i
  fin_cases i <;> simp [shiftedControlledLagrangeField, controlledLagrangeField]

/-- Every uncontrolled equilibrium $x_e$ ($f(x_e) = 0$) is a genuine equilibrium of
`shiftedControlledLagrangeField c₁ c₂ xe`. -/
theorem shiftedControlledLagrangeField_self_eq_zero {c₁ c₂ : ℝ}
    {xe : EuclideanSpace ℝ (Fin 3)} (hxe : lagrangeField xe = 0) :
    shiftedControlledLagrangeField c₁ c₂ xe xe = 0 := by
  have h0 : xe 1 * xe 2 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hxe
  have h1 : xe 0 * xe 2 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hxe
  have h2 : xe 0 * xe 1 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hxe
  apply euclidean3_ext <;> simp [h0, h1, h2]

/-- Jacobian matrix $J(x, c_1, c_2)$ of the controlled Lagrange system `(3.3)` (and of its
shifted-feedback repair). -/
@[expose] def controlledJacobian (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c₁
    else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then c₂
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then x 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then x 1
    else x 0

/-- At zero feedback gains $c_1 = c_2 = 0$, `controlledJacobian` reduces to
`lagrangeJacobian`. -/
@[simp] theorem controlledJacobian_zero_gains (x : EuclideanSpace ℝ (Fin 3)) :
    controlledJacobian 0 0 x = lagrangeJacobian x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [controlledJacobian, lagrangeJacobian]

/-- Exact Fréchet derivative of `shiftedControlledLagrangeField c₁ c₂ xe` at any
$x \in \mathbb{R}^3$ equals the linear operator defined by `controlledJacobian c₁ c₂ x`. -/
theorem hasFDerivAt_shiftedControlledLagrangeField (c₁ c₂ : ℝ)
    (xe x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (shiftedControlledLagrangeField c₁ c₂ xe)
      (Matrix.toEuclideanLin (controlledJacobian c₁ c₂ x)).toContinuousLinearMap x := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 * y 2 + c₁ * (y 0 - xe 0))
      (x 1 • p2 + x 2 • p1 + c₁ • p0) x := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 * y 2)
        (x 1 • p2 + x 2 • p1) x := by
      simpa [p1, p2, add_comm] using p1.hasFDerivAt.fun_mul p2.hasFDerivAt
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c₁ * (y 0 - xe 0))
        (c₁ • p0) x := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 - xe 0) p0 x :=
        p0.hasFDerivAt.sub_const (xe 0)
      simpa using hsub.const_mul c₁
    exact hmul.fun_add hlin
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * y 2 + c₂ * (y 1 - xe 1))
      (x 0 • p2 + x 2 • p0 + c₂ • p1) x := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * y 2)
        (x 0 • p2 + x 2 • p0) x := by
      simpa [p0, p2, add_comm] using p0.hasFDerivAt.fun_mul p2.hasFDerivAt
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c₂ * (y 1 - xe 1))
        (c₂ • p1) x := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 - xe 1) p1 x :=
        p1.hasFDerivAt.sub_const (xe 1)
      simpa using hsub.const_mul c₂
    exact hmul.fun_add hlin
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * y 1 + c₂ * (y 2 - xe 2))
      (x 0 • p1 + x 1 • p0 + c₂ • p2) x := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * y 1)
        (x 0 • p1 + x 1 • p0) x := by
      simpa [p0, p1, add_comm] using p0.hasFDerivAt.fun_mul p1.hasFDerivAt
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c₂ * (y 2 - xe 2))
        (c₂ • p2) x := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 - xe 2) p2 x :=
        p2.hasFDerivAt.sub_const (xe 2)
      simpa using hsub.const_mul c₂
    exact hmul.fun_add hlin
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ![y 1 * y 2 + c₁ * (y 0 - xe 0), y 0 * y 2 + c₂ * (y 1 - xe 1),
        y 0 * y 1 + c₂ * (y 2 - xe 2)])
      (ContinuousLinearMap.pi ![x 1 • p2 + x 2 • p1 + c₁ • p0,
        x 0 • p2 + x 2 • p0 + c₂ • p1, x 0 • p1 + x 1 • p0 + c₂ • p2]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  · simp [p0, p1, p2, controlledJacobian, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  · simp [p0, p1, p2, controlledJacobian, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  · simp [p0, p1, p2, controlledJacobian, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring

/-- Exact Fréchet derivative of `controlledLagrangeField c₁ c₂` at any $x \in \mathbb{R}^3$ equals
the linear operator defined by `controlledJacobian c₁ c₂ x`. -/
theorem hasFDerivAt_controlledLagrangeField (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (controlledLagrangeField c₁ c₂)
      (Matrix.toEuclideanLin (controlledJacobian c₁ c₂ x)).toContinuousLinearMap x := by
  simpa only [shiftedControlledLagrangeField_eqPt0] using
    hasFDerivAt_shiftedControlledLagrangeField c₁ c₂ eqPt0 x

/-- Exact Fréchet derivative of `lagrangeField` at any $x \in \mathbb{R}^3$ equals the linear
operator defined by `lagrangeJacobian x`. -/
theorem hasFDerivAt_lagrangeField (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt lagrangeField
      (Matrix.toEuclideanLin (lagrangeJacobian x)).toContinuousLinearMap x := by
  simpa only [controlledLagrangeField_zero_gains, controlledJacobian_zero_gains] using
    hasFDerivAt_controlledLagrangeField 0 0 x

end Papers.arxiv_2211_11459
