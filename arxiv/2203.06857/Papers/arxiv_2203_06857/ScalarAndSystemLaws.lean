module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Arun, Phoolan Prasad, "System of
   kinematical conservation laws (KCL) a review article", arXiv:2203.06857,
   https://arxiv.org/abs/2203.06857. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Entropy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2203_06857.ScalarBalanceAndShocks

/-!
# One-Dimensional Systems of Conservation Laws and Polytropic Euler Gasdynamics

Formalizes Section 4 of K. R. Arun and Phoolan Prasad, *System of Kinematical Conservation Laws
(KCL): A Review Article* (`arXiv:2203.06857v1`), under standard Lean axioms (complementing
`Papers.arxiv_2203_06857.ScalarBalanceAndShocks` and
`Papers.arxiv_2203_06857.ScalarEntropyWellPosedness`, which formalize Sections 2–3):

1. **General $n$-component $1\mathrm{D}$ systems of conservation laws**: integral conservation
   balance, divergence-form conservation PDE, and Jacobian quasilinear PDE on
   `EuclideanSpace ℝ (Fin n)`, together with their equivalences under $C^1$ regularity and
   invertible state Jacobian.
2. **One-dimensional polytropic Euler gasdynamics**: primitive state $(\rho, q, p)$,
   quasilinear matrix form, sound speed $a = \sqrt{\gamma p / \rho}$, exact characteristic
   polynomial $(X - (q - a))(X - q)(X - (q + a))$ and eigenvectors/eigenvalues,
   supersonic/subsonic relative velocities for forward-facing $3$-shocks, and strict specific
   entropy increase across Rankine–Hugoniot normal shocks.

## Main declarations

- **General systems**: `SatisfiesSystemIntegralBalanceOn`, `SatisfiesSystemConservationPDEOn`,
  `SatisfiesSystemQuasilinearPDEOn`, `systemJacobianMatrix`,
  `satisfiesSystemIntegralBalanceOn_iff_pde`, `satisfiesSystemConservationPDEOn_iff_quasilinear`,
  `satisfiesSystemQuasilinearPDEOn_iff_solved`.
- **Polytropic Euler gasdynamics**: `polytropicEulerState`, `polytropicEulerMatrix`,
  `SatisfiesPolytropicEuler1DOn`, `satisfiesPolytropicEuler1DOn_iff_matrix`,
  `polytropicSoundSpeed`, `charpoly_polytropicEulerMatrix`,
  `exists_mulVec_polytropicEulerMatrix_eq_smul_iff`, `IsForwardFacingThreeShock`,
  `IsForwardFacingThreeShock.supersonic_ahead`, `IsForwardFacingThreeShock.mach_ahead_gt_one`,
  `IsForwardFacingThreeShock.subsonic_behind`, `polytropicNormalShock_forwardFacing_and_entropy`.

## Source correspondence

- `KCL_review_article.tex` (`arXiv:2203.06857v1`), Section 4:
  - Eqs. (4.1)–(4.3): `SatisfiesSystemIntegralBalanceOn`,
    `SatisfiesSystemConservationPDEOn`, `SatisfiesSystemQuasilinearPDEOn`, `systemJacobianMatrix`,
    `satisfiesSystemIntegralBalanceOn_iff_pde`, `satisfiesSystemConservationPDEOn_iff_quasilinear`,
    `satisfiesSystemQuasilinearPDEOn_iff_solved`.
  - Eqs. (4.4)–(4.9) (labeled `4.8`–`4.13` in source): `polytropicEulerState`,
    `polytropicEulerMatrix`, `SatisfiesPolytropicEuler1DOn`,
    `satisfiesPolytropicEuler1DOn_iff_matrix`, `polytropicSoundSpeed`,
    `charpoly_polytropicEulerMatrix`, `exists_mulVec_polytropicEulerMatrix_eq_smul_iff`.
  - Forward-facing $3$-shock inequalities and entropy increase: `IsForwardFacingThreeShock`,
    `IsForwardFacingThreeShock.supersonic_ahead`, `IsForwardFacingThreeShock.mach_ahead_gt_one`,
    `IsForwardFacingThreeShock.subsonic_behind`, `polytropicNormalShock_forwardFacing_and_entropy`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Interval Matrix
open MeasureTheory Set

namespace Papers.arxiv_2203_06857

/-! ### Section 3: One-Dimensional Systems and Polytropic Euler Gasdynamics (Section 4) -/

section SystemConservationLaws

/-- Integral conservation balance for an $n$-component system on `EuclideanSpace ℝ (Fin n)`:
$\frac{d}{dt} \int_{x_\ell}^{x_r} \mathbf{H}(\mathbf{u}(x, t))\,dx =
\mathbf{F}(\mathbf{u}(x_\ell, t)) - \mathbf{F}(\mathbf{u}(x_r, t))$. -/
@[expose]
def SatisfiesSystemIntegralBalanceOn {n : ℕ} (Ix It : Set ℝ)
    (H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
    HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t

lemma satisfiesSystemIntegralBalanceOn_def {n : ℕ} (Ix It : Set ℝ)
    (H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesSystemIntegralBalanceOn Ix It H F u =
      ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
        HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t := rfl

@[simp, grind =]
lemma satisfiesSystemIntegralBalanceOn_iff {n : ℕ} {Ix It : Set ℝ}
    {H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesSystemIntegralBalanceOn Ix It H F u ↔
      ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
        HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t :=
  Iff.rfl

/-- Conservative system PDE $\partial_t \mathbf{H}(\mathbf{u}) + \partial_x \mathbf{F}(\mathbf{u})
= 0$ on $I_x \times I_t$. -/
@[expose]
def SatisfiesSystemConservationPDEOn {n : ℕ} (Ix It : Set ℝ)
    (H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ H (u x s)) t + deriv (fun y ↦ F (u y t)) x = 0

lemma satisfiesSystemConservationPDEOn_def {n : ℕ} (Ix It : Set ℝ)
    (H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesSystemConservationPDEOn Ix It H F u =
      ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ H (u x s)) t + deriv (fun y ↦ F (u y t)) x = 0 := rfl

@[simp, grind =]
lemma satisfiesSystemConservationPDEOn_iff {n : ℕ} {Ix It : Set ℝ}
    {H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesSystemConservationPDEOn Ix It H F u ↔
      ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ H (u x s)) t + deriv (fun y ↦ F (u y t)) x = 0 :=
  Iff.rfl

/-- Quasilinear system PDE $D\mathbf{H}(\mathbf{u}) \mathbf{u}_t +
D\mathbf{F}(\mathbf{u}) \mathbf{u}_x = 0$ on $I_x \times I_t$. -/
@[expose]
def SatisfiesSystemQuasilinearPDEOn {n : ℕ} (Ix It : Set ℝ)
    (H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It,
    (fderiv ℝ H (u x t)) (deriv (fun s ↦ u x s) t) +
      (fderiv ℝ F (u x t)) (deriv (fun y ↦ u y t) x) = 0

lemma satisfiesSystemQuasilinearPDEOn_def {n : ℕ} (Ix It : Set ℝ)
    (H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesSystemQuasilinearPDEOn Ix It H F u =
      ∀ x ∈ Ix, ∀ t ∈ It,
        (fderiv ℝ H (u x t)) (deriv (fun s ↦ u x s) t) +
          (fderiv ℝ F (u x t)) (deriv (fun y ↦ u y t) x) = 0 := rfl

@[simp, grind =]
lemma satisfiesSystemQuasilinearPDEOn_iff {n : ℕ} {Ix It : Set ℝ}
    {H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesSystemQuasilinearPDEOn Ix It H F u ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        (fderiv ℝ H (u x t)) (deriv (fun s ↦ u x s) t) +
          (fderiv ℝ F (u x t)) (deriv (fun y ↦ u y t) x) = 0 :=
  Iff.rfl

/-- Coordinate Jacobian matrix $[\nabla_{\mathbf{u}} \mathbf{G}]_{ij} = \partial G_i / \partial u_j$
of a map $\mathbf{G} : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n) \to
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$. -/
@[expose]
noncomputable def systemJacobianMatrix {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ G v (EuclideanSpace.single j 1)) i

lemma systemJacobianMatrix_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    systemJacobianMatrix G v =
      Matrix.of fun i j ↦ (fderiv ℝ G v (EuclideanSpace.single j 1)) i := rfl

@[simp, grind =]
lemma systemJacobianMatrix_apply {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    systemJacobianMatrix G v i j = (fderiv ℝ G v (EuclideanSpace.single j 1)) i := rfl

/-- Matrix-vector multiplication by `systemJacobianMatrix G v` coincides componentwise with
application of the Fréchet derivative `fderiv ℝ G v`. -/
theorem systemJacobianMatrix_mulVec {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v w : EuclideanSpace ℝ (Fin n)) :
    Matrix.mulVec (systemJacobianMatrix G v) (fun j ↦ w j) = fun i ↦ (fderiv ℝ G v w) i := by
  ext i
  have hw : w = ∑ j : Fin n, w j • EuclideanSpace.single j 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw, map_sum]
  simp [Matrix.mulVec_apply_eq_sum, mul_comm (w _)]

/-- For $C^1$ maps $\mathbf{H}, \mathbf{F}$ and a $C^1$ vector field $\mathbf{u}$ on an open
spatial interval $I_x$ and open time domain $I_t$, the integral system balance is equivalent to
$\partial_t \mathbf{H}(\mathbf{u}) + \partial_x \mathbf{F}(\mathbf{u}) = 0$. -/
theorem satisfiesSystemIntegralBalanceOn_iff_pde {n : ℕ} {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ix ×ˢ It)) :
    SatisfiesSystemIntegralBalanceOn Ix It H F u ↔
      SatisfiesSystemConservationPDEOn Ix It H F u :=
  integral_balance_iff_divergence_pde hIx hIx_conv hIt (hH.comp_contDiffOn hu)
    (hF.comp_contDiffOn hu)

/-- Under pointwise differentiability of $\mathbf{H}$, $\mathbf{F}$, and $\mathbf{u}$, the
conservative system PDE $\partial_t \mathbf{H}(\mathbf{u}) + \partial_x \mathbf{F}(\mathbf{u}) = 0$
is equivalent to $D\mathbf{H}(\mathbf{u}) \mathbf{u}_t + D\mathbf{F}(\mathbf{u}) \mathbf{u}_x =
0$. -/
theorem satisfiesSystemConservationPDEOn_iff_quasilinear {n : ℕ} {Ix It : Set ℝ}
    {H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hH : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ H (u x t))
    (hF : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ F (u x t))
    (hut : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hux : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ u y t) x) :
    SatisfiesSystemConservationPDEOn Ix It H F u ↔
      SatisfiesSystemQuasilinearPDEOn Ix It H F u := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hdH : deriv (fun s ↦ H (u x s)) t =
      (fderiv ℝ H (u x t)) (deriv (fun s ↦ u x s) t) :=
    ((hH x hx t ht).hasFDerivAt.comp_hasDerivAt t (hut x hx t ht).hasDerivAt).deriv
  have hdF : deriv (fun y ↦ F (u y t)) x =
      (fderiv ℝ F (u x t)) (deriv (fun y ↦ u y t) x) :=
    ((hF x hx t ht).hasFDerivAt.comp_hasDerivAt x (hux x hx t ht).hasDerivAt).deriv
  rw [hdH, hdF]

/-- When the Jacobian $A(x, t) = D\mathbf{H}(\mathbf{u}(x, t))$ is invertible at every
$(x, t) \in I_x \times I_t$, the quasilinear system $A \mathbf{u}_t + B \mathbf{u}_x = 0$ is
equivalent to $\mathbf{u}_t + A^{-1}(B \mathbf{u}_x) = 0$. -/
theorem satisfiesSystemQuasilinearPDEOn_iff_solved {n : ℕ} {Ix It : Set ℝ}
    {H F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (A : ℝ → ℝ → (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hA : ∀ x ∈ Ix, ∀ t ∈ It,
      (A x t : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ H (u x t)) :
    SatisfiesSystemQuasilinearPDEOn Ix It H F u ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ u x s) t +
          (A x t).symm ((fderiv ℝ F (u x t)) (deriv (fun y ↦ u y t) x)) = 0 := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  rw [← hA x hx t ht]
  constructor <;> intro h
  · have hsym := congrArg (A x t).symm h
    simpa [map_add] using hsym
  · have happ := congrArg (A x t) h
    simpa [map_add] using happ

end SystemConservationLaws

section PolytropicEuler1D

/-- Primitive state vector $\mathbf{u} = (\rho, q, p) \in \mathbb{R}^3$ for one-dimensional
polytropic gasdynamics. -/
@[expose]
def polytropicEulerState (ρ q p : ℝ) (i : Fin 3) : ℝ :=
  match i.1 with
  | 0 => ρ
  | 1 => q
  | _ => p

lemma polytropicEulerState_def (ρ q p : ℝ) :
    polytropicEulerState ρ q p = fun i : Fin 3 ↦
      match i.1 with
      | 0 => ρ
      | 1 => q
      | _ => p := rfl

@[simp, grind =] lemma polytropicEulerState_zero (ρ q p : ℝ) :
    polytropicEulerState ρ q p 0 = ρ := rfl
@[simp, grind =] lemma polytropicEulerState_one (ρ q p : ℝ) :
    polytropicEulerState ρ q p 1 = q := rfl
@[simp, grind =] lemma polytropicEulerState_two (ρ q p : ℝ) :
    polytropicEulerState ρ q p 2 = p := rfl

/-- Quasilinear coefficient matrix for the $1\mathrm{D}$ polytropic Euler equations in primitive
variables $(\rho, q, p)$:
\[
  \begin{pmatrix}
    q & \rho & 0 \\
    0 & q & 1/\rho \\
    0 & \gamma p & q
  \end{pmatrix}.
\] -/
@[expose]
noncomputable def polytropicEulerMatrix (γ ρ q p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => q
    | 0, 1 => ρ
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => q
    | 1, 2 => 1 / ρ
    | 2, 0 => 0
    | 2, 1 => γ * p
    | 2, 2 => q
    | _, _ => 0

lemma polytropicEulerMatrix_def (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => q
      | 0, 1 => ρ
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => q
      | 1, 2 => 1 / ρ
      | 2, 0 => 0
      | 2, 1 => γ * p
      | 2, 2 => q
      | _, _ => 0 := rfl

@[simp, grind =] lemma polytropicEulerMatrix_00 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 0 0 = q := rfl
@[simp, grind =] lemma polytropicEulerMatrix_01 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 0 1 = ρ := rfl
@[simp, grind =] lemma polytropicEulerMatrix_02 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 0 2 = 0 := rfl
@[simp, grind =] lemma polytropicEulerMatrix_10 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 1 0 = 0 := rfl
@[simp, grind =] lemma polytropicEulerMatrix_11 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 1 1 = q := rfl
@[simp, grind =] lemma polytropicEulerMatrix_12 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 1 2 = 1 / ρ := rfl
@[simp, grind =] lemma polytropicEulerMatrix_20 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 2 0 = 0 := rfl
@[simp, grind =] lemma polytropicEulerMatrix_21 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 2 1 = γ * p := rfl
@[simp, grind =] lemma polytropicEulerMatrix_22 (γ ρ q p : ℝ) :
    polytropicEulerMatrix γ ρ q p 2 2 = q := rfl

/-- One-dimensional polytropic Euler equations in primitive variables $(\rho, q, p)$:
$\rho_t + q \rho_x + \rho q_x = 0$, $q_t + q q_x + \rho^{-1} p_x = 0$, and
$p_t + q p_x + \gamma p q_x = 0$. -/
@[expose]
def SatisfiesPolytropicEuler1DOn (Ix It : Set ℝ) (γ : ℝ) (ρ q p : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It,
    deriv (fun s ↦ ρ x s) t + q x t * deriv (fun y ↦ ρ y t) x +
      ρ x t * deriv (fun y ↦ q y t) x = 0 ∧
    deriv (fun s ↦ q x s) t + q x t * deriv (fun y ↦ q y t) x +
      (1 / ρ x t) * deriv (fun y ↦ p y t) x = 0 ∧
    deriv (fun s ↦ p x s) t + q x t * deriv (fun y ↦ p y t) x +
      γ * p x t * deriv (fun y ↦ q y t) x = 0

lemma satisfiesPolytropicEuler1DOn_def (Ix It : Set ℝ) (γ : ℝ) (ρ q p : ℝ → ℝ → ℝ) :
    SatisfiesPolytropicEuler1DOn Ix It γ ρ q p =
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ ρ x s) t + q x t * deriv (fun y ↦ ρ y t) x +
          ρ x t * deriv (fun y ↦ q y t) x = 0 ∧
        deriv (fun s ↦ q x s) t + q x t * deriv (fun y ↦ q y t) x +
          (1 / ρ x t) * deriv (fun y ↦ p y t) x = 0 ∧
        deriv (fun s ↦ p x s) t + q x t * deriv (fun y ↦ p y t) x +
          γ * p x t * deriv (fun y ↦ q y t) x = 0 := rfl

@[simp, grind =]
lemma satisfiesPolytropicEuler1DOn_iff {Ix It : Set ℝ} {γ : ℝ} {ρ q p : ℝ → ℝ → ℝ} :
    SatisfiesPolytropicEuler1DOn Ix It γ ρ q p ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ ρ x s) t + q x t * deriv (fun y ↦ ρ y t) x +
          ρ x t * deriv (fun y ↦ q y t) x = 0 ∧
        deriv (fun s ↦ q x s) t + q x t * deriv (fun y ↦ q y t) x +
          (1 / ρ x t) * deriv (fun y ↦ p y t) x = 0 ∧
        deriv (fun s ↦ p x s) t + q x t * deriv (fun y ↦ p y t) x +
          γ * p x t * deriv (fun y ↦ q y t) x = 0 :=
  Iff.rfl

/-- Under pointwise differentiability of $(\rho, q, p)$, the componentwise $1\mathrm{D}$ polytropic
Euler equations are equivalent to the matrix quasilinear system
$\mathbf{u}_t + M(\gamma, \rho, q, p) \mathbf{u}_x = 0$. -/
theorem satisfiesPolytropicEuler1DOn_iff_matrix {Ix It : Set ℝ} {γ : ℝ} {ρ q p : ℝ → ℝ → ℝ}
    (hρt : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hqt : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun s ↦ q x s) t)
    (hpt : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun s ↦ p x s) t)
    (hρx : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hqx : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hpx : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ p y t) x) :
    SatisfiesPolytropicEuler1DOn Ix It γ ρ q p ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ polytropicEulerState (ρ x s) (q x s) (p x s)) t +
          Matrix.mulVec (polytropicEulerMatrix γ (ρ x t) (q x t) (p x t))
            (deriv (fun y ↦ polytropicEulerState (ρ y t) (q y t) (p y t)) x) = 0 := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hdt : HasDerivAt (fun s ↦ polytropicEulerState (ρ x s) (q x s) (p x s))
      (polytropicEulerState (deriv (fun s ↦ ρ x s) t)
        (deriv (fun s ↦ q x s) t) (deriv (fun s ↦ p x s) t)) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hρt x hx t ht).hasDerivAt
      · exact (hqt x hx t ht).hasDerivAt
      · exact (hpt x hx t ht).hasDerivAt
  have hdx : HasDerivAt (fun y ↦ polytropicEulerState (ρ y t) (q y t) (p y t))
      (polytropicEulerState (deriv (fun y ↦ ρ y t) x)
        (deriv (fun y ↦ q y t) x) (deriv (fun y ↦ p y t) x)) x :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hρx x hx t ht).hasDerivAt
      · exact (hqx x hx t ht).hasDerivAt
      · exact (hpx x hx t ht).hasDerivAt
  rw [hdt.deriv, hdx.deriv]
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
      change deriv (fun s ↦ ρ x s) t + (q x t * deriv (fun y ↦ ρ y t) x +
        ρ x t * deriv (fun y ↦ q y t) x + 0 * deriv (fun y ↦ p y t) x) = 0
      linarith
    · simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
      change deriv (fun s ↦ q x s) t + (0 * deriv (fun y ↦ ρ y t) x +
        q x t * deriv (fun y ↦ q y t) x + (1 / ρ x t) * deriv (fun y ↦ p y t) x) = 0
      linarith
    · simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
      change deriv (fun s ↦ p x s) t + (0 * deriv (fun y ↦ ρ y t) x +
        γ * p x t * deriv (fun y ↦ q y t) x + q x t * deriv (fun y ↦ p y t) x) = 0
      linarith
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
      polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two,
      polytropicEulerMatrix_00, polytropicEulerMatrix_01, polytropicEulerMatrix_02,
      polytropicEulerMatrix_10, polytropicEulerMatrix_11, polytropicEulerMatrix_12,
      polytropicEulerMatrix_20, polytropicEulerMatrix_21, polytropicEulerMatrix_22] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Polytropic local sound speed $a(\gamma, \rho, p) = \sqrt{\gamma p / \rho}$. -/
@[expose]
noncomputable def polytropicSoundSpeed (γ ρ p : ℝ) : ℝ :=
  Real.sqrt (γ * p / ρ)

lemma polytropicSoundSpeed_def (γ ρ p : ℝ) :
    polytropicSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := rfl

@[simp, grind =]
lemma polytropicSoundSpeed_apply (γ ρ p : ℝ) :
    polytropicSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := rfl

/-- Strict positivity $a(\gamma, \rho, p) > 0$ for $\gamma > 0$, $\rho > 0$, $p > 0$. -/
theorem polytropicSoundSpeed_pos {γ ρ p : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < polytropicSoundSpeed γ ρ p :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)

/-- Sound-speed square relation $a(\gamma, \rho, p)^2 = \gamma p / \rho$ for $\gamma > 0$,
$\rho > 0$, $p > 0$. -/
theorem sq_polytropicSoundSpeed {γ ρ p : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    polytropicSoundSpeed γ ρ p ^ 2 = γ * p / ρ :=
  Real.sq_sqrt (div_pos (mul_pos hγ hp) hρ).le

/-- Exact factored characteristic polynomial of `polytropicEulerMatrix γ ρ q p`: for $\gamma > 0$,
$\rho > 0$, $p > 0$ and $a = \sqrt{\gamma p / \rho}$,
$\chi_M(X) = (X - (q - a))(X - q)(X - (q + a))$. -/
theorem charpoly_polytropicEulerMatrix {γ ρ q p : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    (polytropicEulerMatrix γ ρ q p).charpoly =
      (Polynomial.X - Polynomial.C (q - polytropicSoundSpeed γ ρ p)) *
        (Polynomial.X - Polynomial.C q) *
        (Polynomial.X - Polynomial.C (q + polytropicSoundSpeed γ ρ p)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, polytropicEulerMatrix_00, polytropicEulerMatrix_01,
    polytropicEulerMatrix_02, polytropicEulerMatrix_10, polytropicEulerMatrix_11,
    polytropicEulerMatrix_12, polytropicEulerMatrix_20, polytropicEulerMatrix_21,
    polytropicEulerMatrix_22, map_zero, neg_zero, zero_mul, mul_zero, sub_zero, add_zero]
  have hprod : (-Polynomial.C (1 / ρ)) * (-Polynomial.C (γ * p)) =
      Polynomial.C (polytropicSoundSpeed γ ρ p) ^ 2 := by
    rw [neg_mul_neg, ← Polynomial.C_mul, ← Polynomial.C_pow,
      sq_polytropicSoundSpeed hγ hρ hp, one_div_mul_eq_div]
  rw [show (Polynomial.X - Polynomial.C q) * (-Polynomial.C (1 / ρ)) * (-Polynomial.C (γ * p)) =
      (Polynomial.X - Polynomial.C q) * ((-Polynomial.C (1 / ρ)) * (-Polynomial.C (γ * p)))
    from mul_assoc _ _ _, hprod, map_sub, map_add]
  ring

/-- Eigenvalues of `polytropicEulerMatrix γ ρ q p` for $\gamma > 0$, $\rho > 0$, $p > 0$: a scalar
$c \in \mathbb{R}$ admits a non-zero right eigenvector $v \in \mathbb{R}^3$ if and only if
$c \in \{q - a, q, q + a\}$ where $a = \sqrt{\gamma p / \rho}$. -/
theorem exists_mulVec_polytropicEulerMatrix_eq_smul_iff {γ ρ q p c : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ Matrix.mulVec (polytropicEulerMatrix γ ρ q p) v = c • v) ↔
      c = q - polytropicSoundSpeed γ ρ p ∨ c = q ∨ c = q + polytropicSoundSpeed γ ρ p := by
  let a := polytropicSoundSpeed γ ρ p
  have ha_pos : 0 < a := polytropicSoundSpeed_pos hγ hρ hp
  have ha_sq : a ^ 2 = γ * p / ρ := sq_polytropicSoundSpeed hγ hρ hp
  have hγp : γ * p = ρ * a ^ 2 := by rw [ha_sq, mul_div_cancel₀ _ hρ.ne']
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    have h0 := congrFun hv_eq 0
    have h1 := congrFun hv_eq 1
    have h2 := congrFun hv_eq 2
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      polytropicEulerMatrix_00, polytropicEulerMatrix_01, polytropicEulerMatrix_02,
      polytropicEulerMatrix_10, polytropicEulerMatrix_11, polytropicEulerMatrix_12,
      polytropicEulerMatrix_20, polytropicEulerMatrix_21, polytropicEulerMatrix_22] at h0 h1 h2
    by_cases hv1 : v 1 = 0
    · have hv2 : v 2 = 0 := by
        have h1' : (1 / ρ) * v 2 = 0 := by
          rw [hv1] at h1
          linarith
        exact (mul_eq_zero.mp h1').resolve_left (one_div_ne_zero hρ.ne')
      have hv0 : v 0 ≠ 0 := fun h0z ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
      have hcq : (c - q) * v 0 = 0 := by
        rw [hv1] at h0
        linarith
      exact Or.inr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hcq).resolve_right hv0)))
    · have hv2 : v 2 = ρ * (c - q) * v 1 := by
        have h1' : (1 / ρ) * v 2 = (c - q) * v 1 := by linarith
        calc v 2 = ρ * ((1 / ρ) * v 2) := by field_simp [hρ.ne']
          _ = ρ * (c - q) * v 1 := by rw [h1']; ring
      have hsq : ρ * ((c - q) ^ 2 - a ^ 2) * v 1 = 0 := by
        calc ρ * ((c - q) ^ 2 - a ^ 2) * v 1
            = (c - q) * (ρ * (c - q) * v 1) - (ρ * a ^ 2) * v 1 := by ring
          _ = (c - q) * v 2 - (γ * p) * v 1 := by rw [hv2, hγp]
          _ = 0 := by linarith
      have hsq0 : (c - q) ^ 2 - a ^ 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hv1)).resolve_left hρ.ne'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq0) with heq | heq
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (by linarith)
  have hsqrt : √(ρ * a ^ 2 / ρ) = a := by
    rw [mul_div_cancel_left₀ _ hρ.ne', Real.sqrt_sq ha_pos.le]
  · rintro (rfl | rfl | rfl)
    · refine ⟨polytropicEulerState (-ρ) a (-ρ * a ^ 2),
        fun h ↦ ha_pos.ne' (congrFun h 1 : polytropicEulerState (-ρ) a (-ρ * a ^ 2) 1 = 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        erw [polytropicEulerMatrix_00, polytropicEulerMatrix_01, polytropicEulerMatrix_02,
          polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two]
        rw [show polytropicSoundSpeed γ ρ p = a from rfl]; ring
      · simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        erw [polytropicEulerMatrix_10, polytropicEulerMatrix_11, polytropicEulerMatrix_12,
          polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two]
        rw [show polytropicSoundSpeed γ ρ p = a from rfl]; field_simp [hρ.ne']; ring
      · simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        erw [polytropicEulerMatrix_20, polytropicEulerMatrix_21, polytropicEulerMatrix_22,
          polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two, hγp]
        rw [show polytropicSoundSpeed γ ρ p = a from rfl]; ring
    · refine ⟨polytropicEulerState 1 0 0,
        fun h ↦ one_ne_zero (congrFun h 0 : polytropicEulerState 1 0 0 0 = 0), ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    · refine ⟨polytropicEulerState ρ a (ρ * a ^ 2),
        fun h ↦ ha_pos.ne' (congrFun h 1 : polytropicEulerState ρ a (ρ * a ^ 2) 1 = 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        erw [polytropicEulerMatrix_00, polytropicEulerMatrix_01, polytropicEulerMatrix_02,
          polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two]
        rw [show polytropicSoundSpeed γ ρ p = a from rfl]; ring
      · simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        erw [polytropicEulerMatrix_10, polytropicEulerMatrix_11, polytropicEulerMatrix_12,
          polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two]
        rw [show polytropicSoundSpeed γ ρ p = a from rfl]; field_simp [hρ.ne']; ring
      · simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        erw [polytropicEulerMatrix_20, polytropicEulerMatrix_21, polytropicEulerMatrix_22,
          polytropicEulerState_zero, polytropicEulerState_one, polytropicEulerState_two, hγp]
        rw [show polytropicSoundSpeed γ ρ p = a from rfl]; ring

/-- Lax admissibility inequality $q_r + a_r < S < q_\ell + a_\ell$ for a forward-facing shock in
the third characteristic field $c_3 = q + a$ separating behind-shock left state
$(\rho_\ell, q_\ell, p_\ell)$ and ahead-of-shock right state $(\rho_r, q_r, p_r)$. -/
@[expose]
def IsForwardFacingThreeShock (γ S ρℓ qℓ pℓ ρr qr pr : ℝ) : Prop :=
  qr + polytropicSoundSpeed γ ρr pr < S ∧ S < qℓ + polytropicSoundSpeed γ ρℓ pℓ

lemma isForwardFacingThreeShock_def (γ S ρℓ qℓ pℓ ρr qr pr : ℝ) :
    IsForwardFacingThreeShock γ S ρℓ qℓ pℓ ρr qr pr =
      (qr + polytropicSoundSpeed γ ρr pr < S ∧ S < qℓ + polytropicSoundSpeed γ ρℓ pℓ) := rfl

@[simp, grind =]
lemma isForwardFacingThreeShock_iff {γ S ρℓ qℓ pℓ ρr qr pr : ℝ} :
    IsForwardFacingThreeShock γ S ρℓ qℓ pℓ ρr qr pr ↔
      qr + polytropicSoundSpeed γ ρr pr < S ∧ S < qℓ + polytropicSoundSpeed γ ρℓ pℓ :=
  Iff.rfl

/-- A forward-facing $3$-shock moves at supersonic relative speed $S - q_r > a_r$ with respect to
the fluid state ahead of the shock. -/
theorem IsForwardFacingThreeShock.supersonic_ahead {γ S ρℓ qℓ pℓ ρr qr pr : ℝ}
    (h : IsForwardFacingThreeShock γ S ρℓ qℓ pℓ ρr qr pr) :
    polytropicSoundSpeed γ ρr pr < S - qr := by
  linarith [h.1]

/-- For $\gamma > 0$, $\rho_r > 0$, $p_r > 0$, the upstream relative Mach number
$M = (S - q_r) / a_r$ of a forward-facing $3$-shock is strictly greater than $1$. -/
theorem IsForwardFacingThreeShock.mach_ahead_gt_one {γ S ρℓ qℓ pℓ ρr qr pr : ℝ}
    (h : IsForwardFacingThreeShock γ S ρℓ qℓ pℓ ρr qr pr)
    (hγ : 0 < γ) (hρr : 0 < ρr) (hpr : 0 < pr) :
    1 < (S - qr) / polytropicSoundSpeed γ ρr pr :=
  (one_lt_div (polytropicSoundSpeed_pos hγ hρr hpr)).mpr h.supersonic_ahead

/-- A forward-facing $3$-shock moves at subsonic relative speed $S - q_\ell < a_\ell$ with respect
to the fluid state behind the shock. -/
theorem IsForwardFacingThreeShock.subsonic_behind {γ S ρℓ qℓ pℓ ρr qr pr : ℝ}
    (h : IsForwardFacingThreeShock γ S ρℓ qℓ pℓ ρr qr pr) :
    S - qℓ < polytropicSoundSpeed γ ρℓ pℓ := by
  linarith [h.2]

/-- **Rankine–Hugoniot Forward-Facing $3$-Shock and Thermodynamic Entropy Increase**: for any
polytropic gas with $\gamma > 1$, ahead-of-shock state $(\rho_r, q_r, p_r)$
($\rho_r > 0, p_r > 0$), and supersonic shock speed $S > q_r + a_r$ with upstream Mach number
$M = (S - q_r) / a_r$, the Rankine–Hugoniot behind-shock state
$(\rho_\ell, q_\ell, p_\ell) = (\rho_r R(\gamma, M),\, S - (S - q_r) / R(\gamma, M),\,
p_r P(\gamma, M))$ satisfies:
1. the forward-facing $3$-shock Lax inequalities $q_r + a_r < S < q_\ell + a_\ell$,
2. strict increase of the physical entropy adiabat
   $p_r / \rho_r^\gamma < p_\ell / \rho_\ell^\gamma$,
3. strict decrease of the mathematical specific entropy
   `CompressibleEuler.idealGasSpecificEntropy γ ρℓ pℓ <
   CompressibleEuler.idealGasSpecificEntropy γ ρr pr`. -/
theorem polytropicNormalShock_forwardFacing_and_entropy {γ S ρr qr pr : ℝ}
    (hγ : 1 < γ) (hρr : 0 < ρr) (hpr : 0 < pr)
    (hsup : qr + polytropicSoundSpeed γ ρr pr < S) :
    let M := (S - qr) / polytropicSoundSpeed γ ρr pr
    let ρℓ := ρr * CompressibleEuler.normalShockDensityRatio γ M
    let pℓ := pr * CompressibleEuler.normalShockPressureRatio γ M
    let qℓ := S - (S - qr) / CompressibleEuler.normalShockDensityRatio γ M
    IsForwardFacingThreeShock γ S ρℓ qℓ pℓ ρr qr pr ∧
      pr / ρr ^ γ < pℓ / ρℓ ^ γ ∧
      CompressibleEuler.idealGasSpecificEntropy γ ρℓ pℓ <
        CompressibleEuler.idealGasSpecificEntropy γ ρr pr := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let ar := polytropicSoundSpeed γ ρr pr
  have har : 0 < ar := polytropicSoundSpeed_pos hγ0 hρr hpr
  let M := (S - qr) / ar
  have hM : 1 < M := (one_lt_div har).mpr (by linarith)
  let R := CompressibleEuler.normalShockDensityRatio γ M
  let P := CompressibleEuler.normalShockPressureRatio γ M
  have hR1 : 1 < R := CompressibleEuler.normalShockDensityRatio_gt_one hγ hM
  have hP1 : 1 < P := CompressibleEuler.normalShockPressureRatio_gt_one hγ hM
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hP0 : 0 < P := zero_lt_one.trans hP1
  let ρℓ := ρr * R
  let pℓ := pr * P
  let qℓ := S - (S - qr) / R
  have hρℓ : 0 < ρℓ := mul_pos hρr hR0
  have hpℓ : 0 < pℓ := mul_pos hpr hP0
  have hsubsonic : S < qℓ + polytropicSoundSpeed γ ρℓ pℓ := by
    have hrel_eq : S - qℓ = M * ar / R := by
      have hSqr : S - qr = M * ar := (div_mul_cancel₀ (S - qr) har.ne').symm
      dsimp only [qℓ]
      rw [hSqr]
      ring
    have hrel_pos : 0 < S - qℓ := by rw [hrel_eq]; positivity
    have haℓ_pos : 0 < polytropicSoundSpeed γ ρℓ pℓ := polytropicSoundSpeed_pos hγ0 hρℓ hpℓ
    have hsq_lt : (S - qℓ) ^ 2 < polytropicSoundSpeed γ ρℓ pℓ ^ 2 := by
      rw [hrel_eq, sq_polytropicSoundSpeed hγ0 hρℓ hpℓ]
      have har_sq : ar ^ 2 = γ * pr / ρr := sq_polytropicSoundSpeed hγ0 hρr hpr
      have hratio : γ * pℓ / ρℓ = ar ^ 2 * (P / R) := by
        dsimp only [ρℓ, pℓ]
        rw [har_sq]
        field_simp [hρr.ne', hR0.ne']
      rw [hratio]
      have hM2 : 1 < M ^ 2 := by nlinarith
      have hden1 : 0 < (γ - 1) * M ^ 2 + 2 := by nlinarith
      have hγp1 : 0 < γ + 1 := by linarith
      have hPR_diff : 0 < ar ^ 2 * (P / R) - (M * ar / R) ^ 2 := by
        have hfactor : ar ^ 2 * (P / R) - (M * ar / R) ^ 2 =
            ar ^ 2 * ((γ - 1) * M ^ 2 + 2) * (γ + 1) * (M ^ 2 - 1) /
              ((γ + 1) ^ 2 * M ^ 2) := by
          dsimp only [R, P]
          rw [CompressibleEuler.normalShockDensityRatio_def,
            CompressibleEuler.normalShockPressureRatio_def]
          field_simp [hγp1.ne', hden1.ne', (zero_lt_one.trans hM).ne']
          ring
        rw [hfactor]
        have hM2_sub : 0 < M ^ 2 - 1 := sub_pos.mpr hM2
        positivity
      linarith
    have habs_lt : |S - qℓ| < |polytropicSoundSpeed γ ρℓ pℓ| := sq_lt_sq.mp hsq_lt
    rw [abs_of_pos hrel_pos, abs_of_pos haℓ_pos] at habs_lt
    linarith
  have hadiabat : pr / ρr ^ γ < pℓ / ρℓ ^ γ := by
    have hjump := CompressibleEuler.normalShockEntropyLogJump_pos hγ hM
    rw [CompressibleEuler.normalShockEntropyLogJump_def] at hjump
    have hRg : 0 < R ^ γ := Real.rpow_pos_of_pos hR0 γ
    have hlog_pos : 0 < Real.log (P / R ^ γ) := by
      rwa [Real.log_div hP0.ne' hRg.ne', Real.log_rpow hR0]
    have hgt1 : 1 < P / R ^ γ := by
      by_contra hle
      push Not at hle
      have hnonpos : Real.log (P / R ^ γ) ≤ 0 := Real.log_nonpos (div_pos hP0 hRg).le hle
      linarith
    have hρrg : 0 < ρr ^ γ := Real.rpow_pos_of_pos hρr γ
    have hbase : 0 < pr / ρr ^ γ := div_pos hpr hρrg
    have heq_pℓ : pℓ / ρℓ ^ γ = (pr / ρr ^ γ) * (P / R ^ γ) := by
      dsimp only [ρℓ, pℓ]
      rw [Real.mul_rpow hρr.le hR0.le]
      field_simp [hρrg.ne', hRg.ne']
    rw [heq_pℓ]
    exact lt_mul_of_one_lt_right hbase hgt1
  exact ⟨⟨hsup, hsubsonic⟩, hadiabat,
    CompressibleEuler.idealGasSpecificEntropy_normalShock_lt hγ hρr hpr hM⟩

end PolytropicEuler1D

end Papers.arxiv_2203_06857
