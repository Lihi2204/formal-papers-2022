module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Lucas A. Santos, "An
   extended version of the Cayley-Hamilton-Ziebur Theorem", arXiv:2210.01976,
   https://arxiv.org/abs/2210.01976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic
public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# Extended Cayley–Hamilton–Ziebur Theory for Non-Autonomous Semilinear Matrix ODEs

This module formalizes the foundational ODE setup, Section 1 (classical Cayley–Hamilton–Ziebur
theory and low-dimensional trace-determinant specializations), and the general Section 2 theory
(Horner truncations of the characteristic polynomial, higher-order semilinear differentiation, the
extended Cayley–Hamilton–Ziebur theorem, sharpness of regularity at $n = 3$, singularly
non-autonomous matrix perturbations, and Vieta eigenvalue coefficient formulas) of Flank D. M.
Bezerra and Lucas A. Santos, *"An extended version of the Cayley-Hamilton-Ziebur Theorem"*
(`arXiv:2210.01976v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01976.colVecEquiv`, `Papers.arxiv_2210_01976.IsLinearOdeSolOn`,
  `Papers.arxiv_2210_01976.IsSemilinearCauchySol`,
  `Papers.arxiv_2210_01976.hasDerivWithinAt_Ici_of_isSemilinearCauchySol`,
  `Papers.arxiv_2210_01976.eqOn_Ici_of_isSemilinearCauchySol`,
  `Papers.arxiv_2210_01976.linearCauchySol`:
  column-matrix equivalence, linear and semilinear Cauchy predicates, right-differentiability up to
  the initial endpoint, Grönwall uniqueness on $[\tau, \infty)$, and global matrix-exponential
  solutions of linear systems.
* `Papers.arxiv_2210_01976.cayley_hamilton_ziebur_vector`,
  `Papers.arxiv_2210_01976.cayley_hamilton_ziebur_component`,
  `Papers.arxiv_2210_01976.cayley_hamilton_ziebur_modal_atoms`,
  `Papers.arxiv_2210_01976.cayley_hamilton_ziebur_modal_atoms_general`,
  `Papers.arxiv_2210_01976.det_fin_two_eq_half_trace_sq`,
  `Papers.arxiv_2210_01976.cayley_hamilton_ziebur_fin_two`,
  `Papers.arxiv_2210_01976.det_fin_three_eq_sixth_trace_cube`,
  `Papers.arxiv_2210_01976.cayley_hamilton_ziebur_fin_three`:
  vector, componentwise, separable and general polynomial-exponential modal-atom, and explicit
  $2 \times 2$ and $3 \times 3$ forms of the classical Cayley–Hamilton–Ziebur theorem.
* `Papers.arxiv_2210_01976.hornerCharpoly`,
  `Papers.arxiv_2210_01976.hornerCharpoly_succ`,
  `Papers.arxiv_2210_01976.aeval_self_hornerCharpoly_eq_faddeevMatrix`:
  truncated Horner polynomials $p_{j, A}(\lambda)$ of `A.charpoly` and their identification at `A`
  with Faddeev–Le Verrier matrices `A.faddeevMatrix j`.
* `Papers.arxiv_2210_01976.contDiffOn_of_semilinear_ode`,
  `Papers.arxiv_2210_01976.iteratedDeriv_semilinear_ode`,
  `Papers.arxiv_2210_01976.extended_cayley_hamilton_ziebur_sum`,
  `Papers.arxiv_2210_01976.extended_cayley_hamilton_ziebur`,
  `Papers.arxiv_2210_01976.extended_cayley_hamilton_ziebur_of_le_two`,
  `Papers.arxiv_2210_01976.exists_contDiff_one_not_differentiableAt_fin_three`:
  smoothness bootstrap, $k$-th derivative expansion, unsplit and split forms of the extended
  Cayley–Hamilton–Ziebur identity under sharp $C^{n-1}$ regularity (with $1 \le n$ guarding
  $p_{n-1, A}$ in Definition 2.1 and Eq. (2.1)), $C^1$ specialization for $n \le 2$, and a
  $3 \times 3$ $C^1$ counterexample showing non-differentiability of $X''(0)$ and
  $\partial_t F(t, X(t))|_{t=0}$.
* `Papers.arxiv_2210_01976.singular_nonautonomous_perturbation_iff`,
  `Papers.arxiv_2210_01976.extended_cayley_hamilton_ziebur_singular_nonautonomous`,
  `Papers.arxiv_2210_01976.coeff_charpoly_eq_sign_esymm_roots`:
  semilinear reformulation of singularly non-autonomous perturbations $A(t) = A + B(t)$ and Vieta's
  symmetric-function expression for characteristic polynomial coefficients.

## Source correspondence

* `main.tex`, Section 1 (lines 51–118):
  - Eq. (1.1) (lines 54–60): `colVecEquiv`, `IsSemilinearCauchySol`,
    `hasDerivWithinAt_Ici_of_isSemilinearCauchySol`, `eqOn_Ici_of_isSemilinearCauchySol`,
    `linearCauchySol`
  - Theorem 1.1, Eq. (1.2) (lines 65–90): `cayley_hamilton_ziebur_vector`,
    `cayley_hamilton_ziebur_component`, `cayley_hamilton_ziebur_modal_atoms`,
    `cayley_hamilton_ziebur_modal_atoms_general`
  - Lines 92–99: `det_fin_two_eq_half_trace_sq`,
    `det_fin_two_eq_half_trace_sq_real`, `cayley_hamilton_ziebur_fin_two`
  - Lines 101–108: `det_fin_three_eq_sixth_trace_cube`,
    `det_fin_three_eq_sixth_trace_cube_real`, `cayley_hamilton_ziebur_fin_three`
* `main.tex`, Section 2 (lines 123–225 and 352–373):
  - Definition 2.1 (lines 125–135): `hornerCharpoly` and its algebraic/matrix-evaluation API
  - Theorem 2.2, Eq. (2.4) (lines 141–225):
    `contDiffOn_of_semilinear_ode`, `iteratedDeriv_semilinear_ode`,
    `extended_cayley_hamilton_ziebur_sum`, `extended_cayley_hamilton_ziebur`,
    `extended_cayley_hamilton_ziebur_of_le_two`
  - Remark 2.7 (lines 352–369): `singular_nonautonomous_perturbation_iff`,
    `extended_cayley_hamilton_ziebur_singular_nonautonomous`
  - Remark 2.8 (lines 371–373): `coeff_charpoly_eq_sign_esymm_roots`

## Formalization Notes

* In Theorem 2.2 (line 141), $n \ge 1$ is required so that $p_{n-1, A}$ lies
  within Definition 2.1 ($0 \le j \le n$) and Eq. (2.1) splits off $p_{n-1, A}(A) F(t, X(t))$, and
  $F$ is stated only to be $C^1$, whereas Eq. (2.1) and the proof (lines 184–224)
  differentiate $t \mapsto F(t, X(t))$ up to order $n - 1$ and $X$ up to order $n$. For $n \le 2$,
  $C^1$ regularity suffices (`extended_cayley_hamilton_ziebur_of_le_two`); for general $n \ge 1$,
  the sharp sufficient hypothesis is `ContDiff ℝ (n - 1 : ℕ) F` (`extended_cayley_hamilton_ziebur`),
  and for $n = 3$ a $C^1$ map $F$ need not admit a differentiable first derivative of
  $t \mapsto F(t, X(t))$ or second derivative of $X$
  (`exists_contDiff_one_not_differentiableAt_fin_three`).
* In Remark 2.7 (line 368), $G(t, X(t)) = F(t, X(t)) - B(t)$ omits the state factor $X(t)$ after
  $B(t)$; the dimensionally consistent perturbation term is $F(t, X(t)) - B(t) X(t)$
  (`singular_nonautonomous_perturbation_iff`,
  `extended_cayley_hamilton_ziebur_singular_nonautonomous`).
-/

public section

open PaperLib Polynomial
open scoped ContDiff Matrix Topology NNReal

namespace Papers.arxiv_2210_01976

/-! ### Private Linear-Algebraic and Analytic Helpers -/

private noncomputable def mulVecCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin A).restrictScalars ℝ)

@[simp]
private lemma mulVecCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    mulVecCLM A v = A *ᵥ v :=
  rfl

private lemma hasDerivAt_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {X : ℝ → Fin n → ℂ}
    {X' : Fin n → ℂ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ A *ᵥ X s) (A *ᵥ X') t :=
  (mulVecCLM A).hasFDerivAt.comp_hasDerivAt t hX

private lemma hasDerivAt_matrix_mulVec {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' : Matrix (Fin n) (Fin n) ℂ} {X : ℝ → Fin n → ℂ} {X' : Fin n → ℂ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ M s *ᵥ X s) (M' *ᵥ X t + M t *ᵥ X') t := by
  rw [hasDerivAt_pi] at hX ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hM i j).mul (hX j)

private lemma iteratedDeriv_comp_clm_of_contDiffAt {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ → F}
    {m : ℕ∞ω} {x : ℝ} (hf : ContDiffAt ℝ m f x) {k : ℕ} (hk : (k : ℕ∞ω) ≤ m) :
    iteratedDeriv k (fun s ↦ L (f s)) x = L (iteratedDeriv k f x) := by
  change iteratedDeriv k (L ∘ f) x = L (iteratedDeriv k f x)
  simp only [iteratedDeriv, L.iteratedFDeriv_comp_left hf hk,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

private lemma differentiableAt_iteratedDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set ℝ} {g : ℝ → E} {m r : ℕ} {t : ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ (m : ℕ) g U) (hr : r < m) (ht : t ∈ U) :
    DifferentiableAt ℝ (iteratedDeriv r g) t := by
  have hdw : DifferentiableWithinAt ℝ (iteratedDerivWithin r g U) U t :=
    hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hr) hU.uniqueDiffOn t ht
  have hda : DifferentiableAt ℝ (iteratedDerivWithin r g U) t :=
    hdw.differentiableAt (hU.mem_nhds ht)
  exact hda.congr_of_eventuallyEq
    ((iteratedDerivWithin_of_isOpen hU).eventuallyEq_of_mem (hU.mem_nhds ht)).symm

private lemma coeff_charpoly_self {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.charpoly.coeff n = 1 := by
  have hlc : A.charpoly.coeff A.charpoly.natDegree = 1 := A.charpoly_monic
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlc

private lemma coeff_charpoly_sub_eq_coeff_charpolyRev {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n) :
    A.charpoly.coeff (n - k) = A.charpolyRev.coeff k := by
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
  rw [A.charpolyRev_eq_reflect, coeff_reflect, revAt_le hk', Fintype.card_fin]

private lemma coeff_charpolyRev_one_eq_neg_trace {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.charpolyRev.coeff 1 = -A.trace := by
  have h := A.mul_coeff_charpolyRev_eq_neg_sum 1
  simp only [Nat.cast_one, one_mul, Finset.sum_range_one, Nat.sub_self,
    Matrix.coeff_charpolyRev_zero, zero_add, pow_one] at h
  exact h

private lemma coeff_charpolyRev_two_eq_half_trace_sq {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin n) (Fin n) K) :
    A.charpolyRev.coeff 2 = (1 / 2 : K) * (A.trace ^ 2 - (A ^ 2).trace) := by
  have h := A.mul_coeff_charpolyRev_eq_neg_sum 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  change (2 : K) * A.charpolyRev.coeff 2 =
      -(A.charpolyRev.coeff 1 * (A ^ 1).trace + A.charpolyRev.coeff 0 * (A ^ 2).trace) at h
  rw [coeff_charpolyRev_one_eq_neg_trace, Matrix.coeff_charpolyRev_zero, pow_one, one_mul] at h
  linear_combination (1 / 2 : K) * h

private lemma coeff_charpolyRev_three_eq_neg_sixth_trace_cube {n : ℕ} {K : Type*} [Field K]
    [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    A.charpolyRev.coeff 3 =
      -(1 / 6 : K) * (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) := by
  have h := A.mul_coeff_charpolyRev_eq_neg_sum 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  change (3 : K) * A.charpolyRev.coeff 3 =
      -(A.charpolyRev.coeff 2 * (A ^ 1).trace + A.charpolyRev.coeff 1 * (A ^ 2).trace +
        A.charpolyRev.coeff 0 * (A ^ 3).trace) at h
  rw [coeff_charpolyRev_two_eq_half_trace_sq, coeff_charpolyRev_one_eq_neg_trace,
    Matrix.coeff_charpolyRev_zero, pow_one, one_mul] at h
  linear_combination (1 / 3 : K) * h

/-! ### 1. State-Vector Carrier, Column-Matrix Isomorphism, and Cauchy Problem -/

/-- The $\mathbb{C}$-linear isomorphism identifying state vectors `Fin n → ℂ` with $n \times 1$
complex column matrices `Matrix (Fin n) (Fin 1) ℂ`. -/
def colVecEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] Matrix (Fin n) (Fin 1) ℂ where
  toFun v := Matrix.of fun i _ ↦ v i
  invFun M i := M i 0
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  left_inv _ := by ext i; simp
  right_inv _ := by ext i j; fin_cases j; simp

/-- Entrywise evaluation of `colVecEquiv`. -/
@[simp, grind =]
theorem colVecEquiv_apply (n : ℕ) (v : Fin n → ℂ) (i : Fin n) (j : Fin 1) :
    colVecEquiv n v i j = v i := by rfl

/-- Entrywise evaluation of `(colVecEquiv n).symm`. -/
@[simp, grind =]
theorem colVecEquiv_symm_apply (n : ℕ) (M : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) :
    (colVecEquiv n).symm M i = M i 0 := by rfl

/-- Compatibility of `colVecEquiv` with matrix-column multiplication and `Matrix.mulVec`. -/
@[simp, grind =]
theorem mul_colVecEquiv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (i : Fin n) :
    (A * colVecEquiv n v) i 0 = (A *ᵥ v) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Predicate asserting that $X : \mathbb{R} \to \mathrm{Fin}\, n \to \mathbb{C}$ solves the
autonomous homogeneous linear matrix differential system $X'(t) = A X(t)$ on $U \subseteq
\mathbb{R}$. -/
def IsLinearOdeSolOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (X : ℝ → Fin n → ℂ)
    (U : Set ℝ) : Prop :=
  ∀ t ∈ U, HasDerivAt X (A *ᵥ X t) t

/-- Definitional expansion of `IsLinearOdeSolOn`. -/
theorem isLinearOdeSolOn_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (X : ℝ → Fin n → ℂ)
    (U : Set ℝ) :
    IsLinearOdeSolOn A X U = ∀ t ∈ U, HasDerivAt X (A *ᵥ X t) t := by rfl

/-- Characterization of `IsLinearOdeSolOn` in terms of pointwise `HasDerivAt`. -/
@[simp, grind =]
theorem isLinearOdeSolOn_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {X : ℝ → Fin n → ℂ}
    {U : Set ℝ} :
    IsLinearOdeSolOn A X U ↔ ∀ t ∈ U, HasDerivAt X (A *ᵥ X t) t := by rfl

/-- Predicate asserting that $X : \mathbb{R} \to \mathrm{Fin}\, n \to \mathbb{C}$ solves the
non-autonomous semilinear Cauchy problem $X'(t) = A X(t) + F(t, X(t))$ for $t > \tau$ with
continuity on $[\tau, \infty)$ and initial value $X(\tau) = X_0$. -/
def IsSemilinearCauchySol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)) (τ : ℝ) (X₀ : Fin n → ℂ)
    (X : ℝ → Fin n → ℂ) : Prop :=
  ContinuousOn X (Set.Ici τ) ∧
    (∀ t > τ, HasDerivAt X (A *ᵥ X t + F (t, X t)) t) ∧
    X τ = X₀

/-- Definitional expansion of `IsSemilinearCauchySol`. -/
theorem isSemilinearCauchySol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)) (τ : ℝ) (X₀ : Fin n → ℂ)
    (X : ℝ → Fin n → ℂ) :
    IsSemilinearCauchySol A F τ X₀ X =
      (ContinuousOn X (Set.Ici τ) ∧
        (∀ t > τ, HasDerivAt X (A *ᵥ X t + F (t, X t)) t) ∧
        X τ = X₀) := by rfl

/-- Characterization of `IsSemilinearCauchySol` into continuity on $[\tau, \infty)$, strict interior
ODE satisfaction on $(\tau, \infty)$, and initial condition at $\tau$. -/
@[grind =]
theorem isSemilinearCauchySol_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ} :
    IsSemilinearCauchySol A F τ X₀ X ↔
      ContinuousOn X (Set.Ici τ) ∧
        (∀ t > τ, HasDerivAt X (A *ᵥ X t + F (t, X t)) t) ∧
        X τ = X₀ := by rfl

/-- Any global solution on $\mathbb{R}$ satisfying $X'(t) = A X(t) + F(t, X(t))$ everywhere and
$X(\tau) = X_0$ restricts to a solution of the semilinear Cauchy problem on $[\tau, \infty)$. -/
theorem IsSemilinearCauchySol.of_forall_hasDerivAt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + F (t, X t)) t) (hinit : X τ = X₀) :
    IsSemilinearCauchySol A F τ X₀ X :=
  ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
    fun t _ ↦ hderiv t, hinit⟩

/-- When $F$ is continuous, every solution of `IsSemilinearCauchySol` admits a right-hand derivative
on all of $[\tau, \infty)$, including at the initial endpoint $t = \tau$. -/
theorem hasDerivWithinAt_Ici_of_isSemilinearCauchySol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hF : Continuous F) (hX : IsSemilinearCauchySol A F τ X₀ X) :
    ∀ t ∈ Set.Ici τ, HasDerivWithinAt X (A *ᵥ X t + F (t, X t)) (Set.Ici τ) t := by
  intro t ht
  rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hlt | hteq
  · exact (hX.2.1 t hlt).hasDerivWithinAt
  · subst hteq
    have hdiff : DifferentiableOn ℝ X (Set.Ioi τ) :=
      fun s hs ↦ (hX.2.1 s hs).differentiableAt.differentiableWithinAt
    have hlim : ContinuousWithinAt X (Set.Ioi τ) τ :=
      (hX.1 τ (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
    have hrhs_lim : Filter.Tendsto (fun s ↦ A *ᵥ X s + F (s, X s)) (𝓝[>] τ)
        (𝓝 (A *ᵥ X τ + F (τ, X τ))) := by
      have h1 : ContinuousWithinAt (fun s ↦ A *ᵥ X s) (Set.Ioi τ) τ :=
        (mulVecCLM A).continuous.continuousAt.comp_continuousWithinAt hlim
      have h2 : ContinuousWithinAt (fun s ↦ F (s, X s)) (Set.Ioi τ) τ :=
        hF.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.prodMk hlim)
      exact h1.add h2
    have hderiv_lim : Filter.Tendsto (fun s ↦ deriv X s) (𝓝[>] τ)
        (𝓝 (A *ᵥ X τ + F (τ, X τ))) :=
      hrhs_lim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun s hs ↦ ((hX.2.1 s hs).deriv).symm)
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hlim self_mem_nhdsWithin hderiv_lim

private lemma hasDerivWithinAt_Ici_self_of_isSemilinearCauchySol {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)}
    {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hF : Continuous F) (hX : IsSemilinearCauchySol A F τ X₀ X) :
    ∀ t ∈ Set.Ici τ, HasDerivWithinAt X (A *ᵥ X t + F (t, X t)) (Set.Ici t) t := by
  intro t ht
  rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hlt | hteq
  · exact (hX.2.1 t hlt).hasDerivWithinAt
  · subst hteq
    exact hasDerivWithinAt_Ici_of_isSemilinearCauchySol hF hX τ ht

/-- **Grönwall uniqueness for the semilinear Cauchy problem**: if $F$ is of class $C^1$, any two
solutions of `IsSemilinearCauchySol A F τ X₀` coincide on $[\tau, \infty)$. -/
theorem eqOn_Ici_of_isSemilinearCauchySol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X Y : ℝ → Fin n → ℂ}
    (hF : ContDiff ℝ 1 F) (hX : IsSemilinearCauchySol A F τ X₀ X)
    (hY : IsSemilinearCauchySol A F τ X₀ Y) :
    Set.EqOn X Y (Set.Ici τ) := by
  intro T hT
  let G : ℝ × (Fin n → ℂ) → (Fin n → ℂ) := fun p ↦ A *ᵥ p.2 + F p
  have hG_cd : ContDiff ℝ 1 G :=
    ((mulVecCLM A).contDiff.comp contDiff_snd).add hF
  let S : Set (Fin n → ℂ) := (X '' Set.Icc τ T) ∪ (Y '' Set.Icc τ T)
  have hX_Icc : ContinuousOn X (Set.Icc τ T) := hX.1.mono Set.Icc_subset_Ici_self
  have hY_Icc : ContinuousOn Y (Set.Icc τ T) := hY.1.mono Set.Icc_subset_Ici_self
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hX_Icc).union
      (isCompact_Icc.image_of_continuousOn hY_Icc)
  have hK_comp : IsCompact (Set.Icc τ T ×ˢ S) := isCompact_Icc.prod hS_comp
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
    hG_cd.locallyLipschitz.locallyLipschitzOn
  have hv_lip : ∀ t ∈ Set.Ico τ T, LipschitzOnWith L (fun x ↦ G (t, x)) S := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdist : dist ((t, x) : ℝ × (Fin n → ℂ)) (t, y) = dist x y := by
      simp [Prod.dist_eq]
    rw [← hdist]
    exact lipschitzOnWith_iff_dist_le_mul.mp hL (t, x) ⟨Set.Ico_subset_Icc_self ht, hx⟩
      (t, y) ⟨Set.Ico_subset_Icc_self ht, hy⟩
  have hX_deriv : ∀ t ∈ Set.Ico τ T, HasDerivWithinAt X (G (t, X t)) (Set.Ici t) t :=
    fun t ht ↦ hasDerivWithinAt_Ici_self_of_isSemilinearCauchySol hF.continuous hX t ht.1
  have hY_deriv : ∀ t ∈ Set.Ico τ T, HasDerivWithinAt Y (G (t, Y t)) (Set.Ici t) t :=
    fun t ht ↦ hasDerivWithinAt_Ici_self_of_isSemilinearCauchySol hF.continuous hY t ht.1
  have hX_mem : ∀ t ∈ Set.Ico τ T, X t ∈ S :=
    fun t ht ↦ Or.inl ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩
  have hY_mem : ∀ t ∈ Set.Ico τ T, Y t ∈ S :=
    fun t ht ↦ Or.inr ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩
  have hinit : dist (X τ) (Y τ) ≤ 0 := by rw [hX.2.2, hY.2.2, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem hv_lip hX_Icc hX_deriv hX_mem hY_Icc hY_deriv
    hY_mem hinit T ⟨Set.mem_Ici.mp hT, le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

/-- The explicit global matrix-exponential solution $t \mapsto \exp((t - \tau) A) X_0$ of the
autonomous linear Cauchy problem $X'(t) = A X(t)$, $X(\tau) = X_0$. -/
noncomputable def linearCauchySol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (X₀ : Fin n → ℂ) (t : ℝ) : Fin n → ℂ :=
  NormedSpace.exp ((t - τ) • A) *ᵥ X₀

/-- Function-level defining formula for `linearCauchySol`. -/
theorem linearCauchySol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (X₀ : Fin n → ℂ) :
    linearCauchySol A τ X₀ = fun t ↦ NormedSpace.exp ((t - τ) • A) *ᵥ X₀ := by rfl

/-- Pointwise evaluation of `linearCauchySol`. -/
@[simp, grind =]
theorem linearCauchySol_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (X₀ : Fin n → ℂ)
    (t : ℝ) :
    linearCauchySol A τ X₀ t = NormedSpace.exp ((t - τ) • A) *ᵥ X₀ := by rfl

/-- Initial value of `linearCauchySol` at $t = \tau$. -/
@[grind =]
theorem linearCauchySol_init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (X₀ : Fin n → ℂ) :
    linearCauchySol A τ X₀ τ = X₀ := by simp [linearCauchySol_apply]

private lemma hasDerivAt_exp_sub_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ t : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - τ) • A) i j)
      ((A * NormedSpace.exp ((t - τ) • A)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let proj : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  open scoped Matrix.Norms.Operator in
  have hsub : HasDerivAt (fun s : ℝ ↦ s - τ) 1 t := (hasDerivAt_id' t).sub_const τ
  open scoped Matrix.Norms.Operator in
  have hcomp := proj.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const' A (t - τ)).scomp t hsub)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (one_smul ℝ ((A * NormedSpace.exp ((t - τ) • A)) i j))

private lemma hasDerivAt_exp_rev_sub_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ t : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A) i j)
      ((-(NormedSpace.exp ((τ - t) • A) * A)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let proj : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  open scoped Matrix.Norms.Operator in
  have hsub : HasDerivAt (fun s : ℝ ↦ τ - s) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_const t τ).fun_sub (hasDerivAt_id' t)
  open scoped Matrix.Norms.Operator in
  have hcomp := proj.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const A (τ - t)).scomp t hsub)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (neg_one_smul ℝ ((NormedSpace.exp ((τ - t) • A) * A) i j))

private lemma analyticAt_linearCauchySol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (X₀ : Fin n → ℂ) (t : ℝ) :
    AnalyticAt ℝ (linearCauchySol A τ X₀) t := by
  open scoped Matrix.Norms.Operator in
  let evalX₀ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ X₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N X₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M X₀ }
  open scoped Matrix.Norms.Operator in
  have hlin : AnalyticAt ℝ (fun s : ℝ ↦ (s - τ) • A) t := by
    have h1 : AnalyticAt ℝ (fun s : ℝ ↦ s • A - τ • A) t :=
      (((ContinuousLinearMap.id ℝ ℝ).smulRight A).analyticAt t).sub analyticAt_const
    exact h1.congr (Filter.Eventually.of_forall fun s ↦ (sub_smul s τ A).symm)
  open scoped Matrix.Norms.Operator in
  exact (evalX₀.analyticAt (NormedSpace.exp ((t - τ) • A))).fun_comp_of_eq
    ((NormedSpace.exp_analytic (𝕂 := ℝ) ((t - τ) • A)).fun_comp_of_eq hlin rfl) rfl

/-- `linearCauchySol A τ X₀` satisfies $X'(t) = A X(t)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearCauchySol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (X₀ : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (linearCauchySol A τ X₀) (A *ᵥ linearCauchySol A τ X₀ t) t := by
  have h := hasDerivAt_matrix_mulVec
    (fun i j ↦ hasDerivAt_exp_sub_smul_entry A τ t i j) (hasDerivAt_const t X₀)
  simpa only [linearCauchySol_def, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] using h

/-- `linearCauchySol A τ X₀` solves the homogeneous semilinear Cauchy problem ($F = 0$) on
$[\tau, \infty)$. -/
theorem isSemilinearCauchySol_linearCauchySol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (X₀ : Fin n → ℂ) :
    IsSemilinearCauchySol A 0 τ X₀ (linearCauchySol A τ X₀) := by
  refine IsSemilinearCauchySol.of_forall_hasDerivAt (fun t ↦ ?_) (linearCauchySol_init A τ X₀)
  simpa using hasDerivAt_linearCauchySol A τ X₀ t

/-- Global uniqueness on $\mathbb{R}$ for the linear initial value problem $X'(t) = A X(t)$,
$X(\tau) = X_0$: every global solution equals `linearCauchySol A τ X₀`. -/
theorem eq_linearCauchySol_of_forall_hasDerivAt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ}
    {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hX : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t) t) (hinit : X τ = X₀) (t : ℝ) :
    X t = linearCauchySol A τ X₀ t := by
  let g : ℝ → Fin n → ℂ := fun s ↦ NormedSpace.exp ((τ - s) • A) *ᵥ X s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hprod := hasDerivAt_matrix_mulVec
      (fun i j ↦ hasDerivAt_exp_rev_sub_smul_entry A τ s i j) (hX s)
    convert hprod using 1
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_const : g t = g τ :=
    is_const_of_deriv_eq_zero hg_diff (fun s ↦ (hg_deriv s).deriv) t τ
  have hg_tau : g τ = X₀ := by simp [g, hinit]
  have hexp_mul : NormedSpace.exp ((t - τ) • A) * NormedSpace.exp ((τ - t) • A) = 1 := by
    have hcomm : Commute ((t - τ) • A) ((τ - t) • A) :=
      (Commute.refl A).smul_left (t - τ) |>.smul_right (τ - t)
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, sub_add_sub_cancel, sub_self,
      zero_smul, NormedSpace.exp_zero]
  calc
    X t = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ X t := (Matrix.one_mulVec (X t)).symm
    _ = (NormedSpace.exp ((t - τ) • A) * NormedSpace.exp ((τ - t) • A)) *ᵥ X t := by
      rw [hexp_mul]
    _ = NormedSpace.exp ((t - τ) • A) *ᵥ g t := (Matrix.mulVec_mulVec _ _ _).symm
    _ = linearCauchySol A τ X₀ t := by rw [hg_const, hg_tau, linearCauchySol_apply]

/-! ### 2. Classical Cayley–Hamilton–Ziebur Theorem -/

/-- For any square matrix $A$ over a commutative ring $R$, $\det(A - \lambda I) = 0$ if and only if
$\lambda$ is a root of `A.charpoly`. -/
theorem det_sub_smul_one_eq_zero_iff_isRoot_charpoly {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : R) :
    (A - lam • (1 : Matrix (Fin n) (Fin n) R)).det = 0 ↔ A.charpoly.IsRoot lam := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hsc : Matrix.scalar (Fin n) lam = lam • (1 : Matrix (Fin n) (Fin n) R) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsc]
  have hneg : A - lam • (1 : Matrix (Fin n) (Fin n) R) = -(lam • 1 - A) := by abel
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  constructor
  · intro h
    have hmul := congr_arg (((-1 : R) ^ n) * ·) h
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_zero] at hmul
    exact hmul
  · intro h
    rw [h, mul_zero]

/-- Any solution of $X'(t) = A X(t)$ on an open set $U \subseteq \mathbb{R}$ is real-analytic
(`ContDiffOn ℝ ⊤`, i.e. $C^\omega$) on $U$. -/
theorem contDiffOn_top_of_isLinearOdeSolOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U) :
    ContDiffOn ℝ ⊤ X U := by
  change ContDiffOn ℝ ω X U
  rw [contDiffOn_omega_iff_analyticOn hU.uniqueDiffOn, hU.analyticOn_iff_analyticOnNhd]
  intro t₀ ht₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let I : Set ℝ := Set.Ioo (t₀ - ε) (t₀ + ε)
  have hI_sub : I ⊆ U := by
    change Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ U
    rwa [← Real.ball_eq_Ioo t₀ ε]
  have ht₀I : t₀ ∈ I := by
    change t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε)
    rw [← Real.ball_eq_Ioo t₀ ε]
    exact Metric.mem_ball_self hε
  let g : ℝ → Fin n → ℂ := fun s ↦ NormedSpace.exp ((t₀ - s) • A) *ᵥ X s
  have hg_deriv : ∀ s ∈ I, HasDerivWithinAt g 0 I s := by
    intro s hs
    have hprod := hasDerivAt_matrix_mulVec
      (fun i j ↦ hasDerivAt_exp_rev_sub_smul_entry A t₀ s i j) (hX s (hI_sub hs))
    have hd : HasDerivAt g 0 s := by
      convert hprod using 1
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
    exact hd.hasDerivWithinAt
  have hg_diff : DifferentiableOn ℝ g I := fun s hs ↦ (hg_deriv s hs).differentiableWithinAt
  have hg_fderiv : ∀ s ∈ I, fderivWithin ℝ g I s = 0 := by
    intro s hs
    have hf := (hg_deriv s hs).hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)
    simpa using hf
  have hX_eq : ∀ s ∈ I, X s = linearCauchySol A t₀ (X t₀) s := by
    intro s hs
    have hg_eq : g s = g t₀ :=
      (convex_Ioo _ _).is_const_of_fderivWithin_eq_zero hg_diff hg_fderiv hs ht₀I
    have hg_t₀ : g t₀ = X t₀ := by simp [g]
    have hexp_mul : NormedSpace.exp ((s - t₀) • A) * NormedSpace.exp ((t₀ - s) • A) = 1 := by
      have hcomm : Commute ((s - t₀) • A) ((t₀ - s) • A) :=
        (Commute.refl A).smul_left (s - t₀) |>.smul_right (t₀ - s)
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, sub_add_sub_cancel, sub_self,
        zero_smul, NormedSpace.exp_zero]
    calc
      X s = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ X s := (Matrix.one_mulVec (X s)).symm
      _ = (NormedSpace.exp ((s - t₀) • A) * NormedSpace.exp ((t₀ - s) • A)) *ᵥ X s := by
        rw [hexp_mul]
      _ = NormedSpace.exp ((s - t₀) • A) *ᵥ g s := (Matrix.mulVec_mulVec _ _ _).symm
      _ = linearCauchySol A t₀ (X t₀) s := by rw [hg_eq, hg_t₀, linearCauchySol_apply]
  exact (analyticAt_linearCauchySol A t₀ (X t₀) t₀).congr
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀I) fun s hs ↦ (hX_eq s hs).symm)

/-- Smooth ($C^\infty$) specialization of `contDiffOn_top_of_isLinearOdeSolOn`. -/
theorem contDiffOn_infty_of_isLinearOdeSolOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U) :
    ContDiffOn ℝ ∞ X U :=
  (contDiffOn_top_of_isLinearOdeSolOn hU hX).of_le le_top

/-- On an open set $U \subseteq \mathbb{R}$, the $k$-th iterated derivative of a solution to
$X'(t) = A X(t)$ is $A^k X(t)$. -/
theorem iteratedDeriv_of_isLinearOdeSolOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U)
    (k : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv k X t = (A ^ k) *ᵥ X t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k X =ᶠ[𝓝 t] fun s ↦ (A ^ k) *ᵥ X s :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun s hs ↦ ih hs
    have hd : HasDerivAt (fun s ↦ (A ^ k) *ᵥ X s) ((A ^ (k + 1)) *ᵥ X t) t := by
      simpa only [pow_succ, Matrix.mulVec_mulVec] using hasDerivAt_mulVec (A ^ k) (hX t ht)
    exact (hd.congr_of_eventuallyEq heq).deriv

/-- Coordinatewise iterated derivative formula for a solution of $X'(t) = A X(t)$ on an open set
$U$. -/
theorem iteratedDeriv_apply_of_isLinearOdeSolOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U)
    (k : ℕ) {t : ℝ} (ht : t ∈ U) (j : Fin n) :
    iteratedDeriv k (fun s ↦ X s j) t = ((A ^ k) *ᵥ X t) j := by
  have hcd : ContDiffAt ℝ ⊤ X t :=
    (contDiffOn_top_of_isLinearOdeSolOn hU hX).contDiffAt (hU.mem_nhds ht)
  have hproj := iteratedDeriv_comp_clm_of_contDiffAt (ContinuousLinearMap.proj (R := ℝ) j)
    hcd (k := k) le_top
  simpa only [ContinuousLinearMap.proj_apply, iteratedDeriv_of_isLinearOdeSolOn hU hX k ht]
    using hproj

/-- **Vector Cayley–Hamilton–Ziebur identity**: every solution of $X'(t) = A X(t)$ on an open set
$U \subseteq \mathbb{R}$ satisfies $\sum_{k=0}^{n} a_k X^{(k)}(t) = 0$ on $U$, where $a_k$ are the
coefficients of `A.charpoly`. -/
theorem cayley_hamilton_ziebur_vector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U)
    {t : ℝ} (ht : t ∈ U) :
    ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • iteratedDeriv k X t = 0 := by
  have hsum : ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • iteratedDeriv k X t =
      (∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • A ^ k) *ᵥ X t := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, iteratedDeriv_of_isLinearOdeSolOn hU hX _ ht,
      Matrix.sum_mulVec, Matrix.smul_mulVec]
  have haeval : ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • A ^ k =
      Polynomial.aeval A A.charpoly := by
    have hdeg : A.charpoly.natDegree < n + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact Nat.lt_succ_self n
    rw [Polynomial.aeval_eq_sum_range' hdeg]
  rw [hsum, haeval, Matrix.aeval_self_charpoly, Matrix.zero_mulVec]

/-- **Componentwise Cayley–Hamilton–Ziebur theorem**: each scalar component $t \mapsto X_j(t)$ of a
solution to $X'(t) = A X(t)$ on an open set $U$ is annihilated by the constant-coefficient
differential operator `ODE.polyDiffOp A.charpoly`. -/
theorem cayley_hamilton_ziebur_component {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U)
    (j : Fin n) {t : ℝ} (ht : t ∈ U) :
    ODE.polyDiffOp A.charpoly (fun s ↦ X s j) t = 0 ∧
      ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k * iteratedDeriv k (fun s ↦ X s j) t = 0 := by
  have hvec := congr_fun (cayley_hamilton_ziebur_vector hU hX ht) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvec
  have hcomp : ∑ k ∈ Finset.range (n + 1),
      A.charpoly.coeff k * iteratedDeriv k (fun s ↦ X s j) t = 0 := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hvec
    rw [iteratedDeriv_apply_of_isLinearOdeSolOn hU hX k ht j,
      iteratedDeriv_of_isLinearOdeSolOn hU hX k ht]
  refine ⟨?_, hcomp⟩
  rw [ODE.polyDiffOp_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact hcomp

/-- Canonical `Fintype` structure on the subtype of characteristic roots
$\{\lambda \in \mathbb{C} \mid \det(A - \lambda I) = 0\}$ via `Polynomial.rootSet`. -/
noncomputable scoped instance instFintypeDetSubSmulOneEqZero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Fintype {lam : ℂ // (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} :=
  Fintype.ofEquiv (A.charpoly.rootSet ℂ) (Equiv.subtypeEquivRight fun lam ↦ by
    rw [det_sub_smul_one_eq_zero_iff_isRoot_charpoly,
      Polynomial.mem_rootSet_of_ne A.charpoly_monic.ne_zero, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id, Polynomial.IsRoot.def])

/-- **Separable modal atom decomposition**: when `A.charpoly` is separable, every global solution of
$X'(t) = A X(t)$ on $\mathbb{R}$ is a vector linear combination of exponential modes
$\exp(\lambda t)$ indexed by the roots of $\det(A - \lambda I) = 0$. -/
theorem cayley_hamilton_ziebur_modal_atoms {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} (hX : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t) t)
    (hsep : A.charpoly.Separable) :
    ∃ c : {lam : ℂ // (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} → Fin n → ℂ,
      ∀ t : ℝ, X t = ∑ r, Complex.exp (r.1 * (t : ℂ)) • c r := by
  have hdeg_map : (A.charpoly.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin n) := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, Matrix.charpoly_natDegree_eq_dim]
  have hsplit_map : (A.charpoly.map (algebraMap ℂ ℂ)).Splits := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact IsAlgClosed.splits A.charpoly
  obtain ⟨s, hs_enum⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hdeg_map).mpr hsplit_map
  have hs_inj : Function.Injective s :=
    (hs_enum.injective_iff_separable
      (by rw [Matrix.charpoly_natDegree_eq_dim]) A.charpoly_monic.ne_zero).mpr hsep
  have hfac : A.charpoly = C A.charpoly.leadingCoeff * ∏ i : Fin n, (Polynomial.X - C (s i)) := by
    have h1 := hs_enum.eq_C_mul_prod_X_sub_C (by rw [hdeg_map])
    simpa [Algebra.algebraMap_self, Polynomial.map_id] using h1
  have hlc_ne : A.charpoly.leadingCoeff ≠ 0 := by
    rw [A.charpoly_monic.leadingCoeff]
    exact one_ne_zero
  have hsol_univ : IsLinearOdeSolOn A X Set.univ := fun t _ ↦ hX t
  have hcd_univ : ContDiffOn ℝ ∞ X Set.univ :=
    contDiffOn_infty_of_isLinearOdeSolOn isOpen_univ hsol_univ
  have hcoord : ∀ j : Fin n, ∃ w : Fin n → ℂ,
      ∀ t : ℝ, X t j = ∑ i : Fin n, w i * Complex.exp (s i * (t : ℂ)) := by
    intro j
    have hj_cd : ContDiff ℝ n (fun t ↦ X t j) := by
      let proj_j : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) j
      have htop : ContDiff ℝ ∞ (fun t ↦ proj_j (X t)) :=
        proj_j.contDiff.comp (contDiffOn_univ.mp hcd_univ)
      exact htop.of_le (by simp)
    have hj_ode : ∀ t : ℝ, ODE.polyDiffOp A.charpoly (fun u ↦ X u j) t = 0 :=
      fun t ↦ (cayley_hamilton_ziebur_component isOpen_univ hsol_univ j (Set.mem_univ t)).1
    exact (ODE.contDiff_and_polyDiffOp_eq_zero_iff hs_inj hlc_ne hfac (fun t ↦ X t j)).mp
      ⟨hj_cd, hj_ode⟩
  choose w hw using hcoord
  have hmem : ∀ lam : ℂ,
      lam ∈ Set.range s ↔ (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    intro lam
    rw [hs_enum.range_eq_rootSet, det_sub_smul_one_eq_zero_iff_isRoot_charpoly,
      Polynomial.mem_rootSet_of_ne A.charpoly_monic.ne_zero, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id, Polynomial.IsRoot.def]
  let e : Fin n ≃ {lam : ℂ // (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} :=
    (Equiv.ofInjective s hs_inj).trans (Equiv.subtypeEquivRight hmem)
  refine ⟨fun r j ↦ w j (e.symm r), fun t ↦ ?_⟩
  ext j
  rw [hw j t, ← e.sum_comp]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_val : (e i).1 = s i := rfl
  rw [he_val, mul_comm]

/-- **General modal atom decomposition (unrestricted)**: for any $A \in M_n(\mathbb{C})$ (without
assuming `A.charpoly.Separable`), every global solution of $X'(t) = A X(t)$ on $\mathbb{R}$ is a
vector linear combination of polynomial-exponential atoms $t^k \exp(\lambda t)$ ($0 \le k <
m_\lambda$) built from the roots $\lambda$ of $\det(A - \lambda I) = 0$. -/
theorem cayley_hamilton_ziebur_modal_atoms_general {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X : ℝ → Fin n → ℂ} (hX : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t) t) :
    ∃ c : {lam : ℂ // (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} → Fin n → Fin n → ℂ,
      (∀ r (k : Fin n), A.charpoly.rootMultiplicity r.1 ≤ k.1 → c r k = 0) ∧
      ∀ t : ℝ, X t = ∑ r, ∑ k : Fin n,
        ((t : ℂ) ^ k.1 * Complex.exp (r.1 * (t : ℂ))) • c r k := by
  rcases n with _ | n
  · exact ⟨0, fun _ _ _ ↦ rfl, fun t ↦ Subsingleton.elim _ _⟩
  let f : Module.End ℂ (Fin (n + 1) → ℂ) := A.toLin'
  have hmem0 : X 0 ∈ (⨆ μ : ℂ, f.maxGenEigenspace μ) := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  obtain ⟨v, hv_mem, hv_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem0
  have hnil_mult : ∀ μ (w : Fin (n + 1) → ℂ), w ∈ f.maxGenEigenspace μ →
      ((A - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^
        (A.charpoly.rootMultiplicity μ)) *ᵥ w = 0 := by
    intro μ w hw
    let g := (f - algebraMap ℂ (Module.End ℂ (Fin (n + 1) → ℂ)) μ).restrict
      (Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ)
    have hae := LinearMap.aeval_self_charpoly g
    rw [(Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap
      f μ).charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at hae
    have hfin : Module.finrank ℂ (f.maxGenEigenspace μ) = A.charpoly.rootMultiplicity μ := by
      rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']
    have hpow : (g ^ A.charpoly.rootMultiplicity μ) ⟨w, hw⟩ = 0 := by rw [← hfin, hae]; rfl
    have hpow_val : ∀ m : ℕ, ((g ^ m) ⟨w, hw⟩).1 =
        ((f - algebraMap ℂ (Module.End ℂ (Fin (n + 1) → ℂ)) μ) ^ m) w := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
    have hsub : ((f - algebraMap ℂ (Module.End ℂ (Fin (n + 1) → ℂ)) μ) ^
        A.charpoly.rootMultiplicity μ) w = 0 := by
      rw [← hpow_val (A.charpoly.rootMultiplicity μ), hpow]; rfl
    have hlin : f - algebraMap ℂ (Module.End ℂ (Fin (n + 1) → ℂ)) μ =
        (A - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).toLin' := by
      ext i j; simp [f, Algebra.algebraMap_eq_smul_one, map_sub, map_smul]
    rwa [hlin, ← Matrix.toLin'_pow, Matrix.toLin'_apply] at hsub
  let c : {lam : ℂ // (A - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 0} →
      Fin (n + 1) → Fin (n + 1) → ℂ :=
    fun r k ↦ ((k.1.factorial : ℂ)⁻¹) •
      ((A - r.1 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ^ k.1 *ᵥ v r.1)
  refine ⟨c, fun r k hk ↦ ?_, ?_⟩
  · dsimp only [c]
    rw [← Nat.sub_add_cancel hk, pow_add, ← Matrix.mulVec_mulVec,
      hnil_mult r.1 (v r.1) (hv_mem r.1), Matrix.mulVec_zero, smul_zero]
  · have hv_root : ∀ μ ∈ v.support,
        (A - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 0 := fun μ hμ ↦ by
      have hpos : 0 < Module.finrank ℂ (f.maxGenEigenspace μ) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v μ, hv_mem μ⟩, by
          simpa using Finsupp.mem_support_iff.mp hμ⟩
      rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin'] at hpos
      exact (det_sub_smul_one_eq_zero_iff_isRoot_charpoly A μ).mpr
        ((Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).mp hpos)
    let Y : ℝ → Fin (n + 1) → ℂ := fun t ↦
      ∑ r, ∑ k : Fin (n + 1), ((t : ℂ) ^ k.1 * Complex.exp (r.1 * (t : ℂ))) • c r k
    have hY_deriv : ∀ t : ℝ, HasDerivAt Y (A *ᵥ Y t) t := fun t ↦ by
      have hterm : ∀ r :
          {lam : ℂ // (A - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 0},
          HasDerivAt (fun s : ℝ ↦ ∑ k : Fin (n + 1),
              ((s : ℂ) ^ k.1 * Complex.exp (r.1 * (s : ℂ))) • c r k)
            (A *ᵥ ∑ k : Fin (n + 1),
              ((t : ℂ) ^ k.1 * Complex.exp (r.1 * (t : ℂ))) • c r k) t := fun r ↦ by
        set N := A - r.1 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        let S : ℝ → Fin (n + 1) → ℂ := fun s ↦ ∑ k : Fin (n + 1), ((s : ℂ) ^ k.1) • c r k
        have hS_deriv : HasDerivAt S (N *ᵥ S t) t := by
          have hk_d : ∀ k : Fin (n + 1), HasDerivAt (fun s : ℝ ↦ ((s : ℂ) ^ k.1) • c r k)
              (if k.1 = 0 then 0 else ((k.1 : ℂ) * (t : ℂ) ^ (k.1 - 1)) • c r k) t := by
            intro k; by_cases hk0 : k.1 = 0
            · simp only [hk0, pow_zero, ↓reduceIte]; exact hasDerivAt_const t _
            · simp only [hk0, ↓reduceIte]
              exact ((hasDerivAt_pow k.1 (t : ℂ)).comp_ofReal).smul_const (c r k)
          refine (HasDerivAt.fun_sum fun k _ ↦ hk_d k).congr_deriv ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, Nat.add_sub_cancel]
          rw [Matrix.mulVec_sum, Fin.sum_univ_castSucc]
          have hm_le : A.charpoly.rootMultiplicity r.1 ≤ n + 1 := by
            rw [← Polynomial.count_roots]
            exact (Multiset.count_le_card _ _).trans (by
              simpa [Matrix.charpoly_natDegree_eq_dim] using Polynomial.card_roots' A.charpoly)
          have hlast : N *ᵥ (((t : ℂ) ^ (Fin.last n : ℕ)) • c r (Fin.last n)) = 0 := by
            have hpow_n1 : N ^ (n + 1) =
                N ^ (n + 1 - A.charpoly.rootMultiplicity r.1) *
                  N ^ A.charpoly.rootMultiplicity r.1 := by
              rw [← pow_add, Nat.sub_add_cancel hm_le]
            have hpow_last : N *ᵥ (N ^ n *ᵥ v r.1) = 0 := by
              rw [Matrix.mulVec_mulVec, ← pow_succ', hpow_n1, ← Matrix.mulVec_mulVec,
                hnil_mult r.1 (v r.1) (hv_mem r.1), Matrix.mulVec_zero]
            simp [c, N, Matrix.mulVec_smul, hpow_last]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [c]; simp only [Fin.val_succ, Fin.val_castSucc]
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ',
            smul_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hm1 : ((m.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m.1)
          congr 1
          rw [mul_assoc, mul_left_comm ((m.1 + 1 : ℕ) : ℂ) ((t : ℂ) ^ m.1),
            ← mul_assoc ((m.1 + 1 : ℕ) : ℂ), mul_inv_cancel₀ hm1, one_mul]
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (r.1 * (s : ℂ)))
            (r.1 * Complex.exp (r.1 * (t : ℂ))) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ r.1 * (s : ℂ)) r.1 t := by
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
              (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r.1
          exact ((Complex.hasDerivAt_exp (r.1 * (t : ℂ))).comp t hlin).congr_deriv
            (mul_comm _ r.1)
        have heq_fun : (fun s : ℝ ↦ Complex.exp (r.1 * (s : ℂ)) • S s) =
            fun s : ℝ ↦ ∑ k : Fin (n + 1),
              ((s : ℂ) ^ k.1 * Complex.exp (r.1 * (s : ℂ))) • c r k := by
          ext s; simp only [S, Finset.smul_sum, smul_smul, mul_comm (Complex.exp _)]
        refine ((hexp.smul hS_deriv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (congr_fun heq_fun.symm))).congr_deriv ?_
        have hNA : r.1 • S t + N *ᵥ S t = A *ᵥ S t := by
          simp [N, Matrix.sub_mulVec, Matrix.smul_mulVec]
        rw [← congr_fun heq_fun t, Matrix.mulVec_smul, ← hNA]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simpa only [Y, Matrix.mulVec_sum] using HasDerivAt.fun_sum fun r _ ↦ hterm r
    have hY_init : Y 0 = X 0 := by
      simp only [Y, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hsum_k : ∀ r :
          {lam : ℂ // (A - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 0},
          (∑ k : Fin (n + 1), (0 : ℂ) ^ k.1 • c r k) = v r.1 := fun r ↦ by
        rw [Fin.sum_univ_succ]; simp [c]
      simp_rw [hsum_k, ← hv_sum, Finsupp.sum]
      rw [← Finset.sum_image (f := v) (g := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact (Finset.sum_subset
        (fun μ hμ ↦ Finset.mem_image.mpr ⟨⟨μ, hv_root μ hμ⟩, Finset.mem_univ _, rfl⟩)
        fun μ _ hμ ↦ Finsupp.notMem_support_iff.mp hμ).symm
    exact fun t ↦ (eq_linearCauchySol_of_forall_hasDerivAt hX rfl t).trans
      (eq_linearCauchySol_of_forall_hasDerivAt hY_deriv hY_init t).symm

/-! ### Low-Dimensional Trace-Determinant Identities and Scalar ODEs ($n = 2, 3$) -/

/-- For a $2 \times 2$ complex matrix $A$, $\det(A) = \frac{1}{2}(\mathrm{tr}(A)^2 -
\mathrm{tr}(A^2))$. -/
theorem det_fin_two_eq_half_trace_sq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.det = (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) := by
  have hcard := A.coeff_charpolyRev_card
  rw [Fintype.card_fin, coeff_charpolyRev_two_eq_half_trace_sq] at hcard
  linear_combination -hcard

/-- Real counterpart of `det_fin_two_eq_half_trace_sq` for $A \in M_2(\mathbb{R})$. -/
theorem det_fin_two_eq_half_trace_sq_real (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.det = (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) := by
  have hcard := A.coeff_charpolyRev_card
  rw [Fintype.card_fin, coeff_charpolyRev_two_eq_half_trace_sq] at hcard
  linear_combination -hcard

/-- Second-order scalar homogeneous ODE $x_j''(t) - \mathrm{tr}(A) x_j'(t) + \det(A) x_j(t) = 0$
satisfied by each component of a $2 \times 2$ linear ODE solution $X'(t) = A X(t)$. -/
theorem cayley_hamilton_ziebur_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    {X : ℝ → Fin 2 → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U)
    (j : Fin 2) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv 2 (fun s ↦ X s j) t - A.trace * deriv (fun s ↦ X s j) t + A.det * X t j = 0 := by
  have h := (cayley_hamilton_ziebur_component hU hX j ht).2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hc2 : A.charpoly.coeff 2 = 1 := coeff_charpoly_self A
  have hc1 : A.charpoly.coeff 1 = -A.trace := by
    have h1 := coeff_charpoly_sub_eq_coeff_charpolyRev A (k := 1) (by decide)
    rwa [coeff_charpolyRev_one_eq_neg_trace] at h1
  have hc0 : A.charpoly.coeff 0 = A.det := by
    have hd := Matrix.det_eq_sign_charpoly_coeff A
    rw [Fintype.card_fin] at hd
    linear_combination -hd
  rw [hc0, hc1, hc2, iteratedDeriv_zero, iteratedDeriv_one] at h
  linear_combination h

/-- For a $3 \times 3$ complex matrix $A$,
$\det(A) = \frac{1}{6}(\mathrm{tr}(A)^3 - 3\,\mathrm{tr}(A)\mathrm{tr}(A^2) +
2\,\mathrm{tr}(A^3))$. -/
theorem det_fin_three_eq_sixth_trace_cube (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.det =
      (1 / 6 : ℂ) * (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) := by
  have hcard := A.coeff_charpolyRev_card
  rw [Fintype.card_fin, coeff_charpolyRev_three_eq_neg_sixth_trace_cube] at hcard
  have hpow : (-1 : ℂ) ^ 3 = -1 := by ring
  rw [hpow] at hcard; linear_combination hcard

/-- Real counterpart of `det_fin_three_eq_sixth_trace_cube` for $A \in M_3(\mathbb{R})$. -/
theorem det_fin_three_eq_sixth_trace_cube_real (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.det =
      (1 / 6 : ℝ) * (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) := by
  have hcard := A.coeff_charpolyRev_card
  rw [Fintype.card_fin, coeff_charpolyRev_three_eq_neg_sixth_trace_cube] at hcard
  have hpow : (-1 : ℝ) ^ 3 = -1 := by ring
  rw [hpow] at hcard; linear_combination hcard

/-- Third-order scalar homogeneous ODE
$x_j'''(t) - \mathrm{tr}(A) x_j''(t) + \frac{1}{2}(\mathrm{tr}(A)^2 - \mathrm{tr}(A^2)) x_j'(t) -
\det(A) x_j(t) = 0$ satisfied by each component of a $3 \times 3$ linear ODE solution
$X'(t) = A X(t)$. -/
theorem cayley_hamilton_ziebur_fin_three {A : Matrix (Fin 3) (Fin 3) ℂ}
    {X : ℝ → Fin 3 → ℂ} {U : Set ℝ} (hU : IsOpen U) (hX : IsLinearOdeSolOn A X U)
    (j : Fin 3) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv 3 (fun s ↦ X s j) t - A.trace * iteratedDeriv 2 (fun s ↦ X s j) t +
      (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv (fun s ↦ X s j) t -
      A.det * X t j = 0 := by
  have h := (cayley_hamilton_ziebur_component hU hX j ht).2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  have hc3 : A.charpoly.coeff 3 = 1 := coeff_charpoly_self A
  have hc2 : A.charpoly.coeff 2 = -A.trace := by
    have h2 := coeff_charpoly_sub_eq_coeff_charpolyRev A (k := 1) (by decide)
    rwa [coeff_charpolyRev_one_eq_neg_trace] at h2
  have hc1 : A.charpoly.coeff 1 = (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) := by
    have h1 := coeff_charpoly_sub_eq_coeff_charpolyRev A (k := 2) (by decide)
    rwa [coeff_charpolyRev_two_eq_half_trace_sq] at h1
  have hc0 : A.charpoly.coeff 0 = -A.det := by
    have hd := Matrix.det_eq_sign_charpoly_coeff A
    rw [Fintype.card_fin] at hd
    have hpow : (-1 : ℂ) ^ 3 = -1 := by ring
    rw [hpow] at hd; linear_combination hd
  rw [hc0, hc1, hc2, hc3, iteratedDeriv_zero, iteratedDeriv_one] at h
  linear_combination h

/-! ### 3. Horner Truncations of the Characteristic Polynomial (`hornerCharpoly`) -/

/-- The $j$-th Horner truncation polynomial
$p_{j, A}(\lambda) = \sum_{m=0}^{j} a_{n - j + m} \lambda^m$ associated with the characteristic
polynomial $p_A(\lambda) = \sum_{k=0}^{n} a_k \lambda^k$ of $A \in M_n(R)$. -/
noncomputable def hornerCharpoly {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j : ℕ) : Polynomial R :=
  ∑ m ∈ Finset.range (j + 1), Polynomial.C (A.charpoly.coeff (n - j + m)) * Polynomial.X ^ m

/-- Definitional expansion of `hornerCharpoly`. -/
theorem hornerCharpoly_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    hornerCharpoly A j =
      ∑ m ∈ Finset.range (j + 1),
        Polynomial.C (A.charpoly.coeff (n - j + m)) * Polynomial.X ^ m := by rfl

/-- At index $j = 0$, `hornerCharpoly A 0` is the constant polynomial $1$. -/
@[simp, grind =]
theorem hornerCharpoly_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    hornerCharpoly A 0 = 1 := by
  nontriviality R
  rw [hornerCharpoly_def, Finset.sum_range_one, Nat.sub_zero, add_zero, pow_zero, mul_one,
    coeff_charpoly_self, map_one]

/-- At the full dimension $j = n$, `hornerCharpoly A n` recovers `A.charpoly`. -/
@[simp, grind =]
theorem hornerCharpoly_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    hornerCharpoly A n = A.charpoly := by
  nontriviality R
  rw [hornerCharpoly_def, Nat.sub_self]; simp only [zero_add]
  have hdeg : A.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  conv_rhs => rw [A.charpoly.as_sum_range_C_mul_X_pow, hdeg]

/-- Horner step recurrence: for $j + 1 \le n$,
$p_{j+1, A}(X) = X \cdot p_{j, A}(X) + C(a_{n - (j + 1)})$. -/
theorem hornerCharpoly_succ {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    {j : ℕ} (hj : j + 1 ≤ n) :
    hornerCharpoly A (j + 1) =
      Polynomial.X * hornerCharpoly A j + Polynomial.C (A.charpoly.coeff (n - (j + 1))) := by
  rw [hornerCharpoly_def, Finset.sum_range_succ', add_zero, pow_zero, mul_one, hornerCharpoly_def,
    Finset.mul_sum]
  refine congr_arg (· + Polynomial.C (A.charpoly.coeff (n - (j + 1))))
    (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [show n - (j + 1) + (m + 1) = n - j + m by omega, pow_succ']; ring

/-- Explicit coefficient formula for `hornerCharpoly A j`. -/
theorem coeff_hornerCharpoly {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j k : ℕ) :
    (hornerCharpoly A j).coeff k =
      if k ≤ j then A.charpoly.coeff (n - j + k) else 0 := by
  change Polynomial.lcoeff R k (hornerCharpoly A j) = _
  rw [hornerCharpoly_def, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkj : k ≤ j
  · rw [ite_eq_left hkj, Finset.sum_ite_eq (Finset.range (j + 1)) k,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))]
  · rw [ite_eq_right hkj]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    split_ifs with hkm <;> [exact absurd (by omega) hkj; rfl]

/-- For $j \le n$ over a nontrivial commutative ring, `hornerCharpoly A j` has degree $j$. -/
theorem natDegree_hornerCharpoly {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix (Fin n) (Fin n) R) {j : ℕ} (hj : j ≤ n) :
    (hornerCharpoly A j).natDegree = j := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_hornerCharpoly, ite_eq_right (not_le_of_gt hk)]
  · rw [coeff_hornerCharpoly, ite_eq_left le_rfl, Nat.sub_add_cancel hj, coeff_charpoly_self]
    exact one_ne_zero

/-- For $j \le n$, `hornerCharpoly A j` is monic. -/
theorem monic_hornerCharpoly {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    {j : ℕ} (hj : j ≤ n) :
    (hornerCharpoly A j).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]; nontriviality R
  rw [natDegree_hornerCharpoly A hj, coeff_hornerCharpoly, ite_eq_left le_rfl,
    Nat.sub_add_cancel hj, coeff_charpoly_self]

/-- Evaluating `hornerCharpoly A j` ($j \le n$) at $A$ yields the $j$-th Faddeev–Le Verrier
resolvent matrix `A.faddeevMatrix j`. -/
theorem aeval_self_hornerCharpoly_eq_faddeevMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {j : ℕ} (hj : j ≤ n) :
    Polynomial.aeval A (hornerCharpoly A j) = A.faddeevMatrix j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hornerCharpoly_succ A hj, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ih (Nat.le_of_succ_le hj), Matrix.faddeevMatrix_succ,
      coeff_charpoly_sub_eq_coeff_charpolyRev A hj]

/-- Matrix evaluation of `hornerCharpoly A 0` at $A$ is the identity matrix. -/
@[grind =]
theorem aeval_self_hornerCharpoly_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    Polynomial.aeval A (hornerCharpoly A 0) = 1 := by simp

/-- For $A \in M_2(R)$, $p_{1, A}(A) = -\mathrm{tr}(A) I + A$. -/
theorem aeval_self_hornerCharpoly_fin_two_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    Polynomial.aeval A (hornerCharpoly A 1) = -A.trace • (1 : Matrix (Fin 2) (Fin 2) R) + A := by
  rw [hornerCharpoly_succ A (by decide), hornerCharpoly_zero, mul_one, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    coeff_charpoly_sub_eq_coeff_charpolyRev A (by decide), coeff_charpolyRev_one_eq_neg_trace,
    neg_smul, add_comm]

/-- For $A \in M_3(R)$, $p_{1, A}(A) = A - \mathrm{tr}(A) I$. -/
theorem aeval_self_hornerCharpoly_fin_three_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    Polynomial.aeval A (hornerCharpoly A 1) = A - A.trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [hornerCharpoly_succ A (by decide), hornerCharpoly_zero, mul_one, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    coeff_charpoly_sub_eq_coeff_charpolyRev A (by decide), coeff_charpolyRev_one_eq_neg_trace,
    neg_smul, sub_eq_add_neg]

/-- For $A \in M_3(\mathbb{C})$,
$p_{2, A}(A) = A^2 - \mathrm{tr}(A) A + \frac{1}{2}(\mathrm{tr}(A)^2 - \mathrm{tr}(A^2)) I$. -/
theorem aeval_self_hornerCharpoly_fin_three_two (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Polynomial.aeval A (hornerCharpoly A 2) =
      A ^ 2 - A.trace • A +
        ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [hornerCharpoly_succ A (by decide), map_add, map_mul, Polynomial.aeval_X,
    aeval_self_hornerCharpoly_fin_three_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    coeff_charpoly_sub_eq_coeff_charpolyRev A (by decide), coeff_charpolyRev_two_eq_half_trace_sq,
    mul_sub, Matrix.mul_smul, mul_one, ← sq]

/-- Real counterpart of `aeval_self_hornerCharpoly_fin_three_two` for $A \in M_3(\mathbb{R})$. -/
theorem aeval_self_hornerCharpoly_fin_three_two_real (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Polynomial.aeval A (hornerCharpoly A 2) =
      A ^ 2 - A.trace • A +
        ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [hornerCharpoly_succ A (by decide), map_add, map_mul, Polynomial.aeval_X,
    aeval_self_hornerCharpoly_fin_three_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    coeff_charpoly_sub_eq_coeff_charpolyRev A (by decide), coeff_charpolyRev_two_eq_half_trace_sq,
    mul_sub, Matrix.mul_smul, mul_one, ← sq]

/-! ### 4. Extended Cayley–Hamilton–Ziebur Theorem & Sharpness -/

/-- **Semilinear ODE smoothness bootstrap**: if $U \subseteq \mathbb{R}$ is open, $F$ is of class
$C^m$, and $X'(t) = A X(t) + F(t, X(t))$ on $U$, then $X$ is $C^{m+1}$ on $U$ and
$s \mapsto F(s, X(s))$ is $C^m$ on $U$. -/
theorem contDiffOn_of_semilinear_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {X : ℝ → Fin n → ℂ} {U : Set ℝ} {m : ℕ}
    (hU : IsOpen U) (hF : ContDiff ℝ (m : ℕ) F)
    (hX : ∀ t ∈ U, HasDerivAt X (A *ᵥ X t + F (t, X t)) t) :
    ContDiffOn ℝ ((m + 1 : ℕ)) X U ∧ ContDiffOn ℝ (m : ℕ) (fun s ↦ F (s, X s)) U := by
  have hX_cd : ContDiffOn ℝ ((m + 1 : ℕ)) X U := by
    induction m with
    | zero =>
      rw [show (((0 + 1 : ℕ) : ℕ∞ω)) = (0 : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen hU]
      have hcont : ContinuousOn X U := fun t ht ↦ (hX t ht).continuousAt.continuousWithinAt
      have hrhs : ContDiffOn ℝ (0 : ℕ) (fun s ↦ A *ᵥ X s + F (s, X s)) U :=
        contDiffOn_zero.mpr (((mulVecCLM A).continuous.comp_continuousOn hcont).add
          (hF.continuous.comp_continuousOn (continuousOn_id.prodMk hcont)))
      exact ⟨fun t ht ↦ (hX t ht).differentiableAt.differentiableWithinAt, by simp,
        hrhs.congr fun t ht ↦ (hX t ht).deriv⟩
    | succ m ih =>
      have hX_m : ContDiffOn ℝ ((m + 1 : ℕ)) X U := ih (hF.of_le (by norm_cast; omega))
      rw [show (((m + 1 + 1 : ℕ) : ℕ∞ω)) = ((m + 1 : ℕ) : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen hU]
      have hrhs : ContDiffOn ℝ ((m + 1 : ℕ)) (fun s ↦ A *ᵥ X s + F (s, X s)) U :=
        ((mulVecCLM A).contDiff.comp_contDiffOn hX_m).add
          (hF.comp_contDiffOn (contDiffOn_id.prodMk hX_m))
      exact ⟨fun t ht ↦ (hX t ht).differentiableAt.differentiableWithinAt, by simp,
        hrhs.congr fun t ht ↦ (hX t ht).deriv⟩
  refine ⟨hX_cd, ?_⟩
  exact hF.comp_contDiffOn (contDiffOn_id.prodMk (hX_cd.of_le (by norm_cast; omega)))

/-- Coordinatewise evaluation of `iteratedDeriv` on an open set for any $C^r$ vector-valued map. -/
theorem iteratedDeriv_pi_apply_of_contDiffOn {n : ℕ} {X : ℝ → Fin n → ℂ} {U : Set ℝ} {r k : ℕ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (r : ℕ) X U) (hk : k ≤ r) {t : ℝ} (ht : t ∈ U)
    (i : Fin n) :
    iteratedDeriv k X t i = iteratedDeriv k (fun s ↦ X s i) t := by
  have hca : ContDiffAt ℝ (r : ℕ) X t := hX.contDiffAt (hU.mem_nhds ht)
  exact (iteratedDeriv_comp_clm_of_contDiffAt (ContinuousLinearMap.proj (R := ℝ) i) hca
    (by exact_mod_cast hk)).symm

/-- Coordinatewise `iteratedDeriv` commutation for a semilinear ODE solution up to order
$m + 1$. -/
theorem iteratedDeriv_pi_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {X : ℝ → Fin n → ℂ} {U : Set ℝ} {m k : ℕ}
    (hU : IsOpen U) (hF : ContDiff ℝ (m : ℕ) F)
    (hX : ∀ t ∈ U, HasDerivAt X (A *ᵥ X t + F (t, X t)) t)
    (hk : k ≤ m + 1) {t : ℝ} (ht : t ∈ U) (i : Fin n) :
    iteratedDeriv k X t i = iteratedDeriv k (fun s ↦ X s i) t :=
  iteratedDeriv_pi_apply_of_contDiffOn hU (contDiffOn_of_semilinear_ode hU hF hX).1 hk ht i

/-- **Higher-order semilinear derivative expansion**: for $1 \le k \le m + 1$ on an open set $U$
where $F$ is $C^m$ and $X'(t) = A X(t) + F(t, X(t))$,
$X^{(k)}(t) = A^k X(t) + \sum_{j=0}^{k-1} A^j \partial_t^{(k-j-1)} F(t, X(t))$. -/
theorem iteratedDeriv_semilinear_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {X : ℝ → Fin n → ℂ} {U : Set ℝ} {m k : ℕ}
    (hU : IsOpen U) (hF : ContDiff ℝ (m : ℕ) F)
    (hX : ∀ t ∈ U, HasDerivAt X (A *ᵥ X t + F (t, X t)) t)
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv k X t =
      (A ^ k) *ᵥ X t +
        ∑ j ∈ Finset.range k, (A ^ j) *ᵥ iteratedDeriv (k - j - 1) (fun s ↦ F (s, X s)) t := by
  let g : ℝ → Fin n → ℂ := fun s ↦ F (s, X s)
  have hg_cd : ContDiffOn ℝ (m : ℕ) g U := (contDiffOn_of_semilinear_ode hU hF hX).2
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  clear hk1
  induction r generalizing t with
  | zero =>
    simp [iteratedDeriv_one, (hX t ht).deriv]
  | succ r ih =>
    have hrm : r + 1 ≤ m := by omega
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (r + 1) X =ᶠ[𝓝 t] fun s ↦
        (A ^ (r + 1)) *ᵥ X s +
          ∑ j ∈ Finset.range (r + 1), (A ^ j) *ᵥ iteratedDeriv (r + 1 - j - 1) g s :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun s hs ↦ ih hs (by omega)
    have hd1 : HasDerivAt (fun s ↦ (A ^ (r + 1)) *ᵥ X s)
        ((A ^ (r + 2)) *ᵥ X t + (A ^ (r + 1)) *ᵥ g t) t := by
      have h := hasDerivAt_mulVec (A ^ (r + 1)) (hX t ht)
      simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ] using h
    have hd2 : HasDerivAt
        (fun s ↦ ∑ j ∈ Finset.range (r + 1), (A ^ j) *ᵥ iteratedDeriv (r + 1 - j - 1) g s)
        (∑ j ∈ Finset.range (r + 1), (A ^ j) *ᵥ iteratedDeriv (r + 2 - j - 1) g t) t := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hj_lt : j < r + 1 := Finset.mem_range.mp hj
      have hord_lt : r + 1 - j - 1 < m := by omega
      have hda := differentiableAt_iteratedDeriv_of_contDiffOn hU hg_cd hord_lt ht
      have hstep : HasDerivAt (iteratedDeriv (r + 1 - j - 1) g)
          (iteratedDeriv (r + 2 - j - 1) g t) t := by
        have hidx : r + 1 - j - 1 + 1 = r + 2 - j - 1 := by omega
        rw [← hidx, iteratedDeriv_succ]
        exact hda.hasDerivAt
      exact hasDerivAt_mulVec (A ^ j) hstep
    have hd_all := (hd1.add hd2).congr_of_eventuallyEq heq
    rw [hd_all.deriv]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : r + 1 + 1 - (r + 1) - 1 = 0 := by omega
    rw [hlast, iteratedDeriv_zero]
    change (A ^ (r + 2)) *ᵥ X t + (A ^ (r + 1)) *ᵥ g t +
        ∑ j ∈ Finset.range (r + 1), (A ^ j) *ᵥ iteratedDeriv (r + 2 - j - 1) g t =
      (A ^ (r + 2)) *ᵥ X t +
        ((∑ j ∈ Finset.range (r + 1), (A ^ j) *ᵥ iteratedDeriv (r + 2 - j - 1) g t) +
          (A ^ (r + 1)) *ᵥ g t)
    abel

/-- **Unsplit Extended Cayley–Hamilton–Ziebur Identity**: if $F$ is of class $C^{n-1}$ and $X$
solves `IsSemilinearCauchySol A F τ X₀ X`, then for all $t > \tau$,
$\sum_{k=0}^{n} a_k X^{(k)}(t) = \sum_{j=0}^{n-1} p_{j, A}(A) \partial_t^{(n-j-1)} F(t, X(t))$. -/
theorem extended_cayley_hamilton_ziebur_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hF : ContDiff ℝ (n - 1 : ℕ) F) (hX : IsSemilinearCauchySol A F τ X₀ X)
    {t : ℝ} (ht : t > τ) :
    ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • iteratedDeriv k X t =
      ∑ j ∈ Finset.range n,
        (Polynomial.aeval A (hornerCharpoly A j)) *ᵥ
          iteratedDeriv (n - j - 1) (fun s ↦ F (s, X s)) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  let g : ℝ → Fin n → ℂ := fun s ↦ F (s, X s)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      A.charpoly.coeff k • iteratedDeriv k X t =
        (A.charpoly.coeff k • A ^ k) *ᵥ X t +
          ∑ i ∈ Finset.range k,
            (A.charpoly.coeff k • A ^ i) *ᵥ iteratedDeriv (k - i - 1) g t := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [Matrix.smul_mulVec]
    · have hk_le : k ≤ n - 1 + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [iteratedDeriv_semilinear_ode isOpen_Ioi hF hX.2.1 hk_pos hk_le ht, smul_add,
        Matrix.smul_mulVec, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (Matrix.smul_mulVec _ _ _).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hch : ∑ k ∈ Finset.range (n + 1), (A.charpoly.coeff k • A ^ k) *ᵥ X t = 0 := by
    have h1 : ∑ k ∈ Finset.range (n + 1), (A.charpoly.coeff k • A ^ k) *ᵥ X t =
        (∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • A ^ k) *ᵥ X t := by
      rw [Matrix.sum_mulVec]
    have hdeg : A.charpoly.natDegree < n + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact Nat.lt_succ_self n
    rw [h1, ← Polynomial.aeval_eq_sum_range' hdeg, Matrix.aeval_self_charpoly, Matrix.zero_mulVec]
  rw [hch, zero_add]
  have hrhs : (∑ j ∈ Finset.range n,
      (Polynomial.aeval A (hornerCharpoly A j)) *ᵥ iteratedDeriv (n - j - 1) g t) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (j + 1),
        (A.charpoly.coeff (n - j + i) • A ^ i) *ᵥ iteratedDeriv (n - j - 1) g t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hornerCharpoly_def, map_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine (Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨n - p.1 + p.2, p.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_).symm
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact Sigma.ext (by omega) (heq_of_eq heq.2)
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact ⟨⟨n + q.2 - q.1, q.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
      Sigma.ext (by dsimp; omega) HEq.rfl⟩
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [show n - p.1 + p.2 - p.2 - 1 = n - p.1 - 1 by omega]

/-- **Extended Cayley–Hamilton–Ziebur Theorem**: for $n \ge 1$, a $C^{n-1}$ nonlinearity $F$, and a
solution $X$ of the semilinear Cauchy problem $X'(t) = A X(t) + F(t, X(t))$ ($t > \tau$),
$X(\tau) = X_0$, the trajectory $X$ is $C^n$ on $(\tau, \infty)$, $s \mapsto F(s, X(s))$ is
$C^{n-1}$ on $(\tau, \infty)$, and $X$ satisfies the $n$-th order semilinear differential identity
with isolated zeroth-order forcing $p_{n-1, A}(A) F(t, X(t))$ on $(\tau, \infty)$ together with
$X(\tau) = X_0$. -/
theorem extended_cayley_hamilton_ziebur {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hn : 1 ≤ n) (hF : ContDiff ℝ (n - 1 : ℕ) F) (hX : IsSemilinearCauchySol A F τ X₀ X) :
    ContDiffOn ℝ (n : ℕ) X (Set.Ioi τ) ∧
      ContDiffOn ℝ (n - 1 : ℕ) (fun s ↦ F (s, X s)) (Set.Ioi τ) ∧
      (∀ t > τ,
        (∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • iteratedDeriv k X t) -
          ∑ j ∈ Finset.range (n - 1),
            (Polynomial.aeval A (hornerCharpoly A j)) *ᵥ
              iteratedDeriv (n - j - 1) (fun s ↦ F (s, X s)) t =
          (Polynomial.aeval A (hornerCharpoly A (n - 1))) *ᵥ F (t, X t)) ∧
      X τ = X₀ := by
  obtain ⟨hX_cd, hFX_cd⟩ := contDiffOn_of_semilinear_ode isOpen_Ioi hF hX.2.1
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  refine ⟨hX_cd.of_le (by norm_cast; omega), hFX_cd, fun t ht ↦ ?_, hX.2.2⟩
  have hsum := extended_cayley_hamilton_ziebur_sum hF hX ht
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := congr_arg Finset.range hn_eq.symm
  conv_rhs at hsum => rw [hrange, Finset.sum_range_succ]
  have hzero : n - (n - 1) - 1 = 0 := by omega
  rw [hzero, iteratedDeriv_zero] at hsum
  exact sub_eq_of_eq_add' hsum

/-- Exact $C^1$ specialization of `extended_cayley_hamilton_ziebur` in low dimensions
$1 \le n \le 2$, where $C^1$ regularity of $F$ suffices without modification. -/
theorem extended_cayley_hamilton_ziebur_of_le_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (hF : ContDiff ℝ 1 F)
    (hX : IsSemilinearCauchySol A F τ X₀ X) :
    ContDiffOn ℝ (n : ℕ) X (Set.Ioi τ) ∧
      ContDiffOn ℝ (n - 1 : ℕ) (fun s ↦ F (s, X s)) (Set.Ioi τ) ∧
      (∀ t > τ,
        (∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • iteratedDeriv k X t) -
          ∑ j ∈ Finset.range (n - 1),
            (Polynomial.aeval A (hornerCharpoly A j)) *ᵥ
              iteratedDeriv (n - j - 1) (fun s ↦ F (s, X s)) t =
          (Polynomial.aeval A (hornerCharpoly A (n - 1))) *ᵥ F (t, X t)) ∧
      X τ = X₀ :=
  extended_cayley_hamilton_ziebur hn1 (hF.of_le (by norm_cast; omega)) hX

/-! ### Counterexample to $C^1$-Sufficiency at Dimension $n = 3$ -/

private lemma hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s : ℝ ↦ (-1 : ℝ) * s ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ by
        rw [abs_of_neg (Set.mem_Iio.mp hs)]; ring
    exact (((hasDerivAt_pow 2 t).const_mul (-1 : ℝ)).congr_of_eventuallyEq heq).congr_deriv
      (by rw [abs_of_neg ht]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
    have hcongr : (fun u : ℝ ↦ u⁻¹ * (u * |u|)) =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ |u| :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦ inv_mul_cancel_left₀ hu |u|
    have h0 : Filter.Tendsto (fun u : ℝ ↦ |u|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
    exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' hcongr.symm
  · have heq : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by simp [abs_of_pos hs, sq]
    exact ((hasDerivAt_pow 2 t).congr_of_eventuallyEq heq).congr_deriv
      (by rw [abs_of_pos ht]; ring)

private lemma contDiff_one_mul_abs : ContDiff ℝ 1 (fun s : ℝ ↦ s * |s|) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mul_abs t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun s : ℝ ↦ s * |s|) = fun s : ℝ ↦ 2 * |s| from
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv]
  exact contDiff_zero.mpr (continuous_const.mul continuous_abs)

private lemma hasDerivAt_third_sq_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2 * |s|) (t * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2 * |s|) =ᶠ[𝓝 t]
        fun s : ℝ ↦ -(1 / 3 : ℝ) * s ^ 3 :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ by
        rw [abs_of_neg (Set.mem_Iio.mp hs)]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 3 : ℝ) * s ^ 3) (-t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (-(1 / 3 : ℝ))).congr_deriv (by norm_num; ring)
    exact (hd.congr_of_eventuallyEq heq).congr_deriv (by rw [abs_of_neg ht]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
    have hcongr : (fun u : ℝ ↦ u⁻¹ * ((1 / 3 : ℝ) * u ^ 2 * |u|)) =ᶠ[𝓝[≠] 0]
        fun u : ℝ ↦ (1 / 3 : ℝ) * u * |u| :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦ by field_simp [hu]
    have h0 : Filter.Tendsto (fun u : ℝ ↦ (1 / 3 : ℝ) * u * |u|) (𝓝 0) (𝓝 0) :=
      (((continuous_const.mul continuous_id).mul continuous_abs).tendsto' 0 0 (by simp))
    exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' hcongr.symm
  · have heq : (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2 * |s|) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
        rw [abs_of_pos (Set.mem_Ioi.mp hs)]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ)).congr_deriv (by norm_num; ring)
    exact (hd.congr_of_eventuallyEq heq).congr_deriv (by rw [abs_of_pos ht]; ring)

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ |s|) 0 := by
  intro hd
  have hright : HasDerivWithinAt (fun s : ℝ ↦ |s|) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id 0).hasDerivWithinAt.congr (fun s hs ↦ abs_of_nonneg (Set.mem_Ici.mp hs))
      (abs_of_nonneg le_rfl)
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ |s|) (-1) (Set.Iic 0) 0 :=
    (hasDerivAt_id 0).fun_neg.hasDerivWithinAt.congr
      (fun s hs ↦ abs_of_nonpos (Set.mem_Iic.mp hs)) (by simp)
  have h1 : deriv (fun s : ℝ ↦ |s|) 0 = 1 :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv (Set.Ici 0) hd.hasDerivAt.hasDerivWithinAt hright
  have h2 : deriv (fun s : ℝ ↦ |s|) 0 = -1 :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv (Set.Iic 0) hd.hasDerivAt.hasDerivWithinAt hleft
  linarith

/-- **Sharpness of $C^{n-1}$ regularity at $n = 3$**: there exist $A = 0 \in M_3(\mathbb{C})$,
$\tau = -1$, $X_0 \in \mathbb{C}^3$, a globally $C^1$ map $F : \mathbb{R} \times \mathbb{C}^3 \to
\mathbb{C}^3$, and a globally $C^1$ trajectory $X : \mathbb{R} \to \mathbb{C}^3$ solving
$X'(t) = A X(t) + F(t, X(t))$ everywhere with $X(\tau) = X_0$ such that at $t = 0 > \tau$ neither
$X''$ nor $\partial_t F(t, X(t))$ is differentiable at $0$ (so $X'''(0)$ and
$\partial_t^2 F(t, X(t))|_{t=0}$ fail to exist classically). -/
theorem exists_contDiff_one_not_differentiableAt_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (τ : ℝ) (X₀ : Fin 3 → ℂ)
      (F : ℝ × (Fin 3 → ℂ) → (Fin 3 → ℂ)) (X : ℝ → Fin 3 → ℂ),
      ContDiff ℝ 1 F ∧
      ContDiff ℝ 1 X ∧
      (∀ t : ℝ, HasDerivAt X (A *ᵥ X t + F (t, X t)) t) ∧
      IsSemilinearCauchySol A F τ X₀ X ∧
      (0 : ℝ) > τ ∧
      ¬ DifferentiableAt ℝ (iteratedDeriv 2 X) 0 ∧
      ¬ DifferentiableAt ℝ (deriv (fun s ↦ F (s, X s))) 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := 0
  let τ : ℝ := -1
  let X₀ : Fin 3 → ℂ := ![(1 / 3 : ℂ), 0, 0]
  let F : ℝ × (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun p ↦ ![((p.1 * |p.1| : ℝ) : ℂ), 0, 0]
  let X : ℝ → Fin 3 → ℂ := fun t ↦ ![(((1 / 3 : ℝ) * t ^ 2 * |t| : ℝ) : ℂ), 0, 0]
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_one_mul_abs.comp contDiff_fst)
    all_goals exact contDiff_const
  have hX_hasDeriv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + F (t, X t)) t := fun t ↦ by
    rw [hasDerivAt_pi]
    rintro ⟨_ | _ | _ | k, hk⟩
    · simp only [A, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
      change HasDerivAt (fun s : ℝ ↦ (((1 / 3 : ℝ) * s ^ 2 * |s| : ℝ) : ℂ))
        ((t * |t| : ℝ) : ℂ) t
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_third_sq_mul_abs t)
    · simpa [A, X, F] using hasDerivAt_const t (0 : ℂ)
    · simpa [A, X, F] using hasDerivAt_const t (0 : ℂ)
    · omega
  have hX_cd : ContDiff ℝ 1 X := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hX_hasDeriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv X = fun t ↦ A *ᵥ X t + F (t, X t) from funext fun t ↦ (hX_hasDeriv t).deriv]
    exact contDiff_zero.mpr (((mulVecCLM A).continuous.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hX_hasDeriv t).continuousAt)).add
      (hF_cd.continuous.comp (continuous_id.prodMk
        (continuous_iff_continuousAt.mpr fun t ↦ (hX_hasDeriv t).continuousAt))))
  have hX_init : X τ = X₀ := by ext i; fin_cases i <;> simp [X, X₀, τ]
  have hFX_deriv : deriv (fun s ↦ F (s, X s)) =
      fun s : ℝ ↦ (![((2 * |s| : ℝ) : ℂ), 0, 0] : Fin 3 → ℂ) := by
    ext s i
    have hd : HasDerivAt (fun u : ℝ ↦ F (u, X u))
        (![((2 * |s| : ℝ) : ℂ), 0, 0] : Fin 3 → ℂ) s := by
      rw [hasDerivAt_pi]
      rintro ⟨_ | _ | _ | k, hk⟩
      · change HasDerivAt (fun u : ℝ ↦ ((u * |u| : ℝ) : ℂ)) ((2 * |s| : ℝ) : ℂ) s
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_mul_abs s)
      · exact hasDerivAt_const s 0
      · exact hasDerivAt_const s 0
      · omega
    rw [hd.deriv]
  have hnot_diff : ¬ DifferentiableAt ℝ (deriv (fun s ↦ F (s, X s))) 0 := by
    rw [hFX_deriv]; intro hd
    have hd0 : DifferentiableAt ℝ (fun s : ℝ ↦ ((2 * |s| : ℝ) : ℂ)) 0 := by
      simpa [Matrix.cons_val_zero] using (differentiableAt_pi.mp hd) 0
    have hd_re : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * |s|) 0 := by
      convert Complex.reCLM.differentiableAt.comp 0 hd0 using 1; ext s; simp
    have hd_abs : DifferentiableAt ℝ (fun s : ℝ ↦ |s|) 0 := by
      convert hd_re.const_mul (1 / 2 : ℝ) using 1; ext s; ring
    exact not_differentiableAt_abs_zero hd_abs
  have hiter2_eq : iteratedDeriv 2 X = deriv (fun s ↦ F (s, X s)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [show deriv X = fun s ↦ F (s, X s) from by
      ext s i; rw [(hX_hasDeriv s).deriv]; simp [A]]
  refine ⟨A, τ, X₀, F, X, hF_cd, hX_cd, hX_hasDeriv,
    IsSemilinearCauchySol.of_forall_hasDerivAt hX_hasDeriv hX_init, by norm_num [τ], ?_, hnot_diff⟩
  rwa [hiter2_eq]

/-! ### 5. Non-Autonomous Matrix Perturbations & Vieta Characteristic Coefficients -/

/-- **Singularly non-autonomous matrix perturbation equivalence**: a time-dependent linear operator
$A(t) = A + B(t)$ in $X'(t) + A(t) X(t) = F(t, X(t))$ is pointwise equivalent to the constant-matrix
semilinear equation $X'(t) = (-A) X(t) + (F(t, X(t)) - B(t) X(t))$. -/
theorem singular_nonautonomous_perturbation_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)) (X : ℝ → Fin n → ℂ) (t : ℝ) :
    HasDerivAt X (-((A + B t) *ᵥ X t) + F (t, X t)) t ↔
      HasDerivAt X ((-A) *ᵥ X t + (F (t, X t) - B t *ᵥ X t)) t := by
  rw [show -((A + B t) *ᵥ X t) + F (t, X t) = (-A) *ᵥ X t + (F (t, X t) - B t *ᵥ X t) by
    rw [Matrix.add_mulVec, Matrix.neg_mulVec]; abel]

/-- **Extended Cayley–Hamilton–Ziebur Theorem for singularly non-autonomous systems** (Remark 2.7):
for $n \ge 1$, entrywise $C^{n-1}$ matrix perturbation $B(t)$, and $C^{n-1}$ forcing $F$, any
solution of $X'(t) + (A + B(t)) X(t) = F(t, X(t))$ ($t > \tau$), $X(\tau) = X_0$ satisfies the
extended Cayley–Hamilton–Ziebur identity with constant matrix `-A` and effective nonlinearity
$G(t, X) = F(t, X) - B(t) X$. -/
theorem extended_cayley_hamilton_ziebur_singular_nonautonomous {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {F : ℝ × (Fin n → ℂ) → (Fin n → ℂ)} {τ : ℝ} {X₀ : Fin n → ℂ} {X : ℝ → Fin n → ℂ}
    (hn : 1 ≤ n) (hB : ∀ i j, ContDiff ℝ (n - 1 : ℕ) (fun t ↦ B t i j))
    (hF : ContDiff ℝ (n - 1 : ℕ) F) (hX_cont : ContinuousOn X (Set.Ici τ))
    (hX_ode : ∀ t > τ, HasDerivAt X (-((A + B t) *ᵥ X t) + F (t, X t)) t)
    (hX_init : X τ = X₀) :
    ContDiffOn ℝ (n : ℕ) X (Set.Ioi τ) ∧
      ContDiffOn ℝ (n - 1 : ℕ) (fun s ↦ F (s, X s) - B s *ᵥ X s) (Set.Ioi τ) ∧
      (∀ t > τ,
        (∑ k ∈ Finset.range (n + 1), (-A).charpoly.coeff k • iteratedDeriv k X t) -
          ∑ j ∈ Finset.range (n - 1),
            (Polynomial.aeval (-A) (hornerCharpoly (-A) j)) *ᵥ
              iteratedDeriv (n - j - 1) (fun s ↦ F (s, X s) - B s *ᵥ X s) t =
          (Polynomial.aeval (-A) (hornerCharpoly (-A) (n - 1))) *ᵥ
            (F (t, X t) - B t *ᵥ X t)) ∧
      X τ = X₀ := by
  have hBmul : ContDiff ℝ (n - 1 : ℕ) (fun p : ℝ × (Fin n → ℂ) ↦ B p.1 *ᵥ p.2) := by
    rw [contDiff_pi]; intro i; simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ ↦
      ((hB i j).comp contDiff_fst).mul ((contDiff_pi.mp contDiff_snd) j)
  exact extended_cayley_hamilton_ziebur hn (hF.sub hBmul)
    ⟨hX_cont, fun t ht ↦ (singular_nonautonomous_perturbation_iff A B F X t).mp (hX_ode t ht),
      hX_init⟩

/-- **Vieta's formula for characteristic polynomial coefficients**: for $A \in M_n(\mathbb{C})$ and
$0 \le k \le n$, the degree-$(n - k)$ coefficient of `A.charpoly` equals $(-1)^k$ times the $k$-th
elementary symmetric function of the eigenvalue multiset `A.charpoly.roots`. -/
theorem coeff_charpoly_eq_sign_esymm_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : k ≤ n) :
    A.charpoly.coeff (n - k) = (-1) ^ k * A.charpoly.roots.esymm k := by
  rw [coeff_charpoly_sub_eq_coeff_charpolyRev A hk]
  exact Matrix.coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits
    (IsAlgClosed.splits A.charpoly) k

end Papers.arxiv_2210_01976
