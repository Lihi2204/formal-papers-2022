module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v2),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2206_07398.ModelAndLinearStability

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Steady States in the Local Limit: General Setup and Two-Species Analysis

Formalization of Section 5.1 (`ems_giuntaetal.tex`, lines 1035–1074), Section 5.2
(`ems_giuntaetal.tex`, lines 1077–1113), and Appendix B (`ems_giuntaetal.tex`, lines 1603–1624)
of Giunta, Hillen, Lewis, and Potts (`arXiv:2206.07398v2`) under standard Lean axioms.

## Main declarations

- **General `N`-species local-limit setup and constancy engine**:
  `localSteadyStateMatrix`, `localSteadyStateMatrix_mulVec_apply`, `deriv_localPotential_eq`,
  `deriv_localPotential_eq_zero_iff`, `localSteadyStateMatrix_mulVec_deriv_eq_zero_iff`,
  `forall_deriv_localPotential_eq_zero_iff_mulVec_eq_zero`,
  `eq_zero_or_det_eq_zero_of_mulVec_eq_zero`, `eq_zero_or_det_localSteadyStateMatrix_eq_zero`,
  `hasDerivWithinAt_aeval_mvPolynomial`, `sum_aeval_pderiv_mul_derivWithin_eq_zero`,
  `hasDerivAt_aeval_mvPolynomial`,
  `sum_aeval_pderiv_mul_deriv_eq_zero`, `const_of_isPreconnected_of_image_subset_finite`,
  `sum_aeval_pderiv_mul_deriv_eq_zero_of_support`, `const_of_deriv_support_subset_finite`.
- **Two-species (`N = 2`) algebraic elimination and ODE constancy**:
  `localMatrixA1Two`, `localMatrixA2Two`, `det_localMatrixA1Two`, `det_localMatrixA2Two`,
  `localMatrixA2Two_mulVec_deriv_eq_zero`, `det_localMatrixTwo_eq_zero_iff_of_diag_zero`,
  `det_localMatrixA1Two_sub_det_localMatrixA2Two`, `appendixBCubicPoly`,
  `appendixB_elimination_identity`, `natDegree_appendixBCubicPoly_le`, `appendixBCubicPoly_ne_zero`,
  `appendixB_denom_ne_zero_of_det_eq_zero`, `finite_localMatrixTwo_zeros`,
  `ncard_localMatrixTwo_zeros_le_three`, `counterexampleDiffTwo`, `counterexampleGammaTwo`,
  `infinite_positive_localMatrixTwo_zeros_counterexample`,
  `const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_two`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v2`):
  - Section 5.1 (lines 1035–1074: 1D local-limit PDE and steady-state matrix form
    $A_1 \mathbf{u}' = 0$ on lines 1039–1072).
  - Section 5.2 (lines 1077–1113: two-species matrices $A_1^{(2)}$ and $A_2^{(2)}$ on lines
    1082–1103 and zero-self-interaction root on lines 1108–1111).
  - Appendix B (lines 1603–1624: simultaneous determinant system on lines 1608–1613, linear
    elimination for $u_2$ on lines 1616–1618, and eliminated cubic in $u_1$ on lines 1621–1622).

## Formalization Notes

1. In Appendix B (`ems_giuntaetal.tex` line 1621 of `arXiv:2206.07398v2`), the quadratic term in
   the eliminated univariate cubic for $u_1$ is printed with $u_2^2$ instead of $u_1^2$; the
   repaired univariate cubic `appendixBCubicPoly` satisfies `appendixB_elimination_identity`.
2. Section 5.2 (lines 1033, 1104, 1112) and Appendix B (line 1623) assert for arbitrary parameters
   $D_i > 0$ and $\gamma_{ij}$ that $\{\det(A_1^{(2)}) = 0, \det(A_2^{(2)}) = 0\}$ has at most
   three solutions. When $\gamma_{12} = 0$ or $\gamma_{21} = 0$, `appendixBCubicPoly` can vanish
   identically: for $D = (1, 1)$ and symmetric $\gamma = \mathrm{diag}(-1, -1)$, every positive
   state $(1, s)$ with $s > 0$ solves both equations
   (`infinite_positive_localMatrixTwo_zeros_counterexample`). The sharp algebraic bound holds when
   $D_1, D_2, \gamma_{12}, \gamma_{21}$ are nonzero (`ncard_localMatrixTwo_zeros_le_three`), while
   differential constancy (`const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_two`) holds
   unconditionally for all $D_1 \neq 0$, $D_2 \neq 0$ and all $\gamma$.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07398

open Filter Topology Polynomial MvPolynomial
open scoped BigOperators Matrix

/-! ### 1. General `N`-Species Local-Limit Steady-State System and Constancy Engine -/

section GeneralSetup

/-- Local-limit first-order steady-state matrix $A_1(u)$ with entries
$(A_1(u))_{ij} = D_i \delta_{ij} + \gamma_{ij} u_i$. -/
def localSteadyStateMatrix {N : ℕ} (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then D i + γ i i * u i else γ i j * u i

/-- Definitional formula for `localSteadyStateMatrix`. -/
theorem localSteadyStateMatrix_def {N : ℕ} (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) :
    localSteadyStateMatrix D γ u =
      Matrix.of fun i j ↦ if i = j then D i + γ i i * u i else γ i j * u i := by rfl

@[simp, grind =]
theorem localSteadyStateMatrix_apply {N : ℕ} (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) (i j : Fin N) :
    localSteadyStateMatrix D γ u i j =
      if i = j then D i + γ i i * u i else γ i j * u i := by rfl

/-- Coordinate expansion of `localSteadyStateMatrix D γ v *ᵥ w`. -/
theorem localSteadyStateMatrix_mulVec_apply {N : ℕ} (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (v w : Fin N → ℝ) (i : Fin N) :
    (localSteadyStateMatrix D γ v *ᵥ w) i = D i * w i + v i * ∑ j : Fin N, γ i j * w j := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin N, localSteadyStateMatrix D γ v i j * w j =
      (if i = j then D i * w i else 0) + v i * (γ i j * w j) := fun j ↦ by
    rw [localSteadyStateMatrix_apply]; split_ifs with hij <;> [subst hij; skip] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; simp

/-- Spatial derivative of the local chemical potential
$D_i \ln(u_i(y)) + \sum_j \gamma_{ij} u_j(y)$ at a point where $u_i(x) \neq 0$. -/
theorem deriv_localPotential_eq {N : ℕ} (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    {u : ℝ → Fin N → ℝ} {x : ℝ} (hu : ∀ j, DifferentiableAt ℝ (fun y ↦ u y j) x)
    {i : Fin N} (hui : u x i ≠ 0) :
    deriv (fun y ↦ D i * Real.log (u y i) + ∑ j : Fin N, γ i j * u y j) x =
      D i / u x i * deriv (fun y ↦ u y i) x + ∑ j : Fin N, γ i j * deriv (fun y ↦ u y j) x := by
  have hlog : HasDerivAt (fun y ↦ D i * Real.log (u y i))
      (D i * (deriv (fun y ↦ u y i) x / u x i)) x :=
    ((hu i).hasDerivAt.log hui).const_mul (D i)
  have hsum : HasDerivAt (fun y ↦ ∑ j : Fin N, γ i j * u y j)
      (∑ j : Fin N, γ i j * deriv (fun y ↦ u y j) x) x :=
    HasDerivAt.fun_sum fun j _ ↦ (hu j).hasDerivAt.const_mul (γ i j)
  have hcomb : HasDerivAt (fun y ↦ D i * Real.log (u y i) + ∑ j : Fin N, γ i j * u y j)
      (D i * (deriv (fun y ↦ u y i) x / u x i) +
        ∑ j : Fin N, γ i j * deriv (fun y ↦ u y j) x) x := hlog.add hsum
  rw [hcomb.deriv]; ring

/-- Equivalence between vanishing potential derivative and the multiplied flux-free relation
$D_i u_i'(x) + u_i(x) \sum_j \gamma_{ij} u_j'(x) = 0$ when $u_i(x) \neq 0$. -/
theorem deriv_localPotential_eq_zero_iff {N : ℕ} (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    {u : ℝ → Fin N → ℝ} {x : ℝ} (hu : ∀ j, DifferentiableAt ℝ (fun y ↦ u y j) x)
    {i : Fin N} (hui : u x i ≠ 0) :
    deriv (fun y ↦ D i * Real.log (u y i) + ∑ j : Fin N, γ i j * u y j) x = 0 ↔
      D i * deriv (fun y ↦ u y i) x + u x i * ∑ j : Fin N, γ i j * deriv (fun y ↦ u y j) x = 0 := by
  rw [deriv_localPotential_eq D γ hu hui]
  constructor <;> intro h
  · field_simp [hui] at h; linarith
  · field_simp [hui]; linarith

/-- Equivalence between the componentwise first-order local steady-state equations and the
matrix-vector system $A_1(u(x)) u'(x) = 0$. -/
theorem localSteadyStateMatrix_mulVec_deriv_eq_zero_iff {N : ℕ} (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (u : ℝ → Fin N → ℝ) (x : ℝ) :
    (∀ i : Fin N, D i * deriv (fun y ↦ u y i) x +
        u x i * ∑ j : Fin N, γ i j * deriv (fun y ↦ u y j) x = 0) ↔
      localSteadyStateMatrix D γ (u x) *ᵥ (fun j ↦ deriv (fun y ↦ u y j) x) = 0 := by
  rw [funext_iff]
  exact forall_congr' fun i ↦ by rw [Pi.zero_apply, localSteadyStateMatrix_mulVec_apply]

/-- Full equivalence between the vanishing of all local chemical-potential derivatives and
the matrix-vector system $A_1(u(x)) u'(x) = 0$ on nonvanishing states. -/
theorem forall_deriv_localPotential_eq_zero_iff_mulVec_eq_zero {N : ℕ} (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) {u : ℝ → Fin N → ℝ} {x : ℝ}
    (hu : ∀ j, DifferentiableAt ℝ (fun y ↦ u y j) x) (hne : ∀ i, u x i ≠ 0) :
    (∀ i : Fin N, deriv (fun y ↦ D i * Real.log (u y i) + ∑ j : Fin N, γ i j * u y j) x = 0) ↔
      localSteadyStateMatrix D γ (u x) *ᵥ (fun j ↦ deriv (fun y ↦ u y j) x) = 0 :=
  (forall_congr' fun i ↦ deriv_localPotential_eq_zero_iff D γ hu (hne i)).trans
    (localSteadyStateMatrix_mulVec_deriv_eq_zero_iff D γ u x)

/-- If a square real matrix annihilates a vector `w`, then either `w = 0` or its determinant
vanishes. -/
theorem eq_zero_or_det_eq_zero_of_mulVec_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {w : Fin N → ℝ} (h : A *ᵥ w = 0) : w = 0 ∨ A.det = 0 := by
  by_cases hw : w = 0
  · exact Or.inl hw
  · exact Or.inr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, h⟩)

/-- Homogeneous linear dichotomy for `localSteadyStateMatrix`: if `A_1(v) w = 0`, then either
`w = 0` or `det(A_1(v)) = 0`. -/
theorem eq_zero_or_det_localSteadyStateMatrix_eq_zero {N : ℕ} (D : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) {v w : Fin N → ℝ}
    (h : localSteadyStateMatrix D γ v *ᵥ w = 0) :
    w = 0 ∨ (localSteadyStateMatrix D γ v).det = 0 :=
  eq_zero_or_det_eq_zero_of_mulVec_eq_zero h

/-- Chain rule for evaluating a multivariate polynomial along a curve `u : ℝ → Fin N → ℝ` within a
subset `I ⊆ ℝ`. -/
theorem hasDerivWithinAt_aeval_mvPolynomial {N : ℕ} {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (P : MvPolynomial (Fin N) R) {u : ℝ → Fin N → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : ∀ i, DifferentiableWithinAt ℝ (fun y ↦ u y i) I x) :
    HasDerivWithinAt (fun y ↦ MvPolynomial.aeval (u y) P)
      (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i P) *
        derivWithin (fun y ↦ u y i) I x) I x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i (MvPolynomial.C c)) *
        derivWithin (fun y ↦ u y i) I x) = 0 := by simp
    rw [h0]
    exact (hasDerivWithinAt_const x I (algebraMap R ℝ c)).congr (fun _ _ ↦ by simp) (by simp)
  | add p q hp hq =>
    have hsum : (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i (p + q)) *
          derivWithin (fun y ↦ u y i) I x) =
        (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i p) *
          derivWithin (fun y ↦ u y i) I x) +
        (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i q) *
          derivWithin (fun y ↦ u y i) I x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add, add_mul]
    rw [hsum]
    exact (hp.add hq).congr (fun _ _ ↦ by simp) (by simp)
  | mul_X p j hp =>
    have hmul := hp.mul (hu j).hasDerivWithinAt
    have hprod : (∑ i : Fin N,
        MvPolynomial.aeval (u x) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) *
          derivWithin (fun y ↦ u y i) I x) =
        (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i p) *
          derivWithin (fun y ↦ u y i) I x) * u x j +
        MvPolynomial.aeval (u x) p * derivWithin (fun y ↦ u y j) I x := by
      have hterm : ∀ i : Fin N,
          MvPolynomial.aeval (u x) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) *
            derivWithin (fun y ↦ u y i) I x =
          MvPolynomial.aeval (u x) (MvPolynomial.pderiv i p) *
            derivWithin (fun y ↦ u y i) I x * u x j +
          if j = i then MvPolynomial.aeval (u x) p * derivWithin (fun y ↦ u y i) I x else 0 := by
        intro i
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X]
        by_cases hij : j = i
        · subst hij; simp; ring
        · simp [MvPolynomial.pderiv_X_of_ne hij, hij]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; simp
    rw [hprod]
    exact hmul.congr (fun _ _ ↦ by simp) (by simp)

/-- Vanishing `derivWithin` relation along a curve on which a multivariate polynomial has zero
within-set derivative. -/
theorem sum_aeval_pderiv_mul_derivWithin_eq_zero {N : ℕ} {R : Type*} [CommSemiring R]
    [Algebra R ℝ] (P : MvPolynomial (Fin N) R) {u : ℝ → Fin N → ℝ} {I : Set ℝ} {x : ℝ}
    (hI : UniqueDiffWithinAt ℝ I x) (hu : ∀ i, DifferentiableWithinAt ℝ (fun y ↦ u y i) I x)
    (h0 : HasDerivWithinAt (fun y ↦ MvPolynomial.aeval (u y) P) 0 I x) :
    ∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i P) *
      derivWithin (fun y ↦ u y i) I x = 0 :=
  ((hasDerivWithinAt_aeval_mvPolynomial P hu).derivWithin hI).symm.trans (h0.derivWithin hI)

/-- Chain rule for evaluating a multivariate polynomial along a curve differentiable at `x`. -/
theorem hasDerivAt_aeval_mvPolynomial {N : ℕ} {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (P : MvPolynomial (Fin N) R) {u : ℝ → Fin N → ℝ} {x : ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x) :
    HasDerivAt (fun y ↦ MvPolynomial.aeval (u y) P)
      (∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i P) *
        deriv (fun y ↦ u y i) x) x := by
  rw [← hasDerivWithinAt_univ]
  simpa [derivWithin_univ] using
    hasDerivWithinAt_aeval_mvPolynomial P (I := Set.univ) fun i ↦ (hu i).differentiableWithinAt

/-- Orthogonal gradient relation $\sum_i (\partial_i P)(u(x)) u_i'(x) = 0$ whenever
`y ↦ aeval (u y) P` has derivative `0` at `x`. -/
theorem sum_aeval_pderiv_mul_deriv_eq_zero {N : ℕ} {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (P : MvPolynomial (Fin N) R) {u : ℝ → Fin N → ℝ} {x : ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x)
    (h0 : HasDerivAt (fun y ↦ MvPolynomial.aeval (u y) P) 0 x) :
    ∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i P) * deriv (fun y ↦ u y i) x = 0 :=
  (hasDerivAt_aeval_mvPolynomial P hu).unique h0

private lemma subsingleton_of_ordConnected_of_finite {S : Set ℝ} (hS : S.OrdConnected)
    (hfin : S.Finite) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  wlog hlt : a < b generalizing a b
  · exact this hb ha (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
  let T : Finset ℝ := (hfin.inter_of_left (Set.Ioi a)).toFinset
  have hbT : b ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨hb, hlt⟩
  let m : ℝ := T.min' ⟨b, hbT⟩
  obtain ⟨hmS, hma⟩ : m ∈ S ∧ a < m := (Set.Finite.mem_toFinset _).mp (T.min'_mem ⟨b, hbT⟩)
  have hmidS : (a + m) / 2 ∈ S := hS.out ha hmS ⟨by linarith, by linarith⟩
  have hmidT : (a + m) / 2 ∈ T :=
    (Set.Finite.mem_toFinset _).mpr ⟨hmidS, Set.mem_Ioi.mpr (by linarith)⟩
  have hle : m ≤ (a + m) / 2 := T.min'_le ((a + m) / 2) hmidT
  linarith

/-- Any continuous map from a preconnected subset of `ℝ` into `Fin N → ℝ` whose image lies inside
a finite set is constant on that subset. -/
theorem const_of_isPreconnected_of_image_subset_finite {N : ℕ} {I : Set ℝ}
    (hI : IsPreconnected I) {u : ℝ → Fin N → ℝ} (hu : ContinuousOn u I)
    {Z : Set (Fin N → ℝ)} (hZ : Z.Finite) (hsub : u '' I ⊆ Z) :
    ∀ x ∈ I, ∀ y ∈ I, u x = u y := by
  intro x hx y hy; ext i
  let g : ℝ → ℝ := fun t ↦ u t i
  have hg : ContinuousOn g I := (continuous_apply i).comp_continuousOn hu
  have hord : (g '' I).OrdConnected := isPreconnected_iff_ordConnected.mp (hI.image g hg)
  have hfin : (g '' I).Finite := (hZ.image fun v : Fin N → ℝ ↦ v i).subset <| by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨u t, hsub ⟨t, ht, rfl⟩, rfl⟩
  exact subsingleton_of_ordConnected_of_finite hord hfin ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma deriv_eq_zero_of_eq_zero_on_Ioo_right {g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hg₀ : DifferentiableAt ℝ g x₀) (hg : DifferentiableOn ℝ g (Set.Ioo x₀ (x₀ + δ)))
    (hzero : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv g x = 0) :
    deriv g x₀ = 0 := by
  have hmid : x₀ + δ / 2 ∈ Set.Ioo x₀ (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hconst : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), g x = g (x₀ + δ / 2) := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg hzero hx hmid
  have hev : g =ᶠ[𝓝[>] x₀] fun _ ↦ g (x₀ + δ / 2) :=
    eventually_of_mem (Ioo_mem_nhdsGT (by linarith)) hconst
  have ht1 : Tendsto g (𝓝[>] x₀) (𝓝 (g (x₀ + δ / 2))) := tendsto_const_nhds.congr' hev.symm
  have ht2 : Tendsto g (𝓝[>] x₀) (𝓝 (g x₀)) := hg₀.continuousAt.tendsto.mono_left inf_le_left
  have hval : g (x₀ + δ / 2) = g x₀ := tendsto_nhds_unique ht1 ht2
  have hev_ge : g =ᶠ[𝓝[≥] x₀] fun _ ↦ g x₀ := by
    filter_upwards [Ico_mem_nhdsGE (show x₀ < x₀ + δ by linarith)] with x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · rfl
    · exact (hconst x ⟨hgt, hx.2⟩).trans hval
  have hd_const : HasDerivWithinAt g 0 (Set.Ici x₀) x₀ :=
    (hasDerivWithinAt_const x₀ (Set.Ici x₀) (g x₀)).congr_of_eventuallyEq hev_ge rfl
  have hud : UniqueDiffWithinAt ℝ (Set.Ici x₀) x₀ := uniqueDiffOn_Ici x₀ x₀ le_rfl
  exact (hg₀.hasDerivAt.hasDerivWithinAt.derivWithin hud).symm.trans (hd_const.derivWithin hud)

/-- If a polynomial `P` vanishes at every point of `(a, b)` where `u'(x) ≠ 0`, then its directional
derivative $\sum_i (\partial_i P)(u(x)) u_i'(x)$ also vanishes wherever `u'(x) ≠ 0` on `(a, b)`. -/
theorem sum_aeval_pderiv_mul_deriv_eq_zero_of_support {N : ℕ} {R : Type*} [CommSemiring R]
    [Algebra R ℝ] (P : MvPolynomial (Fin N) R) {a b : ℝ} {u : ℝ → Fin N → ℝ}
    (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b))
    (hvan : ∀ x ∈ Set.Ioo a b,
      (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 → MvPolynomial.aeval (u x) P = 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) (hx_ne : (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0) :
    ∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i P) * deriv (fun y ↦ u y i) x =
      0 := by
  let f : ℝ → ℝ := fun y ↦ MvPolynomial.aeval (u y) P
  let f' : ℝ :=
    ∑ i : Fin N, MvPolynomial.aeval (u x) (MvPolynomial.pderiv i P) * deriv (fun y ↦ u y i) x
  have hu_at : ∀ y ∈ Set.Ioo a b, ∀ i, DifferentiableAt ℝ (fun z ↦ u z i) y := fun y hy i ↦
    (hu i).differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hf_deriv : HasDerivAt f f' x := hasDerivAt_aeval_mvPolynomial P (hu_at x hx)
  have hfx : f x = 0 := hvan x hx hx_ne
  by_contra hf'_ne
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds] at hf_deriv
  obtain ⟨δ₁, hδ₁, hball⟩ := hf_deriv (|f'| / 2) (half_pos (abs_pos.mpr hf'_ne))
  let δ : ℝ := min δ₁ (b - x)
  have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr hx.2)
  have hsub_ab : Set.Ioo x (x + δ) ⊆ Set.Ioo a b := fun y hy ↦
    ⟨hx.1.trans hy.1, by linarith [hy.2, min_le_right δ₁ (b - x)]⟩
  have hf_nz : ∀ y ∈ Set.Ioo x (x + δ), f y ≠ 0 := by
    intro y hy hfy
    have hy_pos : 0 < y - x := sub_pos.mpr hy.1
    have hydist : dist y x < δ₁ := by
      rw [Real.dist_eq, abs_of_pos hy_pos]
      linarith [hy.2, min_le_left δ₁ (b - x)]
    have hb := hball hydist
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, hfy, hfx, sub_zero,
      smul_eq_mul, zero_sub, abs_neg, abs_mul, abs_inv, abs_of_pos hy_pos] at hb
    rw [abs_of_pos hy_pos, abs_of_nonneg (abs_nonneg _), abs_mul, abs_of_pos hy_pos,
      inv_mul_cancel_left₀ hy_pos.ne'] at hb
    linarith [abs_nonneg f']
  apply hx_ne; ext i
  refine deriv_eq_zero_of_eq_zero_on_Ioo_right hδ (hu_at x hx i) ((hu i).mono hsub_ab) fun y hy ↦ ?_
  have hv0 : (fun j ↦ deriv (fun z ↦ u z j) y) = 0 := by
    by_contra hv_ne; exact hf_nz y hy (hvan y (hsub_ab hy) hv_ne)
  exact congr_fun hv0 i

/-- If `u : ℝ → Fin N → ℝ` is coordinatewise differentiable on `(a, b)` and every point where
`u'(x) ≠ 0` maps into a fixed finite set `Z`, then `u` is constant on `(a, b)`. -/
theorem const_of_deriv_support_subset_finite {N : ℕ} {a b : ℝ} {u : ℝ → Fin N → ℝ}
    (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b)) {Z : Set (Fin N → ℝ)}
    (hZ : Z.Finite) (hsub : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 → u x ∈ Z) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, u x = u y := by
  have hderiv0 : ∀ x₀ ∈ Set.Ioo a b, ∀ j : Fin N, deriv (fun y ↦ u y j) x₀ = 0 := by
    intro x₀ hx₀
    by_contra! hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hx₀_ne : (fun i ↦ deriv (fun y ↦ u y i) x₀) ≠ 0 := fun h0 ↦ hj₀ (congr_fun h0 j₀)
    let z : Fin N → ℝ := u x₀
    have hu_cont : ContinuousAt u x₀ := continuousAt_pi.mpr fun i ↦
      ((hu i).differentiableAt (isOpen_Ioo.mem_nhds hx₀)).continuousAt
    have hopen : IsOpen ((Z \ {z})ᶜ : Set (Fin N → ℝ)) := hZ.sdiff.isClosed.isOpen_compl
    have hz_mem : u x₀ ∈ ((Z \ {z})ᶜ : Set (Fin N → ℝ)) := fun ⟨_, hne⟩ ↦ hne rfl
    obtain ⟨δ₁, hδ₁, hball⟩ :=
      Metric.mem_nhds_iff.mp (hu_cont.preimage_mem_nhds (hopen.mem_nhds hz_mem))
    let r : ℝ := min δ₁ (min (x₀ - a) (b - x₀))
    have hr : 0 < r := lt_min hδ₁ (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
    have hI_sub : Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo a b := fun y hy ↦
      ⟨by linarith [hy.1, min_le_right δ₁ (min (x₀ - a) (b - x₀)), min_le_left (x₀ - a) (b - x₀)],
       by linarith [hy.2, min_le_right δ₁ (min (x₀ - a) (b - x₀)), min_le_right (x₀ - a) (b - x₀)]⟩
    let P : MvPolynomial (Fin N) ℝ := MvPolynomial.X j₀ - MvPolynomial.C (z j₀)
    have hvan : ∀ y ∈ Set.Ioo (x₀ - r) (x₀ + r),
        (fun i ↦ deriv (fun w ↦ u w i) y) ≠ 0 → MvPolynomial.aeval (u y) P = 0 := by
      intro y hy hy_ne
      have hy_ball : y ∈ Metric.ball x₀ δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, min_le_left δ₁ (min (x₀ - a) (b - x₀))],
          by linarith [hy.2, min_le_left δ₁ (min (x₀ - a) (b - x₀))]⟩
      have hyz : u y = z := by
        by_contra hne; exact hball hy_ball ⟨hsub y (hI_sub hy) hy_ne, hne⟩
      simp [P, hyz]
    have hsum := sum_aeval_pderiv_mul_deriv_eq_zero_of_support P
      (fun i ↦ (hu i).mono hI_sub) hvan ⟨by linarith, by linarith⟩ hx₀_ne
    have hpderiv : (∑ i : Fin N,
        MvPolynomial.aeval (u x₀) (MvPolynomial.pderiv i P) * deriv (fun y ↦ u y i) x₀) =
        deriv (fun y ↦ u y j₀) x₀ := by
      have hterm : ∀ i : Fin N,
          MvPolynomial.aeval (u x₀) (MvPolynomial.pderiv i P) * deriv (fun y ↦ u y i) x₀ =
          if j₀ = i then deriv (fun y ↦ u y i) x₀ else 0 := fun i ↦ by
        dsimp [P]; rw [map_sub, MvPolynomial.pderiv_C, sub_zero]
        by_cases hij : j₀ = i
        · subst hij; simp
        · simp [MvPolynomial.pderiv_X_of_ne hij, hij]
      simp_rw [hterm]; simp
    exact hj₀ (hpderiv ▸ hsum)
  intro x hx y hy; ext i
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (hu i) (fun z hz ↦ hderiv0 z hz i)
    hx hy

end GeneralSetup

/-! ### 2. Two-Species (`N = 2`) Elimination, Counterexample, and Unconditional Constancy -/

section TwoSpecies

/-- First two-species local-limit matrix $A_1^{(2)}(u)$. -/
def localMatrixA1Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  localSteadyStateMatrix D γ u

/-- Definitional formula for `localMatrixA1Two`. -/
theorem localMatrixA1Two_def (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    localMatrixA1Two D γ u = localSteadyStateMatrix D γ u := by rfl

@[simp, grind =]
theorem localMatrixA1Two_apply (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) (i j : Fin 2) :
    localMatrixA1Two D γ u i j = if i = j then D i + γ i i * u i else γ i j * u i := by rfl

/-- Second two-species local-limit matrix $A_2^{(2)}(u)$ obtained by pairing the differentiated
determinant of $A_1^{(2)}(u)$ with the first row of $A_1^{(2)}(u)$. -/
def localMatrixA2Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then γ 0 0 * (D 1 + γ 1 1 * u 1) - γ 0 1 * γ 1 0 * u 1
      else γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0
    else if j = 0 then D 0 + γ 0 0 * u 0 else γ 0 1 * u 0

/-- Definitional formula for `localMatrixA2Two`. -/
theorem localMatrixA2Two_def (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    localMatrixA2Two D γ u = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then γ 0 0 * (D 1 + γ 1 1 * u 1) - γ 0 1 * γ 1 0 * u 1
        else γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0
      else if j = 0 then D 0 + γ 0 0 * u 0 else γ 0 1 * u 0 := by rfl

@[simp, grind =]
theorem localMatrixA2Two_apply (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) (i j : Fin 2) :
    localMatrixA2Two D γ u i j =
      if i = 0 then
        if j = 0 then γ 0 0 * (D 1 + γ 1 1 * u 1) - γ 0 1 * γ 1 0 * u 1
        else γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0
      else if j = 0 then D 0 + γ 0 0 * u 0 else γ 0 1 * u 0 := by rfl

/-- Explicit determinant formula for `localMatrixA1Two`. -/
theorem det_localMatrixA1Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    (localMatrixA1Two D γ u).det =
      (D 0 + γ 0 0 * u 0) * (D 1 + γ 1 1 * u 1) - γ 0 1 * γ 1 0 * u 0 * u 1 := by
  rw [Matrix.det_fin_two]; simp [localMatrixA1Two_apply]; ring

/-- Explicit determinant formula for `localMatrixA2Two`. -/
theorem det_localMatrixA2Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    (localMatrixA2Two D γ u).det =
      γ 0 1 * u 0 * (γ 0 0 * (D 1 + γ 1 1 * u 1) - γ 0 1 * γ 1 0 * u 1) -
        (γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0) * (D 0 + γ 0 0 * u 0) := by
  rw [Matrix.det_fin_two]; simp [localMatrixA2Two_apply]; ring

private def detPolyA1Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.C (D 0) + MvPolynomial.C (γ 0 0) * MvPolynomial.X 0) *
      (MvPolynomial.C (D 1) + MvPolynomial.C (γ 1 1) * MvPolynomial.X 1) -
    MvPolynomial.C (γ 0 1 * γ 1 0) * MvPolynomial.X 0 * MvPolynomial.X 1

private lemma aeval_detPolyA1Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    MvPolynomial.aeval u (detPolyA1Two D γ) = (localMatrixA1Two D γ u).det := by
  simp [detPolyA1Two, det_localMatrixA1Two]

private lemma aeval_pderiv_zero_detPolyA1Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) :
    MvPolynomial.aeval u (MvPolynomial.pderiv 0 (detPolyA1Two D γ)) =
      localMatrixA2Two D γ u 0 0 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp [detPolyA1Two, MvPolynomial.pderiv_X_of_ne hne]; ring

private lemma aeval_pderiv_one_detPolyA1Two (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) :
    MvPolynomial.aeval u (MvPolynomial.pderiv 1 (detPolyA1Two D γ)) =
      localMatrixA2Two D γ u 0 1 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp [detPolyA1Two, MvPolynomial.pderiv_X_of_ne hne]; ring

/-- Differentiating `det(A_1^{(2)}(u(x))) = 0` along a differentiable solution of
`A_1^{(2)}(u(x)) u'(x) = 0` on `(a, b)` yields `A_2^{(2)}(u(x)) u'(x) = 0`. -/
theorem localMatrixA2Two_mulVec_deriv_eq_zero (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    {a b : ℝ} {u : ℝ → Fin 2 → ℝ} (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b))
    (hA1 : ∀ x ∈ Set.Ioo a b,
      localMatrixA1Two D γ (u x) *ᵥ (fun i ↦ deriv (fun y ↦ u y i) x) = 0)
    (hdet : ∀ x ∈ Set.Ioo a b, (localMatrixA1Two D γ (u x)).det = 0) :
    ∀ x ∈ Set.Ioo a b, localMatrixA2Two D γ (u x) *ᵥ (fun i ↦ deriv (fun y ↦ u y i) x) = 0 := by
  intro x hx
  have hu_at : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x := fun i ↦
    (hu i).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hev : (fun y ↦ MvPolynomial.aeval (u y) (detPolyA1Two D γ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; rw [aeval_detPolyA1Two, hdet y hy]
  have hd0 := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  have hrow0 := sum_aeval_pderiv_mul_deriv_eq_zero (detPolyA1Two D γ) hu_at hd0
  rw [Fin.sum_univ_two, aeval_pderiv_zero_detPolyA1Two, aeval_pderiv_one_detPolyA1Two] at hrow0
  have hrow1 := congr_fun (hA1 x hx) 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow1
  ext i; fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hrow0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, localMatrixA2Two_apply,
      localMatrixA1Two_apply] using hrow1

/-- Unique common solution $u = (D_2 / \gamma_{21}, D_1 / \gamma_{12})$ of
$\{\det(A_1^{(2)}) = 0, \det(A_2^{(2)}) = 0\}$ when $\gamma_{11} = \gamma_{22} = 0$ and
$D_1, D_2, \gamma_{12}, \gamma_{21}$ are nonzero. -/
theorem det_localMatrixTwo_eq_zero_iff_of_diag_zero {D : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0)
    (hγ01 : γ 0 1 ≠ 0) (hγ10 : γ 1 0 ≠ 0) (hγ00 : γ 0 0 = 0) (hγ11 : γ 1 1 = 0) (u : Fin 2 → ℝ) :
    (localMatrixA1Two D γ u).det = 0 ∧ (localMatrixA2Two D γ u).det = 0 ↔
      u = ![D 1 / γ 1 0, D 0 / γ 0 1] := by
  rw [det_localMatrixA1Two, det_localMatrixA2Two, hγ00, hγ11]
  constructor
  · rintro ⟨h1, h2⟩
    have hu0_ne : u 0 ≠ 0 := fun hu0 ↦ by rw [hu0] at h1; exact mul_ne_zero hD0 hD1 (by linarith)
    have hfac2 : γ 0 1 * γ 1 0 * u 0 * (D 0 - γ 0 1 * u 1) = 0 := by linarith
    have hu1_eq : u 1 = D 0 / γ 0 1 := by
      have hsub := (mul_eq_zero.mp hfac2).resolve_left (mul_ne_zero (mul_ne_zero hγ01 hγ10) hu0_ne)
      rw [eq_div_iff hγ01]; linarith
    have hu0_eq : u 0 = D 1 / γ 1 0 := by
      rw [hu1_eq] at h1
      simp only [zero_mul, add_zero] at h1
      field_simp [hγ01] at h1
      have hsub := (mul_eq_zero.mp h1).resolve_left hD0
      rw [eq_div_iff hγ10]; linarith
    ext i; fin_cases i <;> [exact hu0_eq; exact hu1_eq]
  · rintro rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> field_simp [hγ01, hγ10] <;> ring

/-- Exact subtraction identity for $\det(A_1^{(2)}(u)) - \det(A_2^{(2)}(u))$, linear in $u_2$. -/
theorem det_localMatrixA1Two_sub_det_localMatrixA2Two (D : Fin 2 → ℝ)
    (γ : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    (localMatrixA1Two D γ u).det - (localMatrixA2Two D γ u).det =
      γ 0 0 * D 1 * u 0 - γ 0 0 * γ 0 1 * D 1 * u 0 - γ 0 1 * γ 1 0 * D 0 * u 0 +
        γ 1 1 * (D 0 + γ 0 0 * u 0) ^ 2 + D 0 * D 1 - γ 0 0 * γ 0 1 * γ 1 0 * u 0 ^ 2 +
        u 1 * (γ 1 1 * D 0 + (γ 0 1 - 1) * (γ 0 1 * γ 1 0 - γ 0 0 * γ 1 1) * u 0) := by
  rw [det_localMatrixA1Two, det_localMatrixA2Two]; ring

/-- Univariate elimination polynomial of degree at most `3` satisfied by $u_1$ at every common
root of $\det(A_1^{(2)}(u)) = 0$ and $\det(A_2^{(2)}(u)) = 0$. -/
def appendixBCubicPoly (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) : Polynomial ℝ :=
  Polynomial.C (γ 1 1 ^ 2 * D 0 ^ 3) -
    Polynomial.C (D 0 * (γ 1 0 * γ 0 1 ^ 2 * D 1 +
      γ 1 1 * (2 * γ 0 1 * γ 1 0 - 3 * γ 0 0 * γ 1 1) * D 0)) * Polynomial.X +
    Polynomial.C (D 0 * (γ 0 1 * γ 1 0 - 3 * γ 0 0 * γ 1 1) *
      (γ 0 1 * γ 1 0 - γ 0 0 * γ 1 1)) * Polynomial.X ^ 2 +
    Polynomial.C (γ 0 0 * (γ 0 1 * γ 1 0 - γ 0 0 * γ 1 1) ^ 2) * Polynomial.X ^ 3

/-- Definitional formula for `appendixBCubicPoly`. -/
theorem appendixBCubicPoly_def (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) :
    appendixBCubicPoly D γ =
      Polynomial.C (γ 1 1 ^ 2 * D 0 ^ 3) -
        Polynomial.C (D 0 * (γ 1 0 * γ 0 1 ^ 2 * D 1 +
          γ 1 1 * (2 * γ 0 1 * γ 1 0 - 3 * γ 0 0 * γ 1 1) * D 0)) * Polynomial.X +
        Polynomial.C (D 0 * (γ 0 1 * γ 1 0 - 3 * γ 0 0 * γ 1 1) *
          (γ 0 1 * γ 1 0 - γ 0 0 * γ 1 1)) * Polynomial.X ^ 2 +
        Polynomial.C (γ 0 0 * (γ 0 1 * γ 1 0 - γ 0 0 * γ 1 1) ^ 2) * Polynomial.X ^ 3 := by rfl

/-- Exact polynomial elimination identity expressing `-(appendixBCubicPoly D γ).eval (u 0)` as a
combination of `(localMatrixA2Two D γ u).det` and `(localMatrixA1Two D γ u).det`. -/
theorem appendixB_elimination_identity (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℝ) :
    (γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0) * (localMatrixA2Two D γ u).det -
      γ 0 1 * u 0 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * (localMatrixA1Two D γ u).det =
      -(appendixBCubicPoly D γ).eval (u 0) := by
  rw [det_localMatrixA1Two, det_localMatrixA2Two, appendixBCubicPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- The degree of `appendixBCubicPoly D γ` is at most `3`. -/
theorem natDegree_appendixBCubicPoly_le (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) :
    (appendixBCubicPoly D γ).natDegree ≤ 3 := by
  rw [appendixBCubicPoly_def]; compute_degree!

/-- Under nonzero diffusion and nonzero cross-interaction coefficients, `appendixBCubicPoly D γ`
is a nonzero polynomial. -/
theorem appendixBCubicPoly_ne_zero {D : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0) (hγ01 : γ 0 1 ≠ 0) (hγ10 : γ 1 0 ≠ 0) :
    appendixBCubicPoly D γ ≠ 0 := by
  by_cases hγ11 : γ 1 1 = 0
  · intro hzero
    have hc1 : (appendixBCubicPoly D γ).derivative.eval 0 = 0 := by rw [hzero]; simp
    rw [appendixBCubicPoly_def, hγ11] at hc1
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X, derivative_X_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero, Polynomial.eval_one] at hc1
    norm_num at hc1
    rcases hc1 with h | (h | h) | h <;> contradiction
  · intro hzero
    have hc0 : (appendixBCubicPoly D γ).eval 0 = 0 := by rw [hzero]; simp
    rw [appendixBCubicPoly_def] at hc0
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hc0
    exact mul_ne_zero (pow_ne_zero 2 hγ11) (pow_ne_zero 3 hD0) (by linarith)

/-- On every solution of `(localMatrixA1Two D γ u).det = 0` with nonzero diffusion and
cross-interaction coefficients, the linear coefficient of `u 1` in `(localMatrixA1Two D γ u).det`
is nonzero. -/
theorem appendixB_denom_ne_zero_of_det_eq_zero {D : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0) (hγ01 : γ 0 1 ≠ 0) (hγ10 : γ 1 0 ≠ 0)
    {u : Fin 2 → ℝ} (hdet1 : (localMatrixA1Two D γ u).det = 0) :
    γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0 ≠ 0 := by
  intro hden
  rw [det_localMatrixA1Two D γ u] at hdet1
  have hlin : (D 0 + γ 0 0 * u 0) * D 1 +
      u 1 * (γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0) = 0 := by linarith
  rw [hden, mul_zero, add_zero] at hlin
  have h0 : D 0 + γ 0 0 * u 0 = 0 := (mul_eq_zero.mp hlin).resolve_right hD1
  rw [h0, mul_zero, zero_sub, neg_eq_zero] at hden
  have hu0 : u 0 = 0 := (mul_eq_zero.mp hden).resolve_left (mul_ne_zero hγ01 hγ10)
  rw [hu0, mul_zero, add_zero] at h0
  exact hD0 h0

/-- Under nonzero diffusion and cross-interaction coefficients, the simultaneous determinant
system $\{\det(A_1^{(2)}(u)) = 0, \det(A_2^{(2)}(u)) = 0\}$ has finitely many solutions, and in
fact at most `3` solutions. -/
theorem finite_and_ncard_le_three_localMatrixTwo_zeros {D : Fin 2 → ℝ}
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0)
    (hγ01 : γ 0 1 ≠ 0) (hγ10 : γ 1 0 ≠ 0) :
    let S := {u : Fin 2 → ℝ | (localMatrixA1Two D γ u).det = 0 ∧
      (localMatrixA2Two D γ u).det = 0}
    S.Finite ∧ S.ncard ≤ 3 := by
  classical
  intro S
  let P := appendixBCubicPoly D γ
  have hP0 : P ≠ 0 := appendixBCubicPoly_ne_zero hD0 hD1 hγ01 hγ10
  let R : Finset ℝ := P.roots.toFinset
  have hmemR : ∀ u : S, u.1 0 ∈ R := by
    rintro ⟨u, hu1, hu2⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    have helim := appendixB_elimination_identity D γ u
    rw [hu1, hu2, mul_zero, mul_zero, sub_zero, eq_comm, neg_eq_zero] at helim
    exact helim
  let proj : S → R := fun u ↦ ⟨u.1 0, hmemR u⟩
  have hinj : Function.Injective proj := by
    rintro ⟨u, hu1, _⟩ ⟨v, hv1, _⟩ hp
    have hu0 : u 0 = v 0 := congr_arg Subtype.val hp
    have hden := appendixB_denom_ne_zero_of_det_eq_zero hD0 hD1 hγ01 hγ10 hu1
    rw [det_localMatrixA1Two] at hu1 hv1
    rw [← hu0] at hv1
    have hdiff : (u 1 - v 1) * (γ 1 1 * (D 0 + γ 0 0 * u 0) - γ 0 1 * γ 1 0 * u 0) = 0 := by
      linarith
    have hu1_eq : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden)
    apply Subtype.ext; ext i; fin_cases i <;> [exact hu0; exact hu1_eq]
  have : Finite S := Finite.of_injective proj hinj
  refine ⟨Set.toFinite S, ?_⟩
  rw [← Nat.card_coe_set_eq]
  calc Nat.card S
      ≤ Nat.card R := Nat.card_le_card_of_injective proj hinj
    _ = R.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe R)
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 3 := natDegree_appendixBCubicPoly_le D γ

/-- Finiteness of the common zero locus of `localMatrixA1Two` and `localMatrixA2Two` when
`D 0 ≠ 0`, `D 1 ≠ 0`, `γ 0 1 ≠ 0`, and `γ 1 0 ≠ 0`. -/
theorem finite_localMatrixTwo_zeros {D : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0) (hγ01 : γ 0 1 ≠ 0) (hγ10 : γ 1 0 ≠ 0) :
    {u : Fin 2 → ℝ | (localMatrixA1Two D γ u).det = 0 ∧
      (localMatrixA2Two D γ u).det = 0}.Finite :=
  (finite_and_ncard_le_three_localMatrixTwo_zeros hD0 hD1 hγ01 hγ10).1

/-- Sharp upper bound of `3` on the number of common roots of `(localMatrixA1Two D γ u).det = 0`
and `(localMatrixA2Two D γ u).det = 0` when `D 0 ≠ 0`, `D 1 ≠ 0`, `γ 0 1 ≠ 0`, and `γ 1 0 ≠ 0`. -/
theorem ncard_localMatrixTwo_zeros_le_three {D : Fin 2 → ℝ} {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0) (hγ01 : γ 0 1 ≠ 0) (hγ10 : γ 1 0 ≠ 0) :
    {u : Fin 2 → ℝ | (localMatrixA1Two D γ u).det = 0 ∧
      (localMatrixA2Two D γ u).det = 0}.ncard ≤ 3 :=
  (finite_and_ncard_le_three_localMatrixTwo_zeros hD0 hD1 hγ01 hγ10).2

/-- Strictly positive diffusion vector $D = (1, 1)$ for the decoupled self-attraction
counterexample to unconditional algebraic finiteness. -/
def counterexampleDiffTwo : Fin 2 → ℝ := ![1, 1]

/-- Definitional formula for `counterexampleDiffTwo`. -/
theorem counterexampleDiffTwo_def : counterexampleDiffTwo = ![1, 1] := by rfl

/-- Symmetric decoupled self-attraction matrix $\gamma = \mathrm{diag}(-1, -1)$ with
$\gamma_{12} = \gamma_{21} = 0$. -/
def counterexampleGammaTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else 0

/-- Definitional formula for `counterexampleGammaTwo`. -/
theorem counterexampleGammaTwo_def :
    counterexampleGammaTwo = Matrix.of fun i j ↦ if i = j then -1 else 0 := by rfl

/-- Counterexample showing that when $\gamma_{12} = \gamma_{21} = 0$, even with strictly positive
diffusions $D_i > 0$ and symmetric $\gamma$, the set of strictly positive solutions $u_i > 0$ to
$\{\det(A_1^{(2)}(u)) = 0, \det(A_2^{(2)}(u)) = 0\}$ can be infinite. -/
theorem infinite_positive_localMatrixTwo_zeros_counterexample :
    (∀ i, 0 < counterexampleDiffTwo i) ∧ counterexampleGammaTwo.IsSymm ∧
    {u : Fin 2 → ℝ | (∀ i, 0 < u i) ∧
      (localMatrixA1Two counterexampleDiffTwo counterexampleGammaTwo u).det = 0 ∧
      (localMatrixA2Two counterexampleDiffTwo counterexampleGammaTwo u).det = 0}.Infinite := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [counterexampleDiffTwo],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleGammaTwo], ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (![1, (n : ℝ) + 1] : Fin 2 → ℝ))
    (fun m n hmn ↦ by simpa using congr_fun hmn 1) (fun n ↦ ?_)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · norm_num
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity
  · rw [det_localMatrixA1Two]; simp [counterexampleDiffTwo, counterexampleGammaTwo]
  · rw [det_localMatrixA2Two]; simp [counterexampleDiffTwo, counterexampleGammaTwo]

private lemma deriv_eq_zero_of_affine_mul_deriv_eq_zero {c₀ c₁ a b : ℝ} (hc₀ : c₀ ≠ 0)
    {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Set.Ioo a b))
    (heq : ∀ x ∈ Set.Ioo a b, (c₀ + c₁ * g x) * deriv g x = 0) :
    ∀ x ∈ Set.Ioo a b, deriv g x = 0 := by
  let Z : Set (Fin 1 → ℝ) := if c₁ = 0 then ∅ else {fun _ ↦ -c₀ / c₁}
  have hZ : Z.Finite := by dsimp [Z]; split_ifs <;> simp
  have hconst := const_of_deriv_support_subset_finite (N := 1) (u := fun y _ ↦ g y)
    (fun _ ↦ hg) hZ fun x hx hne ↦ by
      have hgx_ne : deriv g x ≠ 0 := fun h0 ↦ hne (funext fun _ ↦ h0)
      have hlin : c₀ + c₁ * g x = 0 := (mul_eq_zero.mp (heq x hx)).resolve_right hgx_ne
      dsimp [Z]; split_ifs with hc₁
      · rw [hc₁, zero_mul, add_zero] at hlin; exact hc₀ hlin
      · rw [Set.mem_singleton_iff]; ext _; rw [eq_div_iff hc₁]; linarith
  intro x hx
  have hev : g =ᶠ[𝓝 x] fun _ ↦ g x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact congr_fun (hconst y hy x hx) 0
  exact ((hasDerivAt_const x (g x)).congr_of_eventuallyEq hev).deriv

/-- **Unconditional two-species local-limit constancy theorem**: for arbitrary nonzero diffusion
coefficients `D 0 ≠ 0`, `D 1 ≠ 0` and arbitrary interaction matrix `γ`, every differentiable
solution `u : ℝ → Fin 2 → ℝ` of `localSteadyStateMatrix D γ (u x) *ᵥ u'(x) = 0` on `(a, b)` is
constant on `(a, b)`. -/
theorem const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_two {D : Fin 2 → ℝ}
    (hD0 : D 0 ≠ 0) (hD1 : D 1 ≠ 0) (γ : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ}
    {u : ℝ → Fin 2 → ℝ} (hu : ∀ i, DifferentiableOn ℝ (fun y ↦ u y i) (Set.Ioo a b))
    (hode : ∀ x ∈ Set.Ioo a b,
      localSteadyStateMatrix D γ (u x) *ᵥ (fun i ↦ deriv (fun y ↦ u y i) x) = 0) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, u x = u y := by
  by_cases hγ01 : γ 0 1 = 0
  · have hd0 := deriv_eq_zero_of_affine_mul_deriv_eq_zero hD0 (hu 0) fun x hx ↦ by
      have h0 := congr_fun (hode x hx) 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      simpa [localSteadyStateMatrix_apply, hγ01] using h0
    have hd1 := deriv_eq_zero_of_affine_mul_deriv_eq_zero hD1 (hu 1) fun x hx ↦ by
      have h1 := congr_fun (hode x hx) 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
      simpa [localSteadyStateMatrix_apply, hd0 x hx] using h1
    intro x hx y hy; ext i; fin_cases i
    · exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (hu 0) hd0 hx hy
    · exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (hu 1) hd1 hx hy
  · by_cases hγ10 : γ 1 0 = 0
    · have hd1 := deriv_eq_zero_of_affine_mul_deriv_eq_zero hD1 (hu 1) fun x hx ↦ by
        have h1 := congr_fun (hode x hx) 1
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
        simpa [localSteadyStateMatrix_apply, hγ10] using h1
      have hd0 := deriv_eq_zero_of_affine_mul_deriv_eq_zero hD0 (hu 0) fun x hx ↦ by
        have h0 := congr_fun (hode x hx) 0
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
        simpa [localSteadyStateMatrix_apply, hd1 x hx] using h0
      intro x hx y hy; ext i; fin_cases i
      · exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (hu 0) hd0 hx hy
      · exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (hu 1) hd1 hx hy
    · have hvan1 : ∀ x ∈ Set.Ioo a b, (fun i ↦ deriv (fun y ↦ u y i) x) ≠ 0 →
          MvPolynomial.aeval (u x) (detPolyA1Two D γ) = 0 := fun x hx hne ↦ by
        rw [aeval_detPolyA1Two]
        exact (eq_zero_or_det_localSteadyStateMatrix_eq_zero D γ (hode x hx)).resolve_left hne
      refine const_of_deriv_support_subset_finite hu
        (finite_localMatrixTwo_zeros hD0 hD1 hγ01 hγ10) fun x hx hne ↦ ?_
      have hd1 : (localMatrixA1Two D γ (u x)).det = 0 := by
        rw [← aeval_detPolyA1Two]; exact hvan1 x hx hne
      have hsum := sum_aeval_pderiv_mul_deriv_eq_zero_of_support (detPolyA1Two D γ) hu hvan1 hx hne
      rw [Fin.sum_univ_two, aeval_pderiv_zero_detPolyA1Two, aeval_pderiv_one_detPolyA1Two] at hsum
      have hrow1 := congr_fun (hode x hx) 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow1
      have hA2 : localMatrixA2Two D γ (u x) *ᵥ (fun i ↦ deriv (fun y ↦ u y i) x) = 0 := by
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, localMatrixA2Two_apply,
            localMatrixA1Two_apply] using hrow1
      exact ⟨hd1, (eq_zero_or_det_eq_zero_of_mulVec_eq_zero hA2).resolve_left hne⟩

end TwoSpecies

end Papers.arxiv_2206_07398

end
