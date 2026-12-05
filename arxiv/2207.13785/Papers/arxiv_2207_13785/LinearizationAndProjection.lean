module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Budzinski, Tung T. Nguyen,
Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, and Lyle E. Muller,
"Analytical prediction of specific spatiotemporal patterns in nonlinear oscillator networks with
distance-dependent time delays", arXiv:2207.13785 (v1), https://arxiv.org/abs/2207.13785
(DOI: 10.1103/PhysRevResearch.5.013159). Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13785.DelayOperator
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Matrix-Exponential Linearization, Modulus-Ratio Phase Law, and Unit-Modulus Iteration

This module formalizes the explicit matrix-exponential solution
$x(t) = e^{\mathrm{i}\omega_0 t} e^{t W} x_0$ of the complexified delay-operator Kuramoto system,
uniqueness and existence for the linear Cauchy problem, the exact modulus-ratio phase velocity law
for $\frac{d}{dt}\arg(x_i(t))$ and its coincidence with the nonlinear phase-lag Kuramoto vector
field at equal moduli, the elementwise unit-modulus projection $\Lambda$ and discrete iterative
propagation map, and a non-degenerate two-node benchmark witness.

## Main declarations

- `complexKuramotoGenSol`, `complexKuramotoGenSol_zero`, `complexKuramotoGenSol_add`,
  `hasDerivAt_complexKuramotoGenSol`, `isComplexKuramotoGenSol_iff`: matrix-exponential flow
  $t \mapsto e^{t G} x_0$, semigroup property, and Cauchy-problem characterization.
- `complexKuramotoLinearSol`, `complexKuramotoLinearSol_zero`, `complexKuramotoLinearSol_add`,
  `complexKuramotoLinearSol_eq_complexKuramotoGenSol`, `isLinearComplexKuramotoSol_iff`:
  explicit factored solution $x(t) = e^{\mathrm{i}\omega_0 t} e^{t W} x_0$ for homogeneous
  natural frequency $\omega_0$ and Cauchy-problem equivalence.
- `unitModulusProj`, `norm_unitModulusProj_apply_of_ne_zero`, `unitModulusProj_apply_eq_zero_iff`,
  `arg_unitModulusProj_apply`, `unitModulusProj_idem`, `unitModulusProj_pos_smul`: elementwise
  unit-modulus projection operator $\Lambda$, argument preservation, idempotence, and positive
  scalar invariance.
- `im_deriv_div_complexKuramoto_eq`, `hasDerivAt_arg_of_hasDerivAt`,
  `hasDerivAt_arg_complexKuramoto`, `hasDerivAt_arg_complexKuramoto_of_equal_norm`: exact
  logarithmic phase velocity law with modulus ratios $\|x_j(t)\| / \|x_i(t)\|$ and exact match
  with `phaseLagKuramotoRHS` at equal or unit moduli.
- `complexKuramotoStep`, `complexKuramotoIter`, `complexKuramotoIter_zero`,
  `complexKuramotoIter_succ`, `arg_complexKuramotoStep_apply`,
  `norm_complexKuramotoStep_apply_of_ne_zero`: discrete-step iterative procedure
  $x(t + \varsigma) = \Lambda[e^{\mathrm{i}\omega_0 \varsigma} e^{\varsigma W} x(t)]$ and
  argument-evolution invariance under $\Lambda$.
- `twoNode_complexKuramoto_exact_phase_velocity`: non-degenerate two-node benchmark verifying
  joint hypothesis satisfiability and exact initial phase-velocity agreement.

## Source correspondence

Corresponds to Section II and Appendix A of
`arXiv:2207.13785v1`:
-  (Eq. (3) and Eq. (15)): `complexKuramotoGenSol`,
  `complexKuramotoLinearSol`, `complexKuramotoLinearSol_eq_complexKuramotoGenSol`,
  `isComplexKuramotoGenSol_iff`, `isLinearComplexKuramotoSol_iff`.
- Appendix A angular-velocity correspondence (line 268): `im_deriv_div_complexKuramoto_eq`,
  `hasDerivAt_arg_complexKuramoto`, `hasDerivAt_arg_complexKuramoto_of_equal_norm`.
-  (Eq. (5)): `unitModulusProj`, `complexKuramotoStep`,
  `complexKuramotoIter`, `arg_complexKuramotoStep_apply`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2207_13785

section MatrixExponentialFlow

variable {n : Type*} [Fintype n]

/-- General heterogeneous matrix-exponential solution $t \mapsto e^{t G} x_0$ for a complex
generator matrix $G$. -/
noncomputable def complexKuramotoGenSol [DecidableEq n]
    (G : Matrix n n ℂ) (x₀ : n → ℂ) (t : ℝ) : n → ℂ :=
  (NormedSpace.exp ((t : ℂ) • G)).mulVec x₀

theorem complexKuramotoGenSol_def [DecidableEq n] (G : Matrix n n ℂ) (x₀ : n → ℂ) (t : ℝ) :
    complexKuramotoGenSol G x₀ t = (NormedSpace.exp ((t : ℂ) • G)).mulVec x₀ := by
  rfl

@[simp]
theorem complexKuramotoGenSol_zero [DecidableEq n] (G : Matrix n n ℂ) (x₀ : n → ℂ) :
    complexKuramotoGenSol G x₀ 0 = x₀ := by
  simp [complexKuramotoGenSol]

/-- Semigroup flow property for the general matrix-exponential solution. -/
theorem complexKuramotoGenSol_add [DecidableEq n] (G : Matrix n n ℂ) (x₀ : n → ℂ) (s t : ℝ) :
    complexKuramotoGenSol G x₀ (s + t) =
      complexKuramotoGenSol G (complexKuramotoGenSol G x₀ s) t := by
  simp only [complexKuramotoGenSol, Matrix.mulVec_mulVec]
  congr 1
  have hcomm : Commute ((t : ℂ) • G) ((s : ℂ) • G) := by
    simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Complex.ofReal_add, add_comm]

/-- Explicit matrix-exponential solution for homogeneous natural frequency $\omega_0$ and delay
operator matrix $W$: $x(t) = e^{\mathrm{i}\omega_0 t} e^{t W} x_0$. -/
noncomputable def complexKuramotoLinearSol [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (x₀ : n → ℂ) (t : ℝ) : n → ℂ :=
  Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) • (NormedSpace.exp ((t : ℂ) • W)).mulVec x₀

theorem complexKuramotoLinearSol_def [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (x₀ : n → ℂ) (t : ℝ) :
    complexKuramotoLinearSol ω₀ W x₀ t =
      Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) • (NormedSpace.exp ((t : ℂ) • W)).mulVec x₀ := by
  rfl

@[simp]
theorem complexKuramotoLinearSol_zero [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (x₀ : n → ℂ) :
    complexKuramotoLinearSol ω₀ W x₀ 0 = x₀ := by
  simp [complexKuramotoLinearSol]

/-- Semigroup flow property for the homogeneous complex Kuramoto solution:
$x(s + t)$ equals the flow from $x(s)$ over elapsed time $t$. -/
theorem complexKuramotoLinearSol_add [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (x₀ : n → ℂ) (s t : ℝ) :
    complexKuramotoLinearSol ω₀ W x₀ (s + t) =
      complexKuramotoLinearSol ω₀ W (complexKuramotoLinearSol ω₀ W x₀ s) t := by
  simp only [complexKuramotoLinearSol, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec]
  have hscalar :
      Complex.exp (Complex.I * (ω₀ : ℂ) * ((s + t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (ω₀ : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmat :
      NormedSpace.exp (((s + t : ℝ) : ℂ) • W) =
        NormedSpace.exp ((t : ℂ) • W) * NormedSpace.exp ((s : ℂ) • W) := by
    have hcomm : Commute ((t : ℂ) • W) ((s : ℂ) • W) := by
      simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Complex.ofReal_add, add_comm]
  rw [hscalar, hmat]

/-- Commuting scalar-shift factorization: for homogeneous natural frequency
$\omega_i \equiv \omega_0$, the explicit factored trajectory $e^{\mathrm{i}\omega_0 t} e^{t W} x_0$
equals the matrix exponential $e^{t (\mathrm{diag}(\mathrm{i}\omega_0) + W)} x_0$. -/
theorem complexKuramotoLinearSol_eq_complexKuramotoGenSol [DecidableEq n]
    (ω₀ : ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (x₀ : n → ℂ) (t : ℝ) :
    complexKuramotoLinearSol ω₀ (delayOperatorMatrix ε η A) x₀ t =
      complexKuramotoGenSol (complexKuramotoGenerator (fun _ ↦ ω₀) ε η A) x₀ t := by
  simp only [complexKuramotoLinearSol, complexKuramotoGenSol, complexKuramotoGenerator_def]
  have hdiag :
      (t : ℂ) • Matrix.diagonal (fun _ : n ↦ Complex.I * (ω₀ : ℂ)) =
        Matrix.diagonal (fun _ : n ↦ Complex.I * (ω₀ : ℂ) * (t : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_comm, mul_left_comm]
    · simp [h]
  have hcomm :
      Commute ((t : ℂ) • Matrix.diagonal (fun _ : n ↦ Complex.I * (ω₀ : ℂ)))
        ((t : ℂ) • delayOperatorMatrix ε η A) := by
    rw [hdiag]
    have hsc :
        Matrix.diagonal (fun _ : n ↦ Complex.I * (ω₀ : ℂ) * (t : ℂ)) =
          (Complex.I * (ω₀ : ℂ) * (t : ℂ)) • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [hsc]
    simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      mul_comm]
  rw [smul_add, Matrix.exp_add_of_commute _ _ hcomm, hdiag, Matrix.exp_diagonal]
  have hexp_diag :
      Matrix.diagonal (NormedSpace.exp (fun _ : n ↦ Complex.I * (ω₀ : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    · simp [h]
  rw [hexp_diag, Matrix.smul_mul, one_mul, Matrix.smul_mulVec]

/-- Entrywise evaluation projection of a matrix-valued `HasDerivAt` under the operator norm. -/
private lemma hasDerivAt_matrix_exp_entry_of [DecidableEq n]
    (G D : Matrix n n ℂ) (t : ℝ) (i j : n)
    (hmatR :
      let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • G)) D t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • G) i j) (D i j) t := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  let evalCLM : Matrix n n ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact evalCLM.hasFDerivAt.comp_hasDerivAt t hmatR

private lemma hasDerivAt_matrix_exp_entry [DecidableEq n] (G : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • G) i j)
      ((G * NormedSpace.exp ((t : ℂ) • G)) i j) t :=
  hasDerivAt_matrix_exp_entry_of G (G * NormedSpace.exp ((t : ℂ) • G)) t i j <| by
    let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
    exact hasDerivAt_exp_smul_const' G t

private lemma hasDerivAt_matrix_exp_entry_right [DecidableEq n]
    (G : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • G) i j)
      ((NormedSpace.exp ((t : ℂ) • G) * G) i j) t :=
  hasDerivAt_matrix_exp_entry_of G (NormedSpace.exp ((t : ℂ) • G) * G) t i j <| by
    let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
    exact hasDerivAt_exp_smul_const G t

/-- The general matrix-exponential trajectory $t \mapsto e^{t G} x_0$ solves the linear ODE
$\dot{x}(t) = G x(t)$ entrywise for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_complexKuramotoGenSol [DecidableEq n]
    (G : Matrix n n ℂ) (x₀ : n → ℂ) (t : ℝ) (i : n) :
    HasDerivAt (fun s : ℝ ↦ complexKuramotoGenSol G x₀ s i)
      (G.mulVec (complexKuramotoGenSol G x₀ t) i) t := by
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ j : n, NormedSpace.exp ((s : ℂ) • G) i j * x₀ j)
        (∑ j : n, (G * NormedSpace.exp ((t : ℂ) • G)) i j * x₀ j) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_matrix_exp_entry G t i j).mul_const (x₀ j)
  have hrhs :
      ∑ j : n, (G * NormedSpace.exp ((t : ℂ) • G)) i j * x₀ j =
        G.mulVec (complexKuramotoGenSol G x₀ t) i := by
    change ((G * NormedSpace.exp ((t : ℂ) • G)).mulVec x₀) i =
      (G.mulVec ((NormedSpace.exp ((t : ℂ) • G)).mulVec x₀)) i
    rw [Matrix.mulVec_mulVec]
  simpa only [complexKuramotoGenSol, Matrix.mulVec, dotProduct, hrhs] using hsum

/-- Exact existence and uniqueness for the general linear complex ODE $\dot{x} = G x$ with
initial condition $x(0) = x_0$: a trajectory satisfies the Cauchy problem if and only if
$x(t) = e^{t G} x_0$ for all $t \in \mathbb{R}$. -/
theorem isComplexKuramotoGenSol_iff [DecidableEq n]
    (G : Matrix n n ℂ) (x₀ : n → ℂ) (x : ℝ → n → ℂ) :
    (x 0 = x₀ ∧ ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ x s i) (G.mulVec (x t) i) t) ↔
      ∀ t : ℝ, x t = complexKuramotoGenSol G x₀ t := by
  constructor
  · rintro ⟨hx0, hode⟩ t
    let y : ℝ → n → ℂ := fun s ↦ (NormedSpace.exp (-(s : ℂ) • G)).mulVec (x s)
    have hy_deriv : ∀ s : ℝ, ∀ i : n, HasDerivAt (fun u ↦ y u i) 0 s := by
      intro s i
      have hterm : ∀ j : n,
          HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • G) i j * x u j)
            (((NormedSpace.exp (-(s : ℂ) • G) * (-G)) i j) * x s j +
              NormedSpace.exp (-(s : ℂ) • G) i j * G.mulVec (x s) j) s := by
        intro j
        have hexp_neg := hasDerivAt_matrix_exp_entry_right (-G) s i j
        have hmul := hexp_neg.fun_mul (hode s j)
        have hfun :
            (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • (-G)) i j * x u j) =
              (fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • G) i j * x u j) := by
          funext u
          simp [smul_neg, neg_smul]
        have hval :
            (NormedSpace.exp ((s : ℂ) • (-G)) * (-G)) i j * x s j +
                NormedSpace.exp ((s : ℂ) • (-G)) i j * G.mulVec (x s) j =
              (NormedSpace.exp (-(s : ℂ) • G) * (-G)) i j * x s j +
                NormedSpace.exp (-(s : ℂ) • G) i j * G.mulVec (x s) j := by
          simp [smul_neg, neg_smul]
        rw [hfun, hval] at hmul
        exact hmul
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
      have hzero :
          ∑ j : n,
              (((NormedSpace.exp (-(s : ℂ) • G) * (-G)) i j) * x s j +
                NormedSpace.exp (-(s : ℂ) • G) i j * G.mulVec (x s) j) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 :
            ∑ j : n, (NormedSpace.exp (-(s : ℂ) • G) * (-G)) i j * x s j =
              -((NormedSpace.exp (-(s : ℂ) • G) * G).mulVec (x s) i) := by
          change ((NormedSpace.exp (-(s : ℂ) • G) * (-G)).mulVec (x s)) i =
            -((NormedSpace.exp (-(s : ℂ) • G) * G).mulVec (x s) i)
          rw [Matrix.mul_neg, Matrix.neg_mulVec, Pi.neg_apply]
        have h2 :
            ∑ j : n, NormedSpace.exp (-(s : ℂ) • G) i j * G.mulVec (x s) j =
              (NormedSpace.exp (-(s : ℂ) • G) * G).mulVec (x s) i := by
          change ((NormedSpace.exp (-(s : ℂ) • G)).mulVec (G.mulVec (x s))) i =
            ((NormedSpace.exp (-(s : ℂ) • G) * G).mulVec (x s)) i
          rw [Matrix.mulVec_mulVec]
        rw [h1, h2, neg_add_cancel]
      rw [hzero] at hsum
      exact hsum
    have hy_const : y t = x₀ := by
      funext i
      have hdiff : Differentiable ℝ (fun s ↦ y s i) := fun s ↦ (hy_deriv s i).differentiableAt
      have hdz : ∀ s : ℝ, deriv (fun u ↦ y u i) s = 0 := fun s ↦ (hy_deriv s i).deriv
      have hEq := is_const_of_deriv_eq_zero hdiff hdz t 0
      simpa [y, hx0] using hEq
    have hmul :
        (NormedSpace.exp ((t : ℂ) • G)).mulVec (y t) =
          (NormedSpace.exp ((t : ℂ) • G)).mulVec x₀ :=
      congrArg (NormedSpace.exp ((t : ℂ) • G)).mulVec hy_const
    have hcancel :
        NormedSpace.exp ((t : ℂ) • G) * NormedSpace.exp (-(t : ℂ) • G) = 1 := by
      have hcomm : Commute ((t : ℂ) • G) (-(t : ℂ) • G) := by
        simp [Commute, SemiconjBy]
      rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
    rw [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec] at hmul
    exact hmul
  · intro h
    have hfun : x = complexKuramotoGenSol G x₀ := funext h
    subst hfun
    refine ⟨complexKuramotoGenSol_zero G x₀, fun t i ↦ ?_⟩
    exact hasDerivAt_complexKuramotoGenSol G x₀ t i

/-- Exact Cauchy-problem characterization for the homogeneous delay-operator system:
a trajectory $x : \mathbb{R} \to (n \to \mathbb{C})$ solves
$\dot{x} = (\mathrm{diag}(\mathrm{i}\omega_0) + W) x$ with $x(0) = x_0$ if and only if
$x(t) = e^{\mathrm{i}\omega_0 t} e^{t W} x_0$ for all $t \in \mathbb{R}$. -/
theorem isLinearComplexKuramotoSol_iff [DecidableEq n]
    (ω₀ : ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (x₀ : n → ℂ) (x : ℝ → n → ℂ) :
    (x 0 = x₀ ∧
        ∀ t : ℝ, ∀ i : n,
          HasDerivAt (fun s ↦ x s i)
            ((complexKuramotoGenerator (fun _ ↦ ω₀) ε η A).mulVec (x t) i) t) ↔
      ∀ t : ℝ, x t = complexKuramotoLinearSol ω₀ (delayOperatorMatrix ε η A) x₀ t := by
  rw [isComplexKuramotoGenSol_iff]
  constructor
  · intro h t
    rw [h t, complexKuramotoLinearSol_eq_complexKuramotoGenSol]
  · intro h t
    rw [h t, complexKuramotoLinearSol_eq_complexKuramotoGenSol]

end MatrixExponentialFlow

section UnitModulusProjection

variable {n : Type*}

/-- Elementwise unit-modulus projection operator $\Lambda$: maps each nonzero component $x_i$ to
$x_i / \|x_i\|$ and sends $0$ to $0$. -/
noncomputable def unitModulusProj (x : n → ℂ) : n → ℂ :=
  fun i ↦ x i / (‖x i‖ : ℂ)

theorem unitModulusProj_def (x : n → ℂ) :
    unitModulusProj x = fun i ↦ x i / (‖x i‖ : ℂ) := by
  rfl

@[simp, grind =]
theorem unitModulusProj_apply (x : n → ℂ) (i : n) :
    unitModulusProj x i = x i / (‖x i‖ : ℂ) := by
  rfl

theorem norm_unitModulusProj_apply_of_ne_zero {x : n → ℂ} {i : n} (hx : x i ≠ 0) :
    ‖unitModulusProj x i‖ = 1 := by
  have hn : ‖x i‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [unitModulusProj, hn]

theorem unitModulusProj_apply_eq_zero_iff (x : n → ℂ) (i : n) :
    unitModulusProj x i = 0 ↔ x i = 0 := by
  simp [unitModulusProj, div_eq_zero_iff]

theorem arg_unitModulusProj_apply (x : n → ℂ) (i : n) :
    Complex.arg (unitModulusProj x i) = Complex.arg (x i) := by
  by_cases hx : x i = 0
  · simp [unitModulusProj, hx]
  · have hpos : 0 < (‖x i‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hrewrite : unitModulusProj x i = x i * ((‖x i‖)⁻¹ : ℝ) := by
      simp [unitModulusProj, div_eq_mul_inv]
    rw [hrewrite, Complex.arg_mul_real hpos]

@[simp]
theorem unitModulusProj_idem (x : n → ℂ) :
    unitModulusProj (unitModulusProj x) = unitModulusProj x := by
  funext i
  by_cases hx : x i = 0
  · simp [unitModulusProj, hx]
  · rw [unitModulusProj_apply, norm_unitModulusProj_apply_of_ne_zero hx]
    simp

/-- Positive real scalar invariance of the elementwise unit-modulus projection $\Lambda$. -/
theorem unitModulusProj_pos_smul {r : ℝ} (hr : 0 < r) (x : n → ℂ) :
    unitModulusProj ((r : ℂ) • x) = unitModulusProj x := by
  funext i
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [unitModulusProj, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.ofReal_mul]
  exact mul_div_mul_left (x i) (‖x i‖ : ℂ) hr_ne

end UnitModulusProjection

section AngularVelocityAndIteration

variable {n : Type*} [Fintype n]

/-- Exact logarithmic angular-velocity identity for the linear complex Kuramoto ODE:
if $x_i$ satisfies $\dot{x}_i(t) = ((\mathrm{diag}(\mathrm{i}\omega) + W) x(t))_i$ and
$x_i(t) \ne 0$, then the imaginary part of $\dot{x}_i(t) / x_i(t)$ equals the modulus-ratio
weighted phase-lag coupling
$\omega_i + \epsilon \sum_j A_{ij} (\|x_j(t)\| / \|x_i(t)\|)
\sin(\arg(x_j(t)) - \arg(x_i(t)) - \eta_{ij})$. -/
theorem im_deriv_div_complexKuramoto_eq [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (x : ℝ → n → ℂ) (t : ℝ) (i : n)
    (hx : HasDerivAt (fun s ↦ x s i)
      ((complexKuramotoGenerator ω ε η A).mulVec (x t) i) t)
    (hne : x t i ≠ 0) :
    ((deriv (fun s ↦ x s i) t) / x t i).im =
      ω i + ε * ∑ j : n, A i j * (‖x t j‖ / ‖x t i‖) *
        Real.sin (Complex.arg (x t j) - Complex.arg (x t i) - η i j) := by
  rw [hx.deriv, complexKuramotoGenerator_mulVec_apply, add_div]
  have h1 : Complex.I * (ω i : ℂ) * x t i / x t i = Complex.I * (ω i : ℂ) :=
    mul_div_cancel_right₀ _ hne
  rw [h1, Complex.add_im]
  have h1im : (Complex.I * (ω i : ℂ)).im = ω i := by simp
  rw [h1im, Finset.sum_div, Complex.im_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnorm_ne : (‖x t i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  have hexp_ne : Complex.exp (Complex.arg (x t i) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hpolar_i : x t i = (‖x t i‖ : ℂ) * Complex.exp (Complex.arg (x t i) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (x t i)).symm
  have hpolar_j : x t j = (‖x t j‖ : ℂ) * Complex.exp (Complex.arg (x t j) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (x t j)).symm
  have hquot :
      delayOperatorMatrix ε η A i j * x t j / x t i =
        ((ε * A i j * (‖x t j‖ / ‖x t i‖) : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (x t j) - Complex.arg (x t i) - η i j : ℝ) : ℂ) *
            Complex.I) := by
    have hexp_comb :
        Complex.exp (-Complex.I * (η i j : ℂ)) *
            Complex.exp (Complex.arg (x t j) * Complex.I) /
            Complex.exp (Complex.arg (x t i) * Complex.I) =
          Complex.exp
            (((Complex.arg (x t j) - Complex.arg (x t i) - η i j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    calc
      delayOperatorMatrix ε η A i j * x t j / x t i
        = (ε : ℂ) * Complex.exp (-Complex.I * (η i j : ℂ)) * (A i j : ℂ) *
            ((‖x t j‖ : ℂ) * Complex.exp (Complex.arg (x t j) * Complex.I)) /
            ((‖x t i‖ : ℂ) * Complex.exp (Complex.arg (x t i) * Complex.I)) := by
            rw [delayOperatorMatrix_apply, ← hpolar_j, ← hpolar_i]
      _ = (ε : ℂ) * (A i j : ℂ) * ((‖x t j‖ : ℂ) / (‖x t i‖ : ℂ)) *
            (Complex.exp (-Complex.I * (η i j : ℂ)) *
              Complex.exp (Complex.arg (x t j) * Complex.I) /
              Complex.exp (Complex.arg (x t i) * Complex.I)) := by
            field_simp [hnorm_ne, hexp_ne]
      _ = ((ε * A i j * (‖x t j‖ / ‖x t i‖) : ℝ) : ℂ) *
            Complex.exp
              (((Complex.arg (x t j) - Complex.arg (x t i) - η i j : ℝ) : ℂ) * Complex.I) := by
            rw [hexp_comb]
            push_cast
            ring
  rw [hquot, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  ring

/-- Derivative of the principal argument along a differentiable complex curve avoiding the
non-positive real axis ($f(t) \in \mathrm{slitPlane}$):
$\frac{d}{dt} \arg(f(t)) = \mathrm{Im}(f'(t) / f(t))$. -/
theorem hasDerivAt_arg_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hslit : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ Complex.arg (f s)) (f' / f t).im t := by
  have hlog : HasDerivAt (fun s ↦ Complex.log (f s)) (f' / f t) t := hf.clog_real hslit
  have him : HasDerivAt (fun s ↦ Complex.imCLM (Complex.log (f s))) (Complex.imCLM (f' / f t)) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  simpa only [Complex.imCLM_apply, Complex.log_im] using him

/-- Exact time derivative of $\arg(x_i(t))$ away from the branch cut for a solution of the
linear complex Kuramoto ODE:
$\frac{d}{dt}\arg(x_i(t)) = \omega_i + \epsilon \sum_j A_{ij} (\|x_j(t)\| / \|x_i(t)\|)
\sin(\arg(x_j(t)) - \arg(x_i(t)) - \eta_{ij})$. -/
theorem hasDerivAt_arg_complexKuramoto [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (x : ℝ → n → ℂ) (t : ℝ) (i : n)
    (hx : HasDerivAt (fun s ↦ x s i)
      ((complexKuramotoGenerator ω ε η A).mulVec (x t) i) t)
    (hslit : x t i ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ Complex.arg (x s i))
      (ω i + ε * ∑ j : n, A i j * (‖x t j‖ / ‖x t i‖) *
        Real.sin (Complex.arg (x t j) - Complex.arg (x t i) - η i j)) t := by
  have hne : x t i ≠ 0 := Complex.slitPlane_ne_zero hslit
  have harg := hasDerivAt_arg_of_hasDerivAt hx hslit
  have hval := im_deriv_div_complexKuramoto_eq ω ε η A x t i hx hne
  rw [hx.deriv] at hval
  rwa [hval] at harg

/-- Exact coincidence of angular velocities at equal (in particular unit) moduli: if $x$ solves the
linear complex Kuramoto ODE at $t$, $x_i(t) \in \mathrm{slitPlane}$, and $\|x_j(t)\| = \|x_i(t)\|$
for all $j$, then $\frac{d}{dt} \arg(x_i(t))$ equals the nonlinear phase-lag Kuramoto vector field
evaluated at $\theta_j = \arg(x_j(t))$. -/
theorem hasDerivAt_arg_complexKuramoto_of_equal_norm [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (x : ℝ → n → ℂ) (t : ℝ) (i : n)
    (hx : HasDerivAt (fun s ↦ x s i)
      ((complexKuramotoGenerator ω ε η A).mulVec (x t) i) t)
    (hslit : x t i ∈ Complex.slitPlane)
    (hnorm : ∀ j : n, ‖x t j‖ = ‖x t i‖) :
    HasDerivAt (fun s ↦ Complex.arg (x s i))
      (phaseLagKuramotoRHS ω ε A η (fun j ↦ Complex.arg (x t j)) i) t := by
  have hne : ‖x t i‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hslit)
  have h := hasDerivAt_arg_complexKuramoto ω ε η A x t i hx hslit
  have hrhs :
      ω i + ε * ∑ j : n, A i j * (‖x t j‖ / ‖x t i‖) *
          Real.sin (Complex.arg (x t j) - Complex.arg (x t i) - η i j) =
        phaseLagKuramotoRHS ω ε A η (fun j ↦ Complex.arg (x t j)) i := by
    simp only [phaseLagKuramotoRHS_def]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hnorm j, div_self hne, mul_one]
  rwa [hrhs] at h

/-- Single discrete step of the iterative complex-valued Kuramoto procedure with time step
$\varsigma$: $\Lambda[e^{\mathrm{i}\omega_0 \varsigma} e^{\varsigma W} x]$. -/
noncomputable def complexKuramotoStep [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (x : n → ℂ) : n → ℂ :=
  unitModulusProj (complexKuramotoLinearSol ω₀ W x ς)

theorem complexKuramotoStep_def [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (x : n → ℂ) :
    complexKuramotoStep ω₀ W ς x = unitModulusProj (complexKuramotoLinearSol ω₀ W x ς) := by
  rfl

/-- $m$-step iteration of the discrete complex-valued Kuramoto map starting from $x_0$. -/
noncomputable def complexKuramotoIter [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (m : ℕ) (x₀ : n → ℂ) : n → ℂ :=
  (complexKuramotoStep ω₀ W ς)^[m] x₀

theorem complexKuramotoIter_def [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (m : ℕ) (x₀ : n → ℂ) :
    complexKuramotoIter ω₀ W ς m x₀ = (complexKuramotoStep ω₀ W ς)^[m] x₀ := by
  rfl

@[simp]
theorem complexKuramotoIter_zero [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (x₀ : n → ℂ) :
    complexKuramotoIter ω₀ W ς 0 x₀ = x₀ := by
  rfl

@[simp]
theorem complexKuramotoIter_succ [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (m : ℕ) (x₀ : n → ℂ) :
    complexKuramotoIter ω₀ W ς (m + 1) x₀ =
      complexKuramotoStep ω₀ W ς (complexKuramotoIter ω₀ W ς m x₀) :=
  Function.iterate_succ_apply' _ _ _

/-- In every discrete step of the iterative procedure, all evolution of the argument
$\arg(x_i)$ is governed exclusively by the linear matrix-exponential step, while $\Lambda$
normalizes moduli without altering arguments. -/
@[simp]
theorem arg_complexKuramotoStep_apply [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (x : n → ℂ) (i : n) :
    Complex.arg (complexKuramotoStep ω₀ W ς x i) =
      Complex.arg (complexKuramotoLinearSol ω₀ W x ς i) :=
  arg_unitModulusProj_apply _ i

/-- Every nonzero component after one discrete step of the iterative procedure has unit modulus. -/
theorem norm_complexKuramotoStep_apply_of_ne_zero [DecidableEq n]
    (ω₀ : ℝ) (W : Matrix n n ℂ) (ς : ℝ) (x : n → ℂ) (i : n)
    (hne : complexKuramotoLinearSol ω₀ W x ς i ≠ 0) :
    ‖complexKuramotoStep ω₀ W ς x i‖ = 1 :=
  norm_unitModulusProj_apply_of_ne_zero hne

end AngularVelocityAndIteration

section BenchmarkWitness

/-- Non-vacuity benchmark on a two-node delayed oscillator network: for any parameters
$\omega_0, \epsilon, \tau_0 \in \mathbb{R}$, symmetric off-diagonal coupling and delay matrices,
and initial phases $\theta_0 : \mathrm{Fin}\,2 \to \mathbb{R}$ strictly inside $(-\pi/2, \pi/2)$,
the unit-modulus initial state $x_0 = e^{\mathrm{i}\theta_0}$ satisfies $\|x_{0,i}\| = 1$,
$\arg(x_{0,i}) = \theta_{0,i}$, and the initial angular velocity of the explicit
matrix-exponential solution $e^{\mathrm{i}\omega_0 t} e^{t W} x_0$ matches the nonlinear
phase-lag Kuramoto vector field identically. -/
theorem twoNode_complexKuramoto_exact_phase_velocity
    (ω₀ ε τ₀ : ℝ) (θ₀ : Fin 2 → ℝ)
    (hθ_lo : ∀ i : Fin 2, -(Real.pi / 2) < θ₀ i)
    (hθ_hi : ∀ i : Fin 2, θ₀ i < Real.pi / 2) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let τ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else τ₀
    let η : Matrix (Fin 2) (Fin 2) ℝ := phaseLagMatrix ω₀ τ
    let W : Matrix (Fin 2) (Fin 2) ℂ := delayOperatorMatrix ε η A
    let x₀ : Fin 2 → ℂ := complexStateOfPhase (fun i ↦ (θ₀ i : ℂ))
    (∀ i : Fin 2, ‖x₀ i‖ = 1) ∧
    (∀ i : Fin 2, Complex.arg (x₀ i) = θ₀ i) ∧
    (∀ i : Fin 2,
      deriv (fun t : ℝ ↦ Complex.arg (complexKuramotoLinearSol ω₀ W x₀ t i)) 0 =
        phaseLagKuramotoRHS (fun _ ↦ ω₀) ε A η θ₀ i) := by
  intro A τ η W x₀
  have hnorm : ∀ i : Fin 2, ‖x₀ i‖ = 1 := by
    intro i
    have hmul : Complex.I * (θ₀ i : ℂ) = ((θ₀ i : ℂ) * Complex.I) := mul_comm _ _
    simp [x₀, complexStateOfPhase_apply, hmul, Complex.norm_exp_ofReal_mul_I]
  have harg : ∀ i : Fin 2, Complex.arg (x₀ i) = θ₀ i := by
    intro i
    have hmul : Complex.I * (θ₀ i : ℂ) = ((θ₀ i : ℂ) * Complex.I) := mul_comm _ _
    have hlo : -Real.pi < θ₀ i := by linarith [hθ_lo i, Real.pi_pos]
    have hhi : θ₀ i ≤ Real.pi := by linarith [hθ_hi i, Real.pi_pos]
    simp only [x₀, complexStateOfPhase_apply, hmul, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hlo, hhi⟩
  have hslit : ∀ i : Fin 2, x₀ i ∈ Complex.slitPlane := by
    intro i
    rw [Complex.mem_slitPlane_iff]
    left
    have hmul : Complex.I * (θ₀ i : ℂ) = ((θ₀ i : ℂ) * Complex.I) := mul_comm _ _
    simp only [x₀, complexStateOfPhase_apply, hmul, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨hθ_lo i, hθ_hi i⟩
  refine ⟨hnorm, harg, fun i ↦ ?_⟩
  have hsol :=
    (isLinearComplexKuramotoSol_iff ω₀ ε η A x₀ (complexKuramotoLinearSol ω₀ W x₀)).mpr
      (fun _ ↦ rfl)
  have hode0 := hsol.2 0 i
  have h0 : complexKuramotoLinearSol ω₀ W x₀ 0 = x₀ := complexKuramotoLinearSol_zero ω₀ W x₀
  have hslit0 : complexKuramotoLinearSol ω₀ W x₀ 0 i ∈ Complex.slitPlane := by
    rw [h0]
    exact hslit i
  have heqnorm0 : ∀ j : Fin 2,
      ‖complexKuramotoLinearSol ω₀ W x₀ 0 j‖ = ‖complexKuramotoLinearSol ω₀ W x₀ 0 i‖ := by
    intro j
    rw [h0, hnorm j, hnorm i]
  have hderiv :=
    hasDerivAt_arg_complexKuramoto_of_equal_norm (fun _ ↦ ω₀) ε η A
      (complexKuramotoLinearSol ω₀ W x₀) 0 i hode0 hslit0 heqnorm0
  rw [hderiv.deriv]
  have harg0 : (fun j : Fin 2 ↦ Complex.arg (complexKuramotoLinearSol ω₀ W x₀ 0 j)) = θ₀ := by
    funext j
    rw [h0, harg j]
  rw [harg0]

end BenchmarkWitness

end Papers.arxiv_2207_13785
