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

public import PaperLib.Analysis.FractionalCalculus.CaputoDissipative
public import PaperLib.Analysis.FractionalCalculus.CaputoInstability
public import PaperLib.Analysis.FractionalCalculus.CaputoStability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# General Method for Stability Controllability of Fractional-Order Systems

Formalizes Section 2 of Gheorghe Ivan, "A general method for stability controllability in the
theory of fractional-order differential systems" (`arXiv:2210.12751`, `main.tex` L47--158):

- Equilibria, Euclidean Jacobian matrix `jacobianAt`, and Danca's critical order
  `eigenvalueCriticalOrder`.
- **Proposition 2.1** (`main.tex` L90--102, citing Matignon 1996): sharp Matignon sufficiency and
  open-sector instability, plus standard-Lean-axioms disproofs of the literal biconditionals in
  Proposition 2.1(i) and 2.1(ii) on $C^\infty$ nonlinear systems.
- **Corollary 2.1** (`main.tex` L105--109, citing Danca 2017): asymptotic stability for
  $0 < q < \tilde{q}$, instability for nonzero eigenvalues with $\tilde{q}(\lambda) < q < 1$,
  and counterexamples when $\lambda = 0$.
- **Corollary 2.2** (`main.tex` L110--118): repaired instability from a strictly positive real
  eigenvalue ($\lambda_i > 0$), disproof of the $\lambda_i = 0$ claim, and asymptotic stability
  when all real eigenvalues are strictly negative.
- **Controllability method** (Steps 1--4, Eq. `(2.4)`--`(2.6)`, `main.tex` L120--158): linear
  feedback `linearControl`, controlled vector field `controlledSystem`, shared equilibrium,
  Jacobian shift, stabilization criterion, trajectory norm convergence, and joint non-vacuity.

## Main declarations

- `Papers.arxiv_2210_12751.IsEquilibrium`, `Papers.arxiv_2210_12751.jacobianAt`,
  `Papers.arxiv_2210_12751.eigenvalueCriticalOrder`.
- `Papers.arxiv_2210_12751.prop_2_1_i_sufficiency`,
  `Papers.arxiv_2210_12751.prop_2_1_i_unstable_sector`,
  `Papers.arxiv_2210_12751.prop_2_1_i_iff_refuted`,
  `Papers.arxiv_2210_12751.prop_2_1_ii_refuted`.
- `Papers.arxiv_2210_12751.cor_2_1_i_sufficiency`,
  `Papers.arxiv_2210_12751.cor_2_1_ii_repaired`,
  `Papers.arxiv_2210_12751.cor_2_2_i_repaired`,
  `Papers.arxiv_2210_12751.cor_2_2_i_refuted`,
  `Papers.arxiv_2210_12751.cor_2_2_ii`.
- `Papers.arxiv_2210_12751.linearControl`, `Papers.arxiv_2210_12751.controlledSystem`,
  `Papers.arxiv_2210_12751.controlledSystem_isCaputoLocallyAsymptoticallyStable`,
  `Papers.arxiv_2210_12751.generalMethod_nonvacuity`.

## Source correspondence

* `main.tex` Section 2 (L47--158):
  - Eq. `(2.1)`--`(2.2)`, equilibrium & Jacobian (L64--86): `IsEquilibrium`, `jacobianAt`.
  - Proposition 2.1 (Eq. `(2.3)`, L90--102): `prop_2_1_i_sufficiency`,
    `prop_2_1_i_unstable_sector`, `prop_2_1_i_iff_refuted`, `prop_2_1_ii_of_asymp_stable`,
    `prop_2_1_ii_refuted`.
  - Corollary 2.1 (L104--109): `eigenvalueCriticalOrder`, `cor_2_1_i_sufficiency`,
    `cor_2_1_i_iff_refuted`, `cor_2_1_ii_repaired`, `cor_2_1_ii_refuted`.
  - Corollary 2.2 (L110--118): `cor_2_2_i_repaired`, `cor_2_2_i_refuted`, `cor_2_2_ii`.
  - Steps 1--4 & Eq. `(2.4)`--`(2.6)` (L120--158): `controlledField`, `linearControl`,
    `controlledSystem`, `isEquilibrium_controlledSystem`, `jacobianAt_controlledSystem`,
    `controlledSystem_isCaputoLocallyAsymptoticallyStable`,
    `controlledSystem_tendsto_equilibrium`, `generalMethod_nonvacuity`.
-/

public section

namespace Papers.arxiv_2210_12751

open Filter Matrix MeasureTheory Set
open scoped ContDiff Real Topology

section EquilibriaAndJacobian

/-- An equilibrium state $x_e$ of the autonomous fractional differential system
${}^C D_{0^+}^q x(t) = f(x(t))$, satisfying $f(x_e) = 0$. -/
def IsEquilibrium {E : Type*} [Zero E] (f : E → E) (xₑ : E) : Prop := f xₑ = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
lemma isEquilibrium_def {E : Type*} [Zero E] (f : E → E) (xₑ : E) :
    IsEquilibrium f xₑ = (f xₑ = 0) := by rfl

/-- Characterization of `IsEquilibrium`. -/
@[simp, grind =] theorem isEquilibrium_iff {E : Type*} [Zero E] {f : E → E} {xₑ : E} :
    IsEquilibrium f xₑ ↔ f xₑ = 0 := Iff.rfl

/-- Coordinatewise characterization of equilibria on `EuclideanSpace ℝ (Fin n)`. -/
theorem isEquilibrium_euclidean_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)} :
    IsEquilibrium f xₑ ↔ ∀ i, f xₑ i = 0 := by
  simp [IsEquilibrium, PiLp.ext_iff]

/-- The Euclidean Jacobian matrix $J_f(x)$ of `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` at
`x`, defined as the matrix of `fderiv ℝ f x` in the standard orthonormal basis
`EuclideanSpace.basisFun ι ℝ`. -/
noncomputable def jacobianAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ f x).toLinearMap

/-- Definitional unfolding of `jacobianAt`. -/
lemma jacobianAt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    jacobianAt f x = LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ f x).toLinearMap := by rfl

/-- `jacobianAt f x` induces the Fréchet derivative `fderiv ℝ f x` via `Matrix.toEuclideanLin`. -/
@[simp] theorem jacobianAt_toEuclideanLin_clm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (jacobianAt f x).toEuclideanLin.toContinuousLinearMap = fderiv ℝ f x := by
  ext v i
  have hl := Matrix.toEuclideanLin_eq_toLin_orthonormal (n := ι) (m := ι) (𝕜 := ℝ)
  have hlin : (jacobianAt f x).toEuclideanLin = (fderiv ℝ f x).toLinearMap := by
    rw [jacobianAt_def, hl]
    exact Matrix.toLin_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ f x).toLinearMap
  exact congrArg (fun (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ↦ L v i) hlin

/-- If `f` has Fréchet derivative `M.toEuclideanLin.toContinuousLinearMap` at `x`, then
`jacobianAt f x = M`. -/
theorem jacobianAt_eq_of_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι}
    (hf : HasFDerivAt f M.toEuclideanLin.toContinuousLinearMap x) :
    jacobianAt f x = M := by
  have hlin : (fderiv ℝ f x).toLinearMap = M.toEuclideanLin := by
    rw [hf.fderiv]; rfl
  have hl := Matrix.toEuclideanLin_eq_toLin_orthonormal (n := ι) (m := ι) (𝕜 := ℝ)
  rw [jacobianAt_def, hlin, hl]
  exact LinearMap.toMatrix_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis M

/-- Danca's critical fractional order $\tilde{q}(\lambda) = \frac{2}{\pi} |\arg \lambda|$
associated to an eigenvalue $\lambda \in \mathbb{C}$. -/
noncomputable def eigenvalueCriticalOrder (z : ℂ) : ℝ :=
  2 / Real.pi * |Complex.arg z|

/-- Definitional unfolding of `eigenvalueCriticalOrder`. -/
lemma eigenvalueCriticalOrder_def (z : ℂ) :
    eigenvalueCriticalOrder z = 2 / Real.pi * |Complex.arg z| := by rfl

/-- Characterization of `Matrix.IsMatignonStable` via `eigenvalueCriticalOrder`. -/
theorem isMatignonStable_iff_lt_eigenvalueCriticalOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} {M : Matrix ι ι ℝ} :
    M.IsMatignonStable q ↔
      ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → q < eigenvalueCriticalOrder z := by
  rw [Matrix.isMatignonStable_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [eigenvalueCriticalOrder_def, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
  constructor <;> intro h <;> linarith

end EquilibriaAndJacobian

section SmoothHelpers

private lemma contDiff_of_cInfty_to_c2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (x : E) : ContDiffAt ℝ 2 f x :=
  hf.contDiffAt.of_le (by simp)

private noncomputable def negCubeVec :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 fun _ ↦ -((x 0) ^ 3)

private lemma negCubeVec_contDiff : ContDiff ℝ ∞ negCubeVec := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have heq : negCubeVec = fun x ↦ e.symm (-(e x ^ 3)) := by
    ext x i
    fin_cases i
    simp [negCubeVec, e]
  rw [heq]
  exact e.symm.contDiff.comp (((e.contDiff.pow 3)).neg)

private lemma negCubeVec_fderiv_zero :
    fderiv ℝ negCubeVec 0 =
      (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have h1 := ((p.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).pow 3).const_mul (-1 : ℝ)
  have hcomp := (e.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.comp 0 h1
  change HasFDerivAt (fun x ↦ e.symm ((-1 : ℝ) * p x ^ 3)) _ 0 at hcomp
  have heq : negCubeVec = fun x ↦ e.symm ((-1 : ℝ) * p x ^ 3) := by
    ext x i; fin_cases i; simp [negCubeVec, e, p]
  rw [heq, hcomp.fderiv]
  ext v i; simp [p]

private lemma negCubeVec_jacobianAt_zero : jacobianAt negCubeVec 0 = 0 := by
  have hd : HasFDerivAt negCubeVec
      (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap 0 := by
    rw [← negCubeVec_fderiv_zero]
    exact (negCubeVec_contDiff.differentiable (by simp) 0).hasFDerivAt
  exact jacobianAt_eq_of_hasFDerivAt hd

private lemma negCubeVec_isCaputoLocallyAsymptoticallyStable {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoLocallyAsymptoticallyStable q negCubeVec 0 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hconj : (fun z : ℝ ↦ e (negCubeVec (e.symm z))) = fun x : ℝ ↦ -(x ^ 3) := by
    ext x; simp [e, negCubeVec]
  rw [← ODE.isCaputoLocallyAsymptoticallyStable_conj_iff e, map_zero, hconj]
  exact ODE.isCaputoLocallyAsymptoticallyStable_neg_cube hq0 hq1

private noncomputable def posIdVec :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ x

end SmoothHelpers

section Proposition2_1

/-- **Matignon stability sufficiency**: for a $C^\infty$ autonomous Caputo system of order
$q \in (0, 1)$ at an equilibrium $x_e$, if every eigenvalue $\lambda$ of the Jacobian matrix
$J(x_e)$ satisfies $|\arg(\lambda)| > q \pi / 2$, then $x_e$ is locally asymptotically stable. -/
theorem prop_2_1_i_sufficiency {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z (jacobianAt f xₑ).charpoly = 0 →
      q * Real.pi / 2 < |Complex.arg z|) :
    ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  have hM : (jacobianAt f xₑ).IsMatignonStable q := fun z hz ↦ by
    simpa [mul_comm] using hspec z hz
  have hdiff : HasFDerivAt f (jacobianAt f xₑ).toEuclideanLin.toContinuousLinearMap xₑ := by
    rw [jacobianAt_toEuclideanLin_clm]
    exact hf.differentiable (by simp) xₑ |>.hasFDerivAt
  exact ODE.isCaputoLocallyAsymptoticallyStable_of_isMatignonStable hq0 hq1 zero_lt_one hM
    hf.continuous.continuousOn hxₑ hdiff

/-- **Matignon open-sector instability**: if $J(x_e)$ admits a nonzero eigenvalue $\lambda_0$
with $|\arg(\lambda_0)| < q \pi / 2$, then $x_e$ is neither Lyapunov stable nor locally
asymptotically stable. -/
theorem prop_2_1_i_unstable_sector {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (heig : ∃ lam : ℂ, Polynomial.aeval lam (jacobianAt f xₑ).charpoly = 0 ∧ lam ≠ 0 ∧
      |Complex.arg lam| < q * Real.pi / 2) :
    ¬ ODE.IsCaputoLyapunovStable q f xₑ ∧ ¬ ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  have hdiff : HasFDerivAt f (jacobianAt f xₑ).toEuclideanLin.toContinuousLinearMap xₑ := by
    rw [jacobianAt_toEuclideanLin_clm]
    exact hf.differentiable (by simp) xₑ |>.hasFDerivAt
  have heig' : ∃ lam : ℂ, Polynomial.aeval lam (jacobianAt f xₑ).charpoly = 0 ∧ lam ≠ 0 ∧
      |Complex.arg lam| < Real.pi * q / 2 := by
    obtain ⟨lam, hrt, hne, harg⟩ := heig
    exact ⟨lam, hrt, hne, by linarith⟩
  have hnot_lyap := ODE.not_isCaputoLyapunovStable_of_contDiffAt hq0 hq1 hxₑ
    (contDiff_of_cInfty_to_c2 hf xₑ) hdiff heig'
  exact ⟨hnot_lyap, fun h ↦ hnot_lyap h.isCaputoLyapunovStable⟩

/-- **Counterexample to linear-sector necessity for asymptotic stability**: on $\mathbb{R}^1$,
the $C^\infty$ system ${}^C D_t^q x = -x^3$ has equilibrium $x_e = 0$ with Jacobian eigenvalue
$\lambda = 0$ violating $|\arg(\lambda)| > q \pi / 2$, yet $0$ is locally asymptotically stable
for every $q \in (0, 1)$. -/
theorem prop_2_1_i_iff_refuted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ ∞ f ∧ IsEquilibrium f 0 ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q f 0 ∧
      ¬ (∀ z : ℂ, Polynomial.aeval z (jacobianAt f 0).charpoly = 0 →
        q * Real.pi / 2 < |Complex.arg z|) := by
  refine ⟨negCubeVec, negCubeVec_contDiff, by ext i; simp [negCubeVec],
    negCubeVec_isCaputoLocallyAsymptoticallyStable hq0 hq1, fun hspec ↦ ?_⟩
  have h0rt : Polynomial.aeval (0 : ℂ) (jacobianAt negCubeVec 0).charpoly = 0 := by
    rw [negCubeVec_jacobianAt_zero, ← Matrix.diagonal_zero, Matrix.charpoly_diagonal]
    simp
  have hgt := hspec 0 h0rt
  simp only [Complex.arg_zero, abs_zero] at hgt
  have : 0 < q * Real.pi / 2 := by positivity
  linarith

/-- Every locally asymptotically stable equilibrium is locally Lyapunov stable. -/
theorem prop_2_1_ii_of_asymp_stable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} {f : E → E} {xₑ : E}
    (h : ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ) :
    ODE.IsCaputoLyapunovStable q f xₑ :=
  h.isCaputoLyapunovStable

/-- Geometric multiplicity one for critical eigenvalues satisfying $|\arg(\lambda)| = q \pi / 2$. -/
def HasCriticalGeomMultOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q : ℝ) : Prop :=
  ∀ lam : ℂ, Polynomial.aeval lam M.charpoly = 0 → |Complex.arg lam| = q * Real.pi / 2 →
    Module.finrank ℂ (LinearMap.ker
      (lam • (1 : Matrix ι ι ℂ) - M.map (algebraMap ℝ ℂ)).mulVecLin) = 1

/-- **Counterexample to critical-eigenvalue sufficiency without sector exclusion**: on
$\mathbb{R}^1$, the linear $C^\infty$ system ${}^C D_t^q x = x$ at $x_e = 0$ has no critical
eigenvalues ($|\arg(1)| = 0 \ne q\pi/2$), so `HasCriticalGeomMultOne` holds vacuously, yet $0$
is not Lyapunov stable. -/
theorem prop_2_1_ii_refuted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ ∞ f ∧ IsEquilibrium f 0 ∧
      HasCriticalGeomMultOne (jacobianAt f 0) q ∧
      ¬ ODE.IsCaputoLyapunovStable q f 0 := by
  refine ⟨posIdVec, contDiff_id, by simp [IsEquilibrium, posIdVec], ?_, ?_⟩
  · intro lam hrt harg
    have hJ : jacobianAt posIdVec 0 = 1 := by
      have hid : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        ext v i
        simp [Matrix.toEuclideanLin]
      have hd : HasFDerivAt posIdVec
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap 0 := by
        rw [hid]
        exact hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))
      exact jacobianAt_eq_of_hasFDerivAt hd
    have hrt1 : lam = 1 := by
      rw [hJ, ← Matrix.diagonal_one, Matrix.charpoly_diagonal] at hrt
      simpa [sub_eq_zero] using hrt
    rw [hrt1, Complex.arg_one, abs_zero] at harg
    have hpos : 0 < q * Real.pi / 2 := by positivity
    linarith
  · let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    have hconj : (fun z : ℝ ↦ e (posIdVec (e.symm z))) = fun x : ℝ ↦ 1 * x := by
      ext x; simp [posIdVec]
    intro hstab
    rw [← ODE.isCaputoLyapunovStable_conj_iff e, map_zero, hconj] at hstab
    exact ODE.not_isCaputoLyapunovStable_pos_mul hq0 hq1 zero_lt_one hstab

/-- **Counterexample to linear-sector necessity for Lyapunov stability**: the $C^\infty$ zero
system ${}^C D_t^q x = 0$ on $\mathbb{R}^1$ is Lyapunov stable at $0$ for every $q \in (0, 1)$,
despite having eigenvalue $\lambda = 0$ with $|\arg(0)| = 0 < q \pi / 2$. -/
theorem prop_2_1_ii_zero_field_stable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∧
      IsEquilibrium (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 ∧
      ODE.IsCaputoLyapunovStable q
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 ∧
      ¬ ODE.IsCaputoLocallyAsymptoticallyStable q
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 ∧
      (∃ lam : ℂ, Polynomial.aeval lam
        (jacobianAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          0).charpoly = 0 ∧
        |Complex.arg lam| < q * Real.pi / 2) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  refine ⟨contDiff_const, by simp [IsEquilibrium], ?_, ?_, 0, ?_, ?_⟩
  · exact (ODE.isCaputoLyapunovStable_conj_iff e).mp
      (by simpa using ODE.isCaputoLyapunovStable_zero hq0 hq1)
  · intro h
    exact ODE.not_isCaputoLocallyAsymptoticallyStable_of_zero hq0 hq1
      (by simpa using (ODE.isCaputoLocallyAsymptoticallyStable_conj_iff e).mpr h)
  · have hJ : jacobianAt
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 := by
      have h0clm : (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap = 0 := by
        ext v i; simp
      have hd : HasFDerivAt
          (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap 0 := by
        rw [h0clm]
        exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1)) 0
      exact jacobianAt_eq_of_hasFDerivAt hd
    rw [hJ, ← Matrix.diagonal_zero, Matrix.charpoly_diagonal]
    simp
  · simp only [Complex.arg_zero, abs_zero]; positivity

end Proposition2_1

section Corollaries2_1_and_2_2

/-- **Critical-order sufficiency**: if every eigenvalue $z$ of $J(x_e)$ satisfies
$q - \tilde{q}(z) < 0$ (equivalently $q \in (0, \tilde{q}(z))$), then $x_e$ is locally
asymptotically stable. -/
theorem cor_2_1_i_sufficiency {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z (jacobianAt f xₑ).charpoly = 0 →
      q - eigenvalueCriticalOrder z < 0) :
    ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  refine prop_2_1_i_sufficiency hq0 hq1 hf hxₑ fun z hz ↦ ?_
  have hlt : q < eigenvalueCriticalOrder z := sub_neg.mp (hspec z hz)
  rw [eigenvalueCriticalOrder_def, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos] at hlt
  linarith

/-- **Counterexample to critical-order necessity**: on ${}^C D_t^q x = -x^3$, the equilibrium
$0$ is locally asymptotically stable while $\tilde{q}(0) = 0$ gives $q - \tilde{q}(0) = q > 0$. -/
theorem cor_2_1_i_iff_refuted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ ∞ f ∧ IsEquilibrium f 0 ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q f 0 ∧
      ¬ (∀ z : ℂ, Polynomial.aeval z (jacobianAt f 0).charpoly = 0 →
        q - eigenvalueCriticalOrder z < 0) := by
  obtain ⟨f, hf, hx, hstab, hnot⟩ := prop_2_1_i_iff_refuted hq0 hq1
  refine ⟨f, hf, hx, hstab, fun h ↦ hnot fun z hz ↦ ?_⟩
  have hlt : q < eigenvalueCriticalOrder z := sub_neg.mp (h z hz)
  rw [eigenvalueCriticalOrder_def, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos] at hlt
  linarith

/-- **Critical-order instability for nonzero eigenvalues**: if $J(x_e)$ has a nonzero eigenvalue
$\lambda \ne 0$ with $q - \tilde{q}(\lambda) > 0$ (so $q \in (\tilde{q}(\lambda), 1)$), then
$x_e$ is unstable. -/
theorem cor_2_1_ii_repaired {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (heig : ∃ lam : ℂ, Polynomial.aeval lam (jacobianAt f xₑ).charpoly = 0 ∧ lam ≠ 0 ∧
      0 < q - eigenvalueCriticalOrder lam) :
    ¬ ODE.IsCaputoLyapunovStable q f xₑ := by
  obtain ⟨lam, hrt, hne, hgt⟩ := heig
  refine (prop_2_1_i_unstable_sector hq0 hq1 hf hxₑ ⟨lam, hrt, hne, ?_⟩).1
  have hlt : eigenvalueCriticalOrder lam < q := sub_pos.mp hgt
  rw [eigenvalueCriticalOrder_def, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos] at hlt
  linarith

/-- **Counterexample to critical-order instability at $\lambda = 0$**: for ${}^C D_t^q x = -x^3$,
the zero eigenvalue $\lambda = 0$ satisfies $\tilde{q}(0) = 0$ and $q - \tilde{q}(0) = q > 0$, yet
$x_e = 0$ is locally asymptotically stable (hence Lyapunov stable) for all $q \in (0, 1)$. -/
theorem cor_2_1_ii_refuted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ ∞ f ∧ IsEquilibrium f 0 ∧
      (∃ lam : ℂ, Polynomial.aeval lam (jacobianAt f 0).charpoly = 0 ∧
        0 < q - eigenvalueCriticalOrder lam) ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q f 0 := by
  refine ⟨negCubeVec, negCubeVec_contDiff, by ext i; simp [negCubeVec], ⟨0, ?_, ?_⟩,
    negCubeVec_isCaputoLocallyAsymptoticallyStable hq0 hq1⟩
  · rw [negCubeVec_jacobianAt_zero, ← Matrix.diagonal_zero, Matrix.charpoly_diagonal]
    simp
  · simp [eigenvalueCriticalOrder, hq0]

/-- **Positive-real-eigenvalue instability**: if $J(x_e)$ has a strictly positive real
eigenvalue $\lambda > 0$, then $x_e$ is unstable for every $q \in (0, 1)$. -/
theorem cor_2_2_i_repaired {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (hpos : ∃ lam : ℝ, 0 < lam ∧
      Polynomial.aeval (lam : ℂ) (jacobianAt f xₑ).charpoly = 0) :
    ¬ ODE.IsCaputoLyapunovStable q f xₑ := by
  have hdiff : HasFDerivAt f (jacobianAt f xₑ).toEuclideanLin.toContinuousLinearMap xₑ := by
    rw [jacobianAt_toEuclideanLin_clm]
    exact hf.differentiable (by simp) xₑ |>.hasFDerivAt
  exact ODE.not_isCaputoLyapunovStable_of_pos_eigenvalue_of_contDiffAt hq0 hq1 hxₑ
    (contDiff_of_cInfty_to_c2 hf xₑ) hdiff hpos

/-- **Counterexample to instability from a zero eigenvalue**: the $C^\infty$ system
${}^C D_t^q x = -x^3$ has eigenvalue $\lambda_1 = 0$ at $x_e = 0$, yet $0$ is locally
asymptotically stable (hence Lyapunov stable) for every $q \in (0, 1)$. -/
theorem cor_2_2_i_refuted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ ∞ f ∧ IsEquilibrium f 0 ∧
      Polynomial.aeval ((0 : ℝ) : ℂ) (jacobianAt f 0).charpoly = 0 ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q f 0 := by
  refine ⟨negCubeVec, negCubeVec_contDiff, by ext i; simp [negCubeVec], ?_,
    negCubeVec_isCaputoLocallyAsymptoticallyStable hq0 hq1⟩
  rw [negCubeVec_jacobianAt_zero, ← Matrix.diagonal_zero, Matrix.charpoly_diagonal]
  simp

/-- **All-negative real eigenvalue stability**: if every eigenvalue of $J(x_e)$ is a strictly
negative real number, then $x_e$ is locally asymptotically stable for all $q \in (0, 1)$. -/
theorem cor_2_2_ii {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xₑ : EuclideanSpace ℝ (Fin n)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (hneg : ∀ z : ℂ, Polynomial.aeval z (jacobianAt f xₑ).charpoly = 0 →
      ∃ lam : ℝ, lam < 0 ∧ z = lam) :
    ODE.IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  have hdiff : HasFDerivAt f (jacobianAt f xₑ).toEuclideanLin.toContinuousLinearMap xₑ := by
    rw [jacobianAt_toEuclideanLin_clm]
    exact hf.differentiable (by simp) xₑ |>.hasFDerivAt
  exact ODE.isCaputoLocallyAsymptoticallyStable_of_eigenvalues_neg hq0 hq1 zero_lt_one hneg
    hf.continuous.continuousOn hxₑ hdiff

end Corollaries2_1_and_2_2

section ControlMethod

/-- Feedback-perturbed vector field `x ↦ f x + u x`. -/
def controlledField {ι : Type*}
    (f u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  f x + u x

/-- Definitional unfolding of `controlledField`. -/
lemma controlledField_def {ι : Type*}
    (f u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    controlledField f u x = f x + u x := by rfl

@[simp] theorem controlledField_apply {ι : Type*}
    (f u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    controlledField f u x i = f x i + u x i := by rfl

/-- Linear state-feedback control $u_i(x) = c_i (x^i - x_e^i)$ centered at $x_e$. -/
def linearControl {ι : Type*}
    (c xₑ x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ c i * (x i - xₑ i)

/-- Definitional unfolding of `linearControl`. -/
lemma linearControl_def {ι : Type*} (c xₑ x : EuclideanSpace ℝ ι) :
    linearControl c xₑ x = WithLp.toLp 2 fun i ↦ c i * (x i - xₑ i) := by rfl

@[simp] theorem linearControl_apply {ι : Type*}
    (c xₑ x : EuclideanSpace ℝ ι) (i : ι) :
    linearControl c xₑ x i = c i * (x i - xₑ i) := by rfl

/-- The linear state-feedback control vanishes at the reference equilibrium $x_e$. -/
@[simp] theorem linearControl_self {ι : Type*} (c xₑ : EuclideanSpace ℝ ι) :
    linearControl c xₑ xₑ = 0 := by
  ext i; simp

/-- Linear state-feedback controlled vector field associated to `f` at `xₑ` with feedback
gains `c`. -/
def controlledSystem {ι : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c xₑ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  controlledField f (linearControl c xₑ)

/-- Definitional unfolding of `controlledSystem`. -/
lemma controlledSystem_def {ι : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c xₑ : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    controlledSystem f c xₑ x = f x + linearControl c xₑ x := by rfl

@[simp] theorem controlledSystem_apply {ι : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c xₑ x : EuclideanSpace ℝ ι) (i : ι) :
    controlledSystem f c xₑ x i = f x i + c i * (x i - xₑ i) := by rfl

/-- Any equilibrium $x_e$ of `f` remains a common equilibrium of `controlledSystem f c xₑ`. -/
theorem isEquilibrium_controlledSystem {ι : Type*}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (c xₑ : EuclideanSpace ℝ ι) (hxₑ : IsEquilibrium f xₑ) :
    IsEquilibrium (controlledSystem f c xₑ) xₑ := by
  rw [isEquilibrium_iff, controlledSystem_def, linearControl_self, add_zero]
  exact hxₑ

/-- Smoothness ($C^\infty$) is preserved by the linear feedback control. -/
theorem contDiff_controlledSystem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (c xₑ : EuclideanSpace ℝ (Fin n)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (controlledSystem f c xₑ) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.diagonal (fun i ↦ c i)).toEuclideanLin.toContinuousLinearMap
  have hlin : ∀ x : EuclideanSpace ℝ (Fin n),
      linearControl c xₑ x = L (x - xₑ) := fun x ↦ by
    ext i
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have heq : controlledSystem f c xₑ = fun x ↦ f x + L (x - xₑ) := by
    ext x i
    rw [controlledSystem_apply, PiLp.add_apply, ← hlin x, linearControl_apply]
  rw [heq]
  exact hf.add (L.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The Jacobian matrix of the controlled vector field `controlledSystem f c xₑ` at any point
$x$ equals $J_f(x) + \mathrm{diag}(c_1, \dots, c_n)$. -/
theorem jacobianAt_controlledSystem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (c xₑ x : EuclideanSpace ℝ (Fin n)) (hf : DifferentiableAt ℝ f x) :
    jacobianAt (controlledSystem f c xₑ) x =
      jacobianAt f x + Matrix.diagonal (fun i ↦ c i) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.diagonal (fun i ↦ c i)).toEuclideanLin.toContinuousLinearMap
  have hlin : ∀ z : EuclideanSpace ℝ (Fin n),
      linearControl c xₑ z = L (z - xₑ) := fun z ↦ by
    ext i
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have heq : controlledSystem f c xₑ = fun z ↦ f z + (L z - L xₑ) := by
    ext z i
    rw [controlledSystem_apply, PiLp.add_apply, ← map_sub L z xₑ, ← hlin z, linearControl_apply]
  have hL_deriv : HasFDerivAt (fun z ↦ L z - L xₑ) L x := L.hasFDerivAt.sub_const (L xₑ)
  have hderiv : HasFDerivAt (controlledSystem f c xₑ)
      ((jacobianAt f x + Matrix.diagonal (fun i ↦ c i)).toEuclideanLin.toContinuousLinearMap)
      x := by
    have hclm :
        (jacobianAt f x + Matrix.diagonal (fun i ↦ c i)).toEuclideanLin.toContinuousLinearMap =
          fderiv ℝ f x + L := by
      ext v i
      simp [L, jacobianAt_toEuclideanLin_clm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [heq, hclm]
    exact hf.hasFDerivAt.add hL_deriv
  exact jacobianAt_eq_of_hasFDerivAt hderiv

/-- **Linear feedback stabilization criterion**: if the control parameters `c` place all
eigenvalues of $J_f(x_e) + \mathrm{diag}(c)$ inside the sector $|\arg \lambda| > q \pi / 2$,
then $x_e$ is locally asymptotically stable for `controlledSystem f c xₑ`, and every global
Caputo solution starting sufficiently close to $x_e$ satisfies
$\lim_{t \to \infty} \|y(t) - x_e\| = 0$. -/
theorem controlledSystem_isCaputoLocallyAsymptoticallyStable {n : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (c xₑ : EuclideanSpace ℝ (Fin n)) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContDiff ℝ ∞ f) (hxₑ : IsEquilibrium f xₑ)
    (hspec : ∀ z : ℂ,
      Polynomial.aeval z (jacobianAt f xₑ + Matrix.diagonal (fun i ↦ c i)).charpoly = 0 →
        q * Real.pi / 2 < |Complex.arg z|) :
    ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSystem f c xₑ) xₑ ∧
      ∃ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsCaputoGlobalSol q (controlledSystem f c xₑ) y →
        ‖y 0 - xₑ‖ < δ → Tendsto (fun t ↦ ‖y t - xₑ‖) atTop (𝓝 0) := by
  have hf_diff : DifferentiableAt ℝ f xₑ := hf.differentiable (by simp) xₑ
  have hstab : ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSystem f c xₑ) xₑ := by
    refine prop_2_1_i_sufficiency hq0 hq1 (contDiff_controlledSystem c xₑ hf)
      (isEquilibrium_controlledSystem c xₑ hxₑ) ?_
    rwa [jacobianAt_controlledSystem c xₑ xₑ hf_diff]
  refine ⟨hstab, ?_⟩
  rw [ODE.isCaputoLocallyAsymptoticallyStable_iff] at hstab
  obtain ⟨_, δ, hδ, hattr⟩ := hstab
  refine ⟨δ, hδ, fun y hy h0 ↦ ?_⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (Filter.Tendsto.sub_const (hattr y hy h0) xₑ |> fun ht ↦ by simpa using ht)

/-- Joint non-vacuity of the linear state-feedback controllability framework on $\mathbb{R}^1$:
for any $q \in (0, 1)$, the unstable $C^\infty$ system ${}^C D_t^q x = x$ at $x_e = 0$ is
stabilized by the linear feedback control $u(x) = -2 x$ ($c = -2$). -/
theorem generalMethod_nonvacuity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (c xₑ : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ f ∧ IsEquilibrium f xₑ ∧
      ¬ ODE.IsCaputoLyapunovStable q f xₑ ∧
      ODE.IsCaputoLocallyAsymptoticallyStable q (controlledSystem f c xₑ) xₑ := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
  refine ⟨posIdVec, c, 0, contDiff_id, by simp [IsEquilibrium, posIdVec], ?_, ?_⟩
  · let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    intro hstab
    have hconj : (fun z : ℝ ↦ e (posIdVec (e.symm z))) = fun x : ℝ ↦ 1 * x := by
      ext x; simp [posIdVec]
    rw [← ODE.isCaputoLyapunovStable_conj_iff e, map_zero, hconj] at hstab
    exact ODE.not_isCaputoLyapunovStable_pos_mul hq0 hq1 zero_lt_one hstab
  · refine prop_2_1_i_sufficiency hq0 hq1 (contDiff_controlledSystem c 0 contDiff_id)
      (isEquilibrium_controlledSystem c 0 (by simp [IsEquilibrium, posIdVec])) ?_
    have hf_diff : DifferentiableAt ℝ posIdVec 0 := differentiableAt_id
    have hJ : jacobianAt posIdVec 0 = 1 := by
      have hid : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        ext v i
        simp [Matrix.toEuclideanLin]
      exact jacobianAt_eq_of_hasFDerivAt
        (by rw [hid]; exact hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1)))
    rw [jacobianAt_controlledSystem c 0 0 hf_diff, hJ]
    intro z hz
    have hcp : (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ))).charpoly = Polynomial.X + 1 := by
      rw [Matrix.charpoly_diagonal]
      simp [sub_neg_eq_add]
    have hmat : (1 + Matrix.diagonal (fun i : Fin 1 ↦ c i)) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [c]; norm_num
    rw [hmat, hcp] at hz
    have hz1 : z = ((-1 : ℝ) : ℂ) := by
      have : z + 1 = 0 := by simpa using hz
      simpa using eq_neg_of_add_eq_zero_left this
    rw [hz1, Complex.arg_ofReal_of_neg (by norm_num), abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]

end ControlMethod

end Papers.arxiv_2210_12751
